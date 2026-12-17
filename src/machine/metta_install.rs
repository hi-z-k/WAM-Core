//! Installs hand-built WAM code under a predicate key (MeTTa spike).

use std::cell::Cell;
use std::ops::{Deref, DerefMut};

use crate::arena::alloc::*;
use crate::atom_table::{Atom, AtomTable};
use crate::forms::{Level, ListingSource, PredicateKey};
use crate::instructions::Instruction;
use crate::machine::Machine;
use crate::machine::lib_machine;
use crate::machine::loader::{LoadState, Loader};
use crate::machine::machine_errors::SessionError;
use crate::machine::machine_indices::{CodeIndex, IndexPtr};
use crate::machine::machine_state::MachineState;
use crate::machine::term_stream::{LiveTermStream, LoadStatePayload};
use crate::offset_table::OffsetTable;
use crate::parser::ast::{self, Fixnum, Literal, VarPtr};

struct ClauseLoadState<'a>(&'a mut MachineState, LoadStatePayload<LiveTermStream>);

impl<'a> Deref for ClauseLoadState<'a> {
    type Target = LoadStatePayload<LiveTermStream>;

    fn deref(&self) -> &Self::Target {
        &self.1
    }
}

impl<'a> DerefMut for ClauseLoadState<'a> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.1
    }
}

impl<'a> LoadState<'a> for ClauseLoadState<'a> {
    type TS = LiveTermStream;
    type LoaderFieldType = Self;
    type Evacuable = ();

    fn new(st: &'a mut MachineState, p: LoadStatePayload<Self::TS>) -> Self {
        Self(st, p)
    }

    fn evacuate(mut loader: Loader<'a, Self>) -> Result<(), SessionError> {
        if !loader.payload.predicates.is_empty() {
            loader.compile_and_submit()?;
        }
        Ok(())
    }

    fn should_drop_load_state(_: &Loader<'a, Self>) -> bool {
        true
    }

    fn reset_machine(_: &mut Loader<'a, Self>) {}

    fn machine_st(s: &mut Self) -> &mut MachineState {
        s.0
    }

    fn err_on_builtin_overwrite(_: &Loader<'a, Self>, _: PredicateKey) -> Result<(), SessionError> {
        Ok(())
    }
}

pub(super) fn space_term_to_ast(
    atom_tbl: &AtomTable,
    arena: &mut Arena,
    term: &lib_machine::Term,
) -> Result<ast::Term, String> {
    to_ast(atom_tbl, arena, term, true)
}

fn to_ast(
    atom_tbl: &AtomTable,
    arena: &mut Arena,
    t: &lib_machine::Term,
    allow_float: bool,
) -> Result<ast::Term, String> {
    let c = Cell::default();
    match t {
        lib_machine::Term::Atom(s) => Ok(ast::Term::Literal(
            c,
            Literal::Atom(AtomTable::build_with(atom_tbl, s)),
        )),
        lib_machine::Term::Integer(i) => {
            let small = i64::try_from(i.clone())
                .ok()
                .and_then(|n| Fixnum::build_with_checked(n).ok());
            match small {
                Some(fx) => Ok(ast::Term::Literal(c, Literal::Fixnum(fx))),
                None => {
                    let ptr = arena_alloc!(i.clone(), arena);
                    Ok(ast::Term::Literal(c, Literal::Integer(ptr)))
                }
            }
        }
        lib_machine::Term::Var(name) => {
            Ok(ast::Term::Var(Cell::default(), VarPtr::from(name.as_str())))
        }
        // `'[|]'(H, T)` is a list cell: lets callers build partial lists (`[H|T]`).
        lib_machine::Term::Compound(name, args) if name == "[|]" && args.len() == 2 => {
            Ok(ast::Term::ConsCell(
                Cell::default(),
                Box::new(to_ast(atom_tbl, arena, &args[0], allow_float)?),
                Box::new(to_ast(atom_tbl, arena, &args[1], allow_float)?),
            ))
        }
        lib_machine::Term::Compound(name, args) => {
            let atom = AtomTable::build_with(atom_tbl, name);
            let mut mapped = Vec::with_capacity(args.len());
            for arg in args {
                mapped.push(to_ast(atom_tbl, arena, arg, allow_float)?);
            }
            Ok(ast::Term::Clause(c, atom, mapped))
        }
        lib_machine::Term::List(items) => {
            let mut tail = ast::Term::Literal(c.clone(), Literal::Atom(atom!("[]")));
            for item in items.iter().rev() {
                tail = ast::Term::ConsCell(
                    Cell::default(),
                    Box::new(to_ast(atom_tbl, arena, item, allow_float)?),
                    Box::new(tail),
                );
            }
            Ok(tail)
        }
        lib_machine::Term::Float(value) if allow_float => {
            let value = ordered_float::OrderedFloat(*value);
            let offset = arena.f64_tbl.build_with(value);
            Ok(ast::Term::Literal(c, Literal::F64(offset, value)))
        }
        lib_machine::Term::Float(_)
        | lib_machine::Term::Rational(_)
        | lib_machine::Term::String(_) => Err("unsupported term kind".into()),
    }
}

impl Machine {
    /// Compiles `clauses` with the normal code generator and installs them in module `user`.
    ///
    /// Each term is a fact `head` or a rule `:-(head, body)`; consecutive clauses of one
    /// predicate form one predicate.
    ///
    /// # Errors
    /// Returns a message when a term kind is unsupported or compilation fails.
    pub fn add_clauses(
        &mut self,
        clauses: Vec<crate::machine::lib_machine::Term>,
    ) -> Result<(), String> {
        let mut ast_clauses = Vec::with_capacity(clauses.len());
        for c in &clauses {
            ast_clauses.push(to_ast(
                &self.machine_st.atom_tbl,
                &mut self.machine_st.arena,
                c,
                false,
            )?);
        }
        let mut stream = LiveTermStream::new(ListingSource::User);
        stream.term_queue.extend(ast_clauses);
        Loader::<ClauseLoadState>::new(self, stream)
            .load()
            .map_err(|e| format!("{e:?}"))
    }

    /// Registers host callbacks for `'$sp_hadd'/2`, `'$sp_hmatch'/3`, and `'$sp_hexists'/3`.
    pub fn set_space_hooks(&mut self, hooks: impl crate::SpaceHooks + 'static) {
        self.indices.space_hooks = Some(Box::new(hooks));
    }

    /// Registers general host callbacks for `'$host_call'/4` and `'$host_eval'/3`.
    pub fn set_host_call_hooks(&mut self, hooks: impl crate::HostCallHooks + 'static) {
        self.indices.host_call_hooks = Some(Box::new(hooks));
    }

    /// Installs the unit fact `name(value).` as hand-built WAM code.
    ///
    /// The code is `get_constant value, A1; proceed`, appended to the
    /// machine's code area and registered in the user code directory.
    pub fn install_unit_fact(&mut self, name: &str, value: i32) {
        let atom = AtomTable::build_with(&self.machine_st.atom_tbl, name);
        let code = [
            Instruction::GetConstant(
                Level::Shallow,
                Literal::Fixnum(Fixnum::build_with(value)).into(),
                temp_v!(1),
            ),
            Instruction::Proceed,
        ];
        self.install_code(atom, 1, &code);
    }

    fn install_code(&mut self, name: Atom, arity: usize, code: &[Instruction]) {
        let offset = self.code.len();
        self.code.extend_from_slice(code);
        let tbl = &mut self.machine_st.arena.code_index_tbl;
        let idx = CodeIndex::new(IndexPtr::index(offset), tbl);
        self.indices.code_dir.insert((name, arity), idx);
    }
}

/// Destroys an `ast::Term` tree iteratively so deep lists, clauses, or partial strings do not
/// overflow the native call stack.
pub(crate) fn drop_term_iterative(root: ast::Term) {
    let mut stack = vec![root];
    while let Some(mut node) = stack.pop() {
        match &mut node {
            ast::Term::ConsCell(_, head, tail) => {
                // Push tail before head so linear right-spine lists pop heads immediately.
                let tail_term = std::mem::replace(tail.as_mut(), ast::Term::AnonVar);
                let head_term = std::mem::replace(head.as_mut(), ast::Term::AnonVar);
                stack.push(tail_term);
                stack.push(head_term);
            }
            ast::Term::Clause(_, _, children) => {
                stack.append(children);
            }
            ast::Term::PartialString(_, _, tail) => {
                let tail_term = std::mem::replace(tail.as_mut(), ast::Term::AnonVar);
                stack.push(tail_term);
            }
            ast::Term::AnonVar
            | ast::Term::Literal(_, _)
            | ast::Term::CompleteString(_, _)
            | ast::Term::Var(_, _)
            | ast::Term::Stream(_, _)
            | ast::Term::Process(_, _) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::rc::Rc;

    #[test]
    fn iterative_term_drop() {
        // Deep ConsCell spine (>= 250k cells) would stack-overflow with recursive Drop.
        let mut deep_list = ast::Term::Literal(Cell::default(), Literal::Atom(atom!("[]")));
        for i in 0..300_000 {
            let elem = ast::Term::Literal(Cell::default(), Literal::Fixnum(Fixnum::build_with(i)));
            deep_list = ast::Term::ConsCell(Cell::default(), Box::new(elem), Box::new(deep_list));
        }
        drop_term_iterative(deep_list);

        // Deep Clause child-vector chain.
        let mut deep_clause = ast::Term::AnonVar;
        for _ in 0..50_000 {
            deep_clause = ast::Term::Clause(Cell::default(), atom!("s"), vec![deep_clause]);
        }
        drop_term_iterative(deep_clause);

        // Deep PartialString tail chain.
        let mut deep_pstr = ast::Term::AnonVar;
        let chunk = Rc::new("ab".to_string());
        for _ in 0..50_000 {
            deep_pstr =
                ast::Term::PartialString(Cell::default(), Rc::clone(&chunk), Box::new(deep_pstr));
        }
        drop_term_iterative(deep_pstr);
    }
}
