//! Installs hand-built WAM code under a predicate key (MeTTa spike).

use crate::ExtensionCursor;
use std::cell::Cell;
use std::mem;
use std::ops::{Deref, DerefMut};

use fxhash::FxBuildHasher;
use indexmap::IndexMap;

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

/// A contiguous region of compiled query code and its installed predicate keys.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompiledQueryRegion {
    /// Start instruction index in `Machine::code`.
    pub start: usize,
    /// Exclusive end instruction index in `Machine::code`.
    pub end: usize,
    /// Installed `(name, arity, entry_pc)` triples belonging solely to this region.
    pub preds: Vec<(String, usize, usize)>,
}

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

        let repo_len = loader.wam_prelude.code.len();
        loader.payload.retraction_info.reset(repo_len);
        loader.remove_module_op_exports();

        Ok(())
    }

    fn should_drop_load_state(_: &Loader<'a, Self>) -> bool {
        true
    }

    fn reset_machine(loader: &mut Loader<'a, Self>) {
        loader.reset_machine();
    }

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

        let orig_code_len = self.code.len();
        let orig_code_dir: IndexMap<PredicateKey, (CodeIndex, IndexPtr), FxBuildHasher> = self
            .indices
            .code_dir
            .iter()
            .map(|(&key, &idx)| {
                let ptr = self.machine_st.arena.code_index_tbl.get_entry(idx.into());
                (key, (idx, ptr))
            })
            .collect();
        let orig_op_dir = self.indices.op_dir.clone();
        let orig_meta_predicates = self.indices.meta_predicates.clone();
        let orig_goal_expansion = self.indices.goal_expansion_indices.clone();
        let orig_indexing_specs = self.indices.indexing_specs.clone();
        let orig_extensible = self.indices.extensible_predicates.clone();

        let mut stream = LiveTermStream::new(ListingSource::User);
        stream.term_queue.extend(ast_clauses);
        let res = Loader::<ClauseLoadState>::new(self, stream)
            .load()
            .map_err(|e| format!("{e:?}"));

        if res.is_err() {
            self.code.truncate(orig_code_len);
            for (&key, &idx) in &self.indices.code_dir {
                if !orig_code_dir.contains_key(&key) {
                    idx.set(
                        &mut self.machine_st.arena.code_index_tbl,
                        IndexPtr::undefined(),
                    );
                }
            }
            self.indices.code_dir.clear();
            for (key, (idx, ptr)) in orig_code_dir {
                idx.set(&mut self.machine_st.arena.code_index_tbl, ptr);
                self.indices.code_dir.insert(key, idx);
            }
            self.indices.op_dir = orig_op_dir;
            self.indices.meta_predicates = orig_meta_predicates;
            self.indices.goal_expansion_indices = orig_goal_expansion;
            self.indices.indexing_specs = orig_indexing_specs;
            self.indices.extensible_predicates = orig_extensible;
        }

        res
    }

    /// Returns the number of WAM instructions currently in the machine code vector.
    #[must_use]
    pub fn code_len(&self) -> usize {
        self.code.len()
    }

    /// Returns the size in bytes of the WAM instruction buffer (`code.len() * size_of::<Instruction>()`).
    #[must_use]
    pub fn instruction_bytes(&self) -> usize {
        self.code.len() * mem::size_of::<Instruction>()
    }

    /// Compiles `clauses` for an isolated query wrapper and records its code range and predicate keys.
    ///
    /// # Errors
    /// Returns a message when compilation fails or a clause head is malformed.
    pub fn compile_query_region(
        &mut self,
        clauses: Vec<crate::machine::lib_machine::Term>,
    ) -> Result<CompiledQueryRegion, String> {
        let mut pred_keys: Vec<(String, usize)> = Vec::new();
        for clause in &clauses {
            let head = match clause {
                lib_machine::Term::Compound(functor, args)
                    if functor == ":-" && args.len() == 2 =>
                {
                    &args[0]
                }
                lib_machine::Term::Compound(functor, args)
                    if functor == ":-" && args.len() == 1 =>
                {
                    return Err(format!("invalid query clause head: {clause:?}"));
                }
                other => other,
            };
            let key = match head {
                lib_machine::Term::Atom(name) => (name.clone(), 0),
                lib_machine::Term::Compound(name, args) => (name.clone(), args.len()),
                other => return Err(format!("invalid query clause head: {other:?}")),
            };
            if !pred_keys.contains(&key) {
                pred_keys.push(key);
            }
        }

        let start = self.code.len();
        self.add_clauses(clauses)?;
        let end = self.code.len();

        let mut preds = Vec::with_capacity(pred_keys.len());
        for (name, arity) in pred_keys {
            let atom = AtomTable::build_with(&self.machine_st.atom_tbl, &name);
            let Some(code_idx) = self.indices.code_dir.get(&(atom, arity)) else {
                return Err(format!("compiled query predicate missing: {name}/{arity}"));
            };
            let ptr = self
                .machine_st
                .arena
                .code_index_tbl
                .get_entry((*code_idx).into());
            preds.push((name, arity, ptr.p() as usize));
        }

        Ok(CompiledQueryRegion { start, end, preds })
    }

    /// Unregisters `region`'s predicate entries from `code_dir` and `code_index_tbl`.
    pub fn unregister_query_region(&mut self, region: &CompiledQueryRegion) {
        for (name, arity, entry_pc) in &region.preds {
            let atom = AtomTable::build_with(&self.machine_st.atom_tbl, name);
            if let Some(&code_idx) = self.indices.code_dir.get(&(atom, *arity)) {
                let current = self
                    .machine_st
                    .arena
                    .code_index_tbl
                    .get_entry(code_idx.into());
                if current.p() as usize == *entry_pc {
                    code_idx.set(
                        &mut self.machine_st.arena.code_index_tbl,
                        IndexPtr::undefined(),
                    );
                    self.indices.code_dir.swap_remove(&(atom, *arity));
                }
            }
        }
    }

    /// Compacts `dead_ranges` out of `Machine::code` in one linear pass and updates `survivors`.
    ///
    /// Returns `true` if compaction ran; returns `false` without mutating `Machine::code` if any
    /// unowned code lies inside or after the compacted span.
    pub fn compact_query_regions(
        &mut self,
        dead_ranges: &[(usize, usize)],
        survivors: &mut [CompiledQueryRegion],
        query_code_base: usize,
    ) -> bool {
        if dead_ranges.is_empty() {
            return true;
        }
        let mut sorted: Vec<(usize, usize)> =
            dead_ranges.iter().copied().filter(|(s, e)| e > s).collect();
        if sorted.is_empty() {
            return true;
        }
        sorted.sort_unstable_by_key(|&(s, _)| s);

        let mut merged: Vec<(usize, usize)> = Vec::with_capacity(sorted.len());
        for (s, e) in sorted {
            if let Some(last) = merged.last_mut()
                && s <= last.1
            {
                last.1 = last.1.max(e);
            } else {
                merged.push((s, e));
            }
        }

        let min_start = merged[0].0;
        let max_end = merged.last().expect("non-empty").1;
        if min_start < query_code_base || max_end > self.code.len() {
            return false;
        }
        if survivors.iter().any(|s| {
            s.start > s.end || s.end > self.code.len() || (s.start < min_start && s.end > min_start)
        }) {
            return false;
        }

        let dead_after_min: usize = merged.iter().map(|(s, e)| e - s).sum();
        let live_after_min: usize = survivors
            .iter()
            .filter(|s| s.start >= min_start)
            .map(|s| s.end - s.start)
            .sum();
        if dead_after_min + live_after_min != self.code.len() - min_start {
            return false;
        }

        // Check survivors after `min_start` are mutually disjoint and disjoint from `merged`.
        let mut live_spans: Vec<(usize, usize)> = survivors
            .iter()
            .filter(|s| s.start >= min_start && s.end > s.start)
            .map(|s| (s.start, s.end))
            .collect();
        live_spans.sort_unstable_by_key(|&(s, _)| s);
        for w in live_spans.windows(2) {
            if w[0].1 > w[1].0 {
                return false;
            }
        }
        let mut mi = 0;
        let mut li = 0;
        while mi < merged.len() && li < live_spans.len() {
            let (ds, de) = merged[mi];
            let (ls, le) = live_spans[li];
            if de <= ls {
                mi += 1;
            } else if le <= ds {
                li += 1;
            } else {
                return false;
            }
        }

        let mut write_idx = min_start;
        let mut read_idx = min_start;
        for &(d_start, d_end) in &merged {
            while read_idx < d_start {
                if write_idx != read_idx {
                    self.code.swap(write_idx, read_idx);
                }
                write_idx += 1;
                read_idx += 1;
            }
            read_idx = d_end;
        }
        while read_idx < self.code.len() {
            if write_idx != read_idx {
                self.code.swap(write_idx, read_idx);
            }
            write_idx += 1;
            read_idx += 1;
        }
        self.code.truncate(write_idx);

        // Intra-predicate branches/indexing offsets in `Instruction` are PC-relative (or local to
        // `IndexingCode.code`), and inter-predicate calls resolve via `CodeIndex` into
        // `code_index_tbl`; updating `surv.preds` and their `code_index_tbl` entries relocates
        // moved survivor regions completely.
        for surv in survivors.iter_mut() {
            if surv.start < min_start {
                continue;
            }
            let shift: usize = merged
                .iter()
                .take_while(|&&(d_start, _)| d_start < surv.start)
                .map(|&(d_start, d_end)| d_end - d_start)
                .sum();
            if shift > 0 {
                surv.start -= shift;
                surv.end -= shift;
                for (name, arity, pc) in &mut surv.preds {
                    let old_pc = *pc;
                    *pc -= shift;
                    let atom = AtomTable::build_with(&self.machine_st.atom_tbl, name);
                    if let Some(&code_idx) = self.indices.code_dir.get(&(atom, *arity)) {
                        let current = self
                            .machine_st
                            .arena
                            .code_index_tbl
                            .get_entry(code_idx.into());
                        if current.p() as usize == old_pc {
                            code_idx.set(
                                &mut self.machine_st.arena.code_index_tbl,
                                IndexPtr::index(*pc),
                            );
                        }
                    }
                }
            }
        }
        true
    }

    /// Unregisters `region`'s predicates and reclaims its WAM instructions when safe.
    ///
    /// Returns `true` if `Machine::code` was shrunk to reclaim `region`'s instructions.
    pub fn reclaim_query_region(
        &mut self,
        region: &CompiledQueryRegion,
        survivors: &mut [CompiledQueryRegion],
        query_code_base: usize,
    ) -> bool {
        self.unregister_query_region(region);

        let shift = region.end.saturating_sub(region.start);
        if shift == 0 || region.start < query_code_base || region.end > self.code.len() {
            return false;
        }

        if region.end == self.code.len() {
            self.code.truncate(region.start);
            return true;
        }

        self.compact_query_regions(&[(region.start, region.end)], survivors, query_code_base)
    }

    /// Registers host callbacks for `'$sp_hadd'/2`, `'$sp_hmatch'/3`, and `'$sp_hexists'/3`.
    pub fn set_space_hooks(&mut self, hooks: impl crate::SpaceHooks + 'static) {
        self.indices.space_hooks = Some(Box::new(hooks));
    }

    /// Registers a deterministic extension callback for this machine.
    ///
    /// Arguments and the returned term must be ground. Character lists may be
    /// represented as `Term::String` during decoding. Registering the same
    /// name and arity again replaces the previous callback.
    pub fn register_foreign_call(&mut self, name: impl Into<String>, arity: usize, callback: impl FnMut(&[crate::Term]) -> Result<crate::Term, String> + Send + 'static) {
        let key = (name.into(), arity);
        self.indices.foreign_calls.1.remove(&key);
        self.indices.foreign_calls.2.remove(&key);
        self.indices.foreign_calls.3.remove(&key);
        self.indices.foreign_calls.0.insert(key, Box::new(callback));
    }

    /// Registers a deterministic callback that can bind input variables.
    ///
    /// Variables use invocation-local names. Binding keys must name input
    /// variables. Other names in results or binding values denote fresh variables,
    /// shared wherever the same name occurs in an answer.
    /// Bindings are unified with the original variables in order. Failure causes
    /// the predicate to fail; callback errors become Prolog exceptions.
    /// Registration replaces either kind of callback with the same name and arity.
    pub fn register_foreign_call_with_bindings(&mut self, name: impl Into<String>, arity: usize, callback: impl FnMut(&[crate::Term]) -> Result<(crate::Term, Vec<(String, crate::Term)>), String> + Send + 'static) {
        let key = (name.into(), arity);
        self.indices.foreign_calls.0.remove(&key);
        self.indices.foreign_calls.2.remove(&key);
        self.indices.foreign_calls.3.remove(&key);
        self.indices.foreign_calls.1.insert(key, Box::new(callback));
    }

    /// Registers an extension callback that can return a Prolog exception term.
    pub fn register_foreign_call_typed(&mut self, name: impl Into<String>, arity: usize, callback: impl FnMut(&[crate::Term]) -> Result<crate::Term, crate::ExtensionError> + Send + 'static) {
        let key = (name.into(), arity);
        self.indices.foreign_calls.0.remove(&key);
        self.indices.foreign_calls.1.remove(&key);
        self.indices.foreign_calls.3.remove(&key);
        self.indices.foreign_calls.2.insert(key, Box::new(callback));
    }

    /// Registers a binding-capable extension callback with typed errors.
    pub fn register_foreign_call_with_bindings_typed(&mut self, name: impl Into<String>, arity: usize, callback: impl FnMut(&[crate::Term]) -> Result<(crate::Term, Vec<(String, crate::Term)>), crate::ExtensionError> + Send + 'static) {
        let key = (name.into(), arity);
        self.indices.foreign_calls.0.remove(&key);
        self.indices.foreign_calls.2.remove(&key);
        self.indices.foreign_calls.1.remove(&key);
        self.indices.foreign_calls.3.insert(key, Box::new(callback));
    }

    /// Registers a factory whose iterator supplies answers on Prolog backtracking.
    ///
    /// Call it through `iso_ext:extension_answers(Name, Arguments, Result)`.
    /// Each item supplies an output and substitutions under the rules of
    /// [`Self::register_foreign_call_with_bindings`]. Dropping an iterator
    /// closes the invocation after exhaustion, cut, exception or query drop.
    pub fn register_extension_cursor(
        &mut self,
        name: impl Into<String>,
        arity: usize,
        factory: impl FnMut(&[crate::Term]) -> Result<ExtensionCursor, String> + Send + 'static,
    ) {
        self.indices
            .extension_cursors
            .factories
            .insert((name.into(), arity), Box::new(factory));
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
