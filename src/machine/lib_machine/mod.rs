use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::rc::Rc;

use crate::arena::alloc::ArenaHeaderTag;
use crate::arena::stream_insts::ByteStream;
use crate::arena::stream_layout::Stream;
use crate::atom_table::{self, AtomTable};
use crate::heap_iter::{NonListElider, stackful_post_order_iter};
use crate::machine::heap::AllocError;
use crate::machine::machine_indices::{IndexPtrTag, VarKey};
use crate::machine::machine_state::FirstOrNext;
use crate::machine::mock_wam::CompositeOpDir;
use crate::machine::{BREAK_FROM_DISPATCH_LOOP_LOC, Fixnum, LIB_QUERY_SUCCESS, MAX_ARITY, Number};
use crate::offset_table::*;
use crate::parser::ast::{Literal, Var, VarPtr};
use crate::parser::parser::{Parser, Tokens};
use crate::read::{TermWriteResult, write_term_to_heap};
use crate::types::UntypedArenaPtr;

use dashu::{Integer, Rational};
use fxhash::FxBuildHasher;
use indexmap::IndexMap;

use super::{Atom, AtomCell, HeapCellValue, HeapCellValueTag, Machine};

pub use crate::machine::program::CompiledQueryRegion;

#[cfg(test)]
mod tests;

/// Represents a leaf answer from a query.
#[derive(Debug, Clone, PartialEq)]
pub enum LeafAnswer {
    /// A `true` leaf answer.
    True,
    /// A `false` leaf answer.
    ///
    /// This means that there are no more answers for the query.
    False,
    /// An exception leaf answer.
    Exception(Term),
    /// A leaf answer with bindings.
    #[non_exhaustive]
    LeafAnswer {
        /// The bindings of variables in the query.
        bindings: BTreeMap<String, Term>,
        //residual_goals: Vec<Term>,
    },
}

impl LeafAnswer {
    /// Creates a leaf answer with no residual goals.
    pub fn from_bindings<S: Into<String>>(bindings: impl IntoIterator<Item = (S, Term)>) -> Self {
        LeafAnswer::LeafAnswer {
            bindings: bindings.into_iter().map(|(k, v)| (k.into(), v)).collect(),
        }
    }
}

/// Represents a Prolog term.
#[non_exhaustive]
#[derive(Debug, Clone, PartialEq)]
pub enum Term {
    /// An arbitrary precision integer.
    Integer(Integer),
    /// An arbitrary precision rational.
    Rational(Rational),
    /// A float.
    Float(f64),
    /// A Prolog atom.
    Atom(String),
    /// A Prolog string.
    ///
    /// In particular, this represents Prolog lists of characters.
    String(String),
    /// A Prolog list.
    List(Vec<Term>),
    /// A Prolog compound term.
    Compound(String, Vec<Term>),
    /// A Prolog variable.
    Var(String),
}

impl Term {
    /// Creates an integer term.
    pub fn integer(value: impl Into<Integer>) -> Self {
        Term::Integer(value.into())
    }

    /// Creates a rational term.
    pub fn rational(value: impl Into<Rational>) -> Self {
        Term::Rational(value.into())
    }

    /// Creates a float term.
    pub fn float(value: impl Into<f64>) -> Self {
        Term::Float(value.into())
    }

    /// Creates an atom term.
    pub fn atom(value: impl Into<String>) -> Self {
        Term::Atom(value.into())
    }

    /// Creates a string term.
    ///
    /// In specific, this represents a list of chars in Prolog.
    pub fn string(value: impl Into<String>) -> Self {
        Term::String(value.into())
    }

    /// Creates a list term.
    pub fn list(value: impl IntoIterator<Item = Term>) -> Self {
        Term::List(value.into_iter().collect())
    }

    /// Creates a compound term.
    pub fn compound(functor: impl Into<String>, args: impl IntoIterator<Item = Term>) -> Self {
        Term::Compound(functor.into(), args.into_iter().collect())
    }

    /// Creates a variable.
    pub fn variable(value: impl Into<String>) -> Self {
        Term::Var(value.into())
    }

    /// Creates a conjunction, giving the atom `true` if empty.
    pub fn conjunction(value: impl IntoIterator<Item = Term>) -> Self {
        Term::try_conjunction(value).unwrap_or(Term::atom("true"))
    }

    /// Creates a conjunction, giving `None` if empty.
    pub fn try_conjunction(value: impl IntoIterator<Item = Term>) -> Option<Self> {
        let mut iter = value.into_iter();
        iter.next().map(|first| {
            if let Some(rest) = Term::try_conjunction(iter) {
                Term::compound(",", [first, rest])
            } else {
                first
            }
        })
    }

    /// Creates a disjunction, giving the atom `false` if empty.
    pub fn disjunction(value: impl IntoIterator<Item = Term>) -> Self {
        Term::try_disjunction(value).unwrap_or(Term::atom("false"))
    }

    /// Creates a disjunction, giving `None` if empty.
    pub fn try_disjunction(value: impl IntoIterator<Item = Term>) -> Option<Self> {
        let mut iter = value.into_iter();
        iter.next().map(|first| {
            if let Some(rest) = Term::try_disjunction(iter) {
                Term::compound(";", [first, rest])
            } else {
                first
            }
        })
    }
}

/// This is an auxiliary function to turn a count into names of anonymous variables like _A, _B,
/// _AB, etc...
fn count_to_letter_code(mut count: usize) -> String {
    let mut letters = Vec::new();

    // +2 rather than +1 to account for the _ at the end
    let length = count.checked_ilog(26).unwrap_or(0) as usize + 2;

    letters.reserve(length);

    loop {
        let letter_idx = (count % 26) as u8;
        letters.push(b'A' + letter_idx);
        count /= 26;

        if count == 0 {
            break;
        }
    }

    letters.push(b'_');

    debug_assert_eq!(length, letters.len());

    letters.reverse();

    // Safety: we only push ascii chars A-Z and _
    // an ascii only byte sequence is always valid utf-8
    unsafe { String::from_utf8_unchecked(letters) }
}

impl Term {
    pub(crate) fn from_heapcell(
        machine: &mut Machine,
        heap_cell: HeapCellValue,
        var_names: &mut IndexMap<HeapCellValue, VarPtr>,
    ) -> Self {
        // Post-order traversal sees a list's last element first. Keep only
        // the unfinished outer list reversed. Finish it once when it becomes
        // a head, a compound argument or the returned value.
        fn finish(mut term: Term) -> Term {
            if let Term::List(items) = &mut term {
                items.reverse();
            }
            term
        }

        let mut term_stack = vec![];

        machine.machine_st.heap[0] = heap_cell;

        let mut iter = stackful_post_order_iter::<NonListElider>(
            &mut machine.machine_st.heap,
            &mut machine.machine_st.stack,
            0,
        );

        let mut anon_count: usize = 0;
        let var_ptr_cmp = |a, b| match a {
            Var::Named(name_a) => match b {
                Var::Named(name_b) => name_a.cmp(&name_b),
                _ => Ordering::Less,
            },
            _ => match b {
                Var::Named(_) => Ordering::Greater,
                _ => Ordering::Equal,
            },
        };

        while let Some(addr) = iter.next() {
            let addr = unmark_cell_bits!(addr);

            read_heap_cell!(addr,
                (HeapCellValueTag::Lis) => {
                    let tail = term_stack.pop().unwrap();
                    let head = finish(term_stack.pop().unwrap());

                    let list = match tail {
                        Term::Atom(atom) if atom == "[]" => match head {
                            Term::Atom(ref a) if a.chars().count() == 1 => {
                                // Handle lists of char as strings
                                Term::String(a.to_string())
                            }
                            _ => Term::List(vec![head]),
                        },
                        Term::List(elems) if elems.is_empty() => match head {
                            Term::Atom(ref a) if a.chars().count() == 1 => {
                                // Handle lists of char as strings
                                Term::String(a.to_string())
                            },
                            _ => Term::List(vec![head]),
                        },
                        Term::List(mut elems) => {
                            elems.push(head);
                            Term::List(elems)
                        },
                        Term::String(mut elems) => match head {
                            Term::Atom(ref a) if a.chars().count() == 1 => {
                                // Handle lists of char as strings
                                elems.insert(0, a.chars().next().unwrap());
                                Term::String(elems)
                            },
                            _ => {
                                let mut elems: Vec<Term> = elems
                                    .chars()
                                    .rev()
                                    .map(|x| Term::Atom(x.into()))
                                    .collect();
                                elems.push(head);
                                Term::List(elems)
                            }
                        },
                        _ => {
                            Term::Compound(".".into(), vec![head, tail])
                        }
                    };
                    term_stack.push(list);
                }
                (HeapCellValueTag::Var | HeapCellValueTag::AttrVar | HeapCellValueTag::StackVar) => {
                    let var = var_names.get(&addr).map(|x| x.borrow().clone());
                    match var {
                        Some(Var::Named(name)) => term_stack.push(Term::Var(name.as_ref().to_owned())),
                        _ => {
                            let anon_name = loop {
                                // Generate a name for the anonymous variable
                                let anon_name = Rc::new(count_to_letter_code(anon_count));

                                // Find if this name is already being used
                                var_names.sort_by(|_, a, _, b| {
                                    var_ptr_cmp(a.borrow().clone(), b.borrow().clone())
                                });
                                let binary_result = var_names.binary_search_by(|_,a| {
                                    let var_ptr = Var::Named(anon_name.clone());
                                    var_ptr_cmp(a.borrow().clone(), var_ptr.clone())
                                });

                                match binary_result {
                                    Ok(_) => anon_count += 1, // Name already used
                                    Err(_) => {
                                        // Name not used, assign it to this variable
                                        let var_ptr = VarPtr::from(Var::Named(anon_name.clone()));
                                        var_names.insert(addr, var_ptr);
                                        break anon_name;
                                    },
                                }
                            };
                            term_stack.push(Term::Var(anon_name.as_ref().to_owned()));
                        },
                    }
                }
                (HeapCellValueTag::F64Offset, offset) => {
                    let f = machine.machine_st.arena.f64_tbl.get_entry(offset);
                    term_stack.push(Term::Float(f.into()));
                }
                (HeapCellValueTag::Fixnum, n) => {
                    term_stack.push(Term::Integer(n.into()));
                }
                (HeapCellValueTag::Cons, ptr) => {
                    if let Ok(n) = Number::try_from((addr, &machine.machine_st.arena.f64_tbl)) {
                        match n {
                            Number::Integer(i) => term_stack.push(Term::Integer((*i).clone())),
                            Number::Rational(r) => term_stack.push(Term::Rational((*r).clone())),
                            _ => { unreachable!() },
                        }
                    } else {
                        match ptr.get_tag() {
                            ArenaHeaderTag::Dropped => {
                                term_stack.push(Term::atom("$dropped_value"));
                            }
                            _ if let Some(stream) = Stream::from_tag(ptr) => {
                                let stream_term = if let Some(alias) = stream.options.get_alias() {
                                    Term::atom(alias.as_str().to_string())
                                } else {
                                    Term::compound("$stream", [
                                        Term::integer(stream.as_ptr().addr())
                                    ])
                                };
                                term_stack.push(stream_term);
                            }
                            _ => unreachable!(),
                        }
                    }
                }
                (HeapCellValueTag::Atom, (name, arity)) => {
                    if arity == 0 {
                        let atom_name = name.as_str().to_string();
                        if atom_name == "[]" {
                            term_stack.push(Term::List(vec![]));
                        } else {
                            term_stack.push(Term::Atom(atom_name));
                        }
                    } else {
                        let subterms = term_stack
                            .drain(term_stack.len() - arity ..)
                            .map(finish)
                            .collect();

                        term_stack.push(Term::Compound(name.as_str().to_string(), subterms));
                    }
                }
                (HeapCellValueTag::PStrLoc, pstr_loc) => {
                    let tail = term_stack.pop().unwrap();
                    let c_iter = iter.base_iter.heap.char_iter(pstr_loc);

                    match tail {
                        Term::Atom(atom) => {
                            if atom == "[]" {
                                term_stack.push(Term::String(atom.as_str().to_string()));
                            }
                        },
                        Term::List(l) if l.is_empty() => {
                            term_stack.push(Term::String(c_iter.collect()));
                        }
                        Term::List(mut list) => {
                            let start = list.len();
                            list.extend(c_iter.map(|x| Term::Atom(x.to_string())));
                            list[start..].reverse();
                            term_stack.push(Term::List(list));
                        },
                        _ => {
                            let mut list: Vec<Term> = c_iter
                                .map(|x| Term::Atom(x.to_string()))
                                .collect();

                            let mut partial_list = Term::Compound(
                                ".".into(),
                                vec![
                                    list.pop().unwrap(),
                                    tail,
                                ],
                            );

                            while let Some(last) = list.pop() {
                                partial_list = Term::Compound(
                                    ".".into(),
                                    vec![
                                        last,
                                        partial_list,
                                    ],
                                );
                            }

                            term_stack.push(partial_list);
                        }
                    }
                }
                _ => {
                    unreachable!();
                }
            );
        }

        debug_assert_eq!(term_stack.len(), 1);
        finish(term_stack.pop().unwrap())
    }
}

struct QueryCleanup {
    prev_b: usize,
    prev_b0: usize,
    prev_e: usize,
    prev_cp: usize,
    prev_tr: usize,
    prev_h: usize,
    prev_hb: usize,
    prev_block: usize,
    prev_attr_var_queue_len: usize,
    prev_scc_block: usize,
    prev_cont_pts: Vec<(HeapCellValue, usize, usize)>,
    prev_run_cleaners_fn: fn(&mut Machine) -> bool,
}

impl QueryCleanup {
    fn capture(machine_st: &crate::machine::machine_state::MachineState) -> Self {
        Self {
            prev_b: machine_st.b,
            prev_b0: machine_st.b0,
            prev_e: machine_st.e,
            prev_cp: machine_st.cp,
            prev_tr: machine_st.tr,
            prev_h: machine_st.heap.cell_len(),
            prev_hb: machine_st.hb,
            prev_block: machine_st.block,
            prev_attr_var_queue_len: machine_st.attr_var_init.attr_var_queue.len(),
            prev_scc_block: machine_st.scc_block,
            prev_cont_pts: machine_st.cont_pts.clone(),
            prev_run_cleaners_fn: machine_st.run_cleaners_fn,
        }
    }

    fn restore(&self, machine: &mut Machine, stub_b: usize) {
        machine.indices.extension_cursors.open.clear();
        let curr_tr = machine.machine_st.tr;
        // Match engine `trust_me` ordering and ensure `unwind_trail` checks
        // `TrailedAttrVarListLink` against `prev_h` rather than an inner choice point's `hb`.
        machine.machine_st.hb = self.prev_h;
        machine.reset_attr_var_state(self.prev_attr_var_queue_len);
        machine.unwind_trail(self.prev_tr, curr_tr);

        let st = &mut machine.machine_st;
        st.b = self.prev_b;
        st.b0 = self.prev_b0;
        st.e = self.prev_e;
        st.cp = self.prev_cp;
        st.tr = self.prev_tr;
        st.hb = self.prev_hb;
        st.block = self.prev_block;
        st.scc_block = self.prev_scc_block;
        st.cont_pts.clone_from(&self.prev_cont_pts);
        st.run_cleaners_fn = self.prev_run_cleaners_fn;
        st.trail.truncate(self.prev_tr);
        st.stack.truncate(stub_b);
        st.heap.truncate(self.prev_h);
        st.pdl.clear();
        st.fail = false;
        st.ball.reset();
    }
}

/// An iterator though the leaf answers of a query.
pub struct QueryState<'a> {
    machine: &'a mut Machine,
    term: TermWriteResult,
    stub_b: usize,
    var_names: IndexMap<HeapCellValue, VarPtr>,
    called: bool,
    cleanup: QueryCleanup,
}

impl Drop for QueryState<'_> {
    fn drop(&mut self) {
        self.cleanup.restore(self.machine, self.stub_b);
    }
}

impl Iterator for QueryState<'_> {
    type Item = Result<LeafAnswer, Term>;

    fn next(&mut self) -> Option<Self::Item> {
        let var_names = &mut self.var_names;
        let term_write_result = &self.term;
        let machine = &mut self.machine;

        // No more choicepoints, end iteration
        if self.called && machine.machine_st.b <= self.stub_b {
            return None;
        }

        let was_active = std::mem::replace(&mut machine.indices.extension_cursors.active, true);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| machine.dispatch_loop()));
        machine.indices.extension_cursors.active = was_active;
        if let Err(payload) = result {
            std::panic::resume_unwind(payload);
        }

        self.called = true;

        if !machine.machine_st.ball.stub.is_empty() {
            // NOTE: this means an exception was thrown, at which
            // point we backtracked to the stub choice point.
            // this should halt the search for solutions as it
            // does in the Scryer top-level. the exception term is
            // contained in self.machine_st.ball.
            let h = match machine
                .machine_st
                .ball
                .copy_and_align_to(&mut machine.machine_st.heap)
            {
                Ok(h) => h,
                Err(err) => {
                    let resource_error_offset =
                        err.resource_error_offset(&mut machine.machine_st.heap);
                    return Some(Err(Term::from_heapcell(
                        machine,
                        machine.machine_st.heap[resource_error_offset],
                        &mut IndexMap::new(),
                    )));
                }
            };

            let exception_term =
                Term::from_heapcell(machine, machine.machine_st.heap[h], &mut var_names.clone());

            if let Term::Compound(functor, args) = &exception_term
                && functor == "error"
                && args.len() == 2
            {
                // We have an error
                return Some(Err(exception_term));
            }

            // We have an exception that is not an error
            return Some(Ok(LeafAnswer::Exception(exception_term)));
        }

        if machine.machine_st.p == LIB_QUERY_SUCCESS {
            if term_write_result.var_dict.is_empty() {
                self.machine.machine_st.backtrack();
                return Some(Ok(LeafAnswer::True));
            }
        } else if machine.machine_st.p == BREAK_FROM_DISPATCH_LOOP_LOC {
            return Some(Ok(LeafAnswer::False));
        }

        let mut bindings: BTreeMap<String, Term> = BTreeMap::new();

        let var_dict = &term_write_result.var_dict;

        for (var_key, term_to_be_printed) in var_dict.iter() {
            let mut var_name = var_key.to_string();
            if var_name.starts_with('_') {
                let should_print = var_names.values().any(|x| match x.borrow().clone() {
                    Var::Named(v) => *v == *var_name,
                    _ => false,
                });
                if !should_print {
                    continue;
                }
            }

            let mut term =
                Term::from_heapcell(machine, *term_to_be_printed, &mut var_names.clone());

            if let Term::Var(ref term_str) = term {
                if *term_str == var_name {
                    continue;
                }

                // Var dict is in the order things appear in the query. If var_name appears
                // after term in the query, switch their places.
                let var_name_idx = var_dict
                    .get_index_of(&VarKey::VarPtr(Var::from(var_name.clone()).into()))
                    .unwrap();
                let term_idx =
                    var_dict.get_index_of(&VarKey::VarPtr(Var::from(term_str.clone()).into()));
                if let Some(idx) = term_idx
                    && idx < var_name_idx
                {
                    let new_term = Term::Var(var_name);
                    let new_var_name = term_str.into();
                    term = new_term;
                    var_name = new_var_name;
                }
            }

            bindings.insert(var_name, term);
        }

        // NOTE: there are outstanding choicepoints, backtrack
        // through them for further solutions. if
        // self.machine_st.b == stub_b we've backtracked to the stub
        // choice point, so we should break.
        self.machine.machine_st.backtrack();

        Some(Ok(LeafAnswer::LeafAnswer { bindings }))
    }
}

impl Machine {
    /// Loads a module into the [`Machine`] from a string.
    pub fn load_module_string(&mut self, module_name: &str, program: impl Into<String>) {
        let stream = Stream::from_owned_string(program.into(), &mut self.machine_st.arena);
        self.load_file(module_name, stream);
    }

    /// Consults a module into the [`Machine`] from a string.
    pub fn consult_module_string(&mut self, module_name: &str, program: impl Into<String>) {
        let stream = Stream::from_owned_string(program.into(), &mut self.machine_st.arena);
        self.machine_st.registers[1] = stream_as_cell!(stream);
        self.machine_st.registers[2] = atom_as_cell!(&atom_table::AtomTable::build_with(
            &self.machine_st.atom_tbl,
            module_name
        ));

        self.run_module_predicate(atom!("loader"), (atom!("consult_stream"), 2));
    }

    pub(crate) fn allocate_stub_choice_point(&mut self) -> Result<(), AllocError> {
        // NOTE: create a choice point to terminate the dispatch_loop
        // if an exception is thrown.

        let stub_b = self.machine_st.stack.allocate_or_frame(0)?;
        let or_frame = self.machine_st.stack.index_or_frame_mut(stub_b);

        or_frame.prelude.num_cells = 0;
        or_frame.prelude.e = 0;
        or_frame.prelude.cp = 0;
        or_frame.prelude.b = 0;
        or_frame.prelude.bp = BREAK_FROM_DISPATCH_LOOP_LOC;
        or_frame.prelude.boip = 0;
        or_frame.prelude.biip = 0;
        or_frame.prelude.tr = 0;
        or_frame.prelude.h = 0;
        or_frame.prelude.b0 = 0;
        or_frame.prelude.attr_var_queue_len = 0;

        self.machine_st.b = stub_b;
        self.machine_st.hb = self.machine_st.heap.cell_len();
        self.machine_st.block = stub_b;

        Ok(())
    }

    /// Runs a query.
    pub fn run_query(&mut self, query: impl Into<String>) -> QueryState<'_> {
        let byte_stream = ByteStream::from_string(query.into());

        let mut parser = Parser::new(byte_stream, &mut self.machine_st);
        let op_dir = CompositeOpDir::new(&self.indices.op_dir, None);
        let term = parser
            .read_term(&op_dir, Tokens::Default)
            .expect("Failed to parse query");

        let cleanup = QueryCleanup::capture(&self.machine_st);
        self.allocate_stub_choice_point()
            .expect("failed to allocate stub choice point");

        // Write parsed term to heap
        let term_write_result = write_term_to_heap(&term, &mut self.machine_st.heap)
            .expect("couldn't write term to heap");

        let var_names: IndexMap<_, _> = term_write_result
            .var_dict
            .iter()
            .map(|(var_key, cell)| match var_key {
                // NOTE: not the intention behind Var::InSitu here but
                // we can hijack it to store anonymous variables
                // without creating problems.
                VarKey::AnonVar(h) => (*cell, VarPtr::from(Var::InSitu(*h))),
                VarKey::VarPtr(var_ptr) => (*cell, var_ptr.clone()),
            })
            .collect();

        // Write term to heap
        self.machine_st.registers[1] = self.machine_st.heap[term_write_result.heap_loc];

        self.machine_st.cp = LIB_QUERY_SUCCESS; // BREAK_FROM_DISPATCH_LOOP_LOC;
        let call_index_p = self
            .indices
            .code_dir
            .get(&(atom!("call"), 1))
            .cloned()
            .map(|offset| {
                self.machine_st
                    .arena
                    .code_index_tbl
                    .get_entry(offset.into())
                    .p() as usize
            })
            .expect("couldn't get code index");

        self.machine_st.execute_at_index(1, call_index_p);

        let stub_b = self.machine_st.b;
        QueryState {
            machine: self,
            term: term_write_result,
            stub_b,
            var_names,
            called: false,
            cleanup,
        }
    }

    /// Runs an already-installed predicate in module `user` directly without parsing text.
    ///
    /// # Errors
    /// Returns an error if `name/arity` is undefined, exceeds `MAX_ARITY`, or heap allocation fails.
    pub fn run_predicate(&mut self, name: &str, args: &[Term]) -> Result<QueryState<'_>, String> {
        self.run_predicate_with_out(name, args, None)
    }

    /// Runs an already-installed predicate in module `user`, reporting bindings only for `out_var`.
    ///
    /// Keeping `out_var` alone in `var_dict` prevents Scryer's variable-alias swap from renaming
    /// the output variable to an earlier input variable when the two unify.
    ///
    /// # Errors
    /// Returns an error if `name/arity` is undefined, exceeds `MAX_ARITY`, or heap allocation fails.
    pub fn run_predicate_for_var(
        &mut self,
        name: &str,
        args: &[Term],
        out_var: &str,
    ) -> Result<QueryState<'_>, String> {
        self.run_predicate_with_out(name, args, Some(out_var))
    }

    fn run_predicate_with_out(
        &mut self,
        name: &str,
        args: &[Term],
        out_var: Option<&str>,
    ) -> Result<QueryState<'_>, String> {
        if args.len() > MAX_ARITY {
            return Err(format!("exceeded max arity ({MAX_ARITY})"));
        }

        let atom = AtomTable::build_with(&self.machine_st.atom_tbl, name);
        let Some(offset) = self.indices.code_dir.get(&(atom, args.len())).cloned() else {
            return Err(format!("undefined predicate {name}/{}", args.len()));
        };
        let index_ptr = self
            .machine_st
            .arena
            .code_index_tbl
            .get_entry(offset.into());

        let (p, is_dynamic) = match index_ptr.tag() {
            IndexPtrTag::Index => (index_ptr.p() as usize, false),
            IndexPtrTag::DynamicIndex => (index_ptr.p() as usize, true),
            IndexPtrTag::DynamicUndefined => (BREAK_FROM_DISPATCH_LOOP_LOC, false),
            IndexPtrTag::Undefined => {
                return Err(format!("undefined predicate {name}/{}", args.len()));
            }
        };

        let cleanup = QueryCleanup::capture(&self.machine_st);
        self.allocate_stub_choice_point()
            .map_err(|_| "failed to allocate stub choice point".to_string())?;
        let stub_b = self.machine_st.b;

        let mut var_dict: IndexMap<VarKey, HeapCellValue, FxBuildHasher> =
            IndexMap::with_hasher(FxBuildHasher::default());
        let mut var_names: IndexMap<HeapCellValue, VarPtr> = IndexMap::new();
        let mut vars_seen: Vec<(&str, HeapCellValue)> = Vec::new();

        let write_res = (|| -> Result<(), String> {
            for (idx, arg) in args.iter().enumerate() {
                write_lib_term_to_target(
                    &mut self.machine_st,
                    WriteTarget::Register(idx + 1),
                    arg,
                    out_var,
                    &mut vars_seen,
                    &mut var_names,
                    &mut var_dict,
                )?;
            }
            Ok(())
        })();

        if let Err(err) = write_res {
            cleanup.restore(self, stub_b);
            return Err(err);
        }

        if p == BREAK_FROM_DISPATCH_LOOP_LOC {
            self.machine_st.p = BREAK_FROM_DISPATCH_LOOP_LOC;
        } else {
            self.machine_st.cp = LIB_QUERY_SUCCESS;
            if is_dynamic {
                self.machine_st.dynamic_mode = FirstOrNext::First;
            }
            self.machine_st.execute_at_index(args.len(), p);
        }

        Ok(QueryState {
            machine: self,
            term: TermWriteResult {
                heap_loc: cleanup.prev_h,
                var_dict,
            },
            stub_b,
            var_names,
            called: false,
            cleanup,
        })
    }
}

enum WriteTarget {
    Register(usize),
    Heap(usize),
}

fn write_lib_term_to_target<'t>(
    machine_st: &mut crate::machine::machine_state::MachineState,
    root_target: WriteTarget,
    root_term: &'t Term,
    out_var: Option<&str>,
    vars_seen: &mut Vec<(&'t str, HeapCellValue)>,
    var_names: &mut IndexMap<HeapCellValue, VarPtr>,
    var_dict: &mut IndexMap<VarKey, HeapCellValue, FxBuildHasher>,
) -> Result<(), String> {
    let mut stack: Vec<(WriteTarget, &'t Term)> = vec![(root_target, root_term)];

    while let Some((target, term)) = stack.pop() {
        let cell = match term {
            Term::Atom(s) => {
                let atom = AtomTable::build_with(&machine_st.atom_tbl, s);
                atom_as_cell!(atom)
            }
            Term::Integer(i) => {
                let small = i64::try_from(i)
                    .ok()
                    .and_then(|n| Fixnum::build_with_checked(n).ok());
                match small {
                    Some(fx) => HeapCellValue::from(Literal::Fixnum(fx)),
                    None => {
                        let ptr = arena_alloc!(i.clone(), &mut machine_st.arena);
                        HeapCellValue::from(Literal::Integer(ptr))
                    }
                }
            }
            Term::Rational(r) => {
                let ptr = arena_alloc!(r.clone(), &mut machine_st.arena);
                HeapCellValue::from(Literal::Rational(ptr))
            }
            Term::Float(f) => {
                let ordered = ordered_float::OrderedFloat(*f);
                let offset = machine_st.arena.f64_tbl.build_with(ordered);
                HeapCellValue::from(Literal::F64(offset, ordered))
            }
            Term::String(s) => {
                if s.is_empty() {
                    empty_list_as_cell!()
                } else {
                    machine_st
                        .heap
                        .allocate_cstr(s.as_bytes())
                        .map_err(|_| "heap allocation failed".to_string())?
                }
            }
            Term::Var(name) if name == "_" => {
                let h = machine_st.heap.cell_len();
                let c = heap_loc_as_cell!(h);
                machine_st
                    .heap
                    .push_cell(c)
                    .map_err(|_| "heap allocation failed".to_string())?;
                var_names.insert(c, VarPtr::from(Var::InSitu(h)));
                if out_var.is_none() {
                    var_dict.insert(VarKey::AnonVar(h), c);
                }
                c
            }
            Term::Var(name) => {
                if let Some(&(_, existing)) = vars_seen.iter().find(|(n, _)| *n == name.as_str()) {
                    existing
                } else {
                    let h = machine_st.heap.cell_len();
                    let c = heap_loc_as_cell!(h);
                    machine_st
                        .heap
                        .push_cell(c)
                        .map_err(|_| "heap allocation failed".to_string())?;
                    let var_ptr = VarPtr::from(name.as_str());
                    vars_seen.push((name.as_str(), c));
                    var_names.insert(c, var_ptr.clone());
                    if out_var.is_none() || out_var == Some(name.as_str()) {
                        var_dict.insert(VarKey::VarPtr(var_ptr), c);
                    }
                    c
                }
            }
            Term::List(items) if items.is_empty() => empty_list_as_cell!(),
            Term::List(items) => {
                let base_h = machine_st.heap.cell_len();
                for i in 0..items.len() {
                    let cell_h = base_h + i * 2;
                    // Reserve head and tail slots; tail points to next cons cell or `[]`.
                    machine_st
                        .heap
                        .push_cell(empty_list_as_cell!())
                        .map_err(|_| "heap allocation failed".to_string())?;
                    let next = if i + 1 < items.len() {
                        list_loc_as_cell!(cell_h + 2)
                    } else {
                        empty_list_as_cell!()
                    };
                    machine_st
                        .heap
                        .push_cell(next)
                        .map_err(|_| "heap allocation failed".to_string())?;
                }
                for (i, item) in items.iter().enumerate().rev() {
                    stack.push((WriteTarget::Heap(base_h + i * 2), item));
                }
                list_loc_as_cell!(base_h)
            }
            Term::Compound(name, args) if name == "[|]" && args.len() == 2 => {
                let h = machine_st.heap.cell_len();
                machine_st
                    .heap
                    .push_cell(empty_list_as_cell!())
                    .map_err(|_| "heap allocation failed".to_string())?;
                machine_st
                    .heap
                    .push_cell(empty_list_as_cell!())
                    .map_err(|_| "heap allocation failed".to_string())?;
                stack.push((WriteTarget::Heap(h + 1), &args[1]));
                stack.push((WriteTarget::Heap(h), &args[0]));
                list_loc_as_cell!(h)
            }
            Term::Compound(name, args) if args.is_empty() => {
                let atom = AtomTable::build_with(&machine_st.atom_tbl, name);
                atom_as_cell!(atom)
            }
            Term::Compound(name, args) => {
                if args.len() > MAX_ARITY {
                    return Err(format!("exceeded max arity ({MAX_ARITY})"));
                }
                let atom = AtomTable::build_with(&machine_st.atom_tbl, name);
                let h = machine_st.heap.cell_len();
                machine_st
                    .heap
                    .push_cell(atom_as_cell!(atom, args.len()))
                    .map_err(|_| "heap allocation failed".to_string())?;
                for _ in 0..args.len() {
                    machine_st
                        .heap
                        .push_cell(empty_list_as_cell!())
                        .map_err(|_| "heap allocation failed".to_string())?;
                }
                for (i, arg) in args.iter().enumerate().rev() {
                    stack.push((WriteTarget::Heap(h + 1 + i), arg));
                }
                str_loc_as_cell!(h)
            }
        };

        match target {
            WriteTarget::Register(r) => machine_st.registers[r] = cell,
            WriteTarget::Heap(h) => machine_st.heap[h] = cell,
        }
    }

    Ok(())
}

#[test]
fn test_count_to_letter_code() {
    for idx in 0..1000 {
        // ensure the debug assert doesn't trigger
        count_to_letter_code(idx);
    }
}
