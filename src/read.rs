#[cfg(feature = "repl")]
pub mod fallback_mode;
#[cfg(feature = "repl")]
pub mod user_interaction;

use crate::parser::ast::*;
use crate::parser::lexer::Lexer;
use crate::parser::parser::*;

use crate::arena::alloc::*;
use crate::arena::opt_in_buf_reader::*;
use crate::arena::stream_layout::*;
use crate::atom_table::*;
use crate::forms::*;
use crate::iterators::*;
use crate::machine::heap::*;
use crate::machine::lib_machine::Term as HostTerm;
use crate::machine::machine_errors::*;
use crate::machine::machine_indices::*;
use crate::machine::machine_state::MachineState;
use crate::offset_table::OffsetTable;
use crate::types::*;

use fxhash::{FxBuildHasher, FxHashMap};

use std::collections::VecDeque;

type SubtermDeque = VecDeque<(usize, usize)>;

pub(crate) fn devour_whitespace<R: GraphemeRead>(
    lexer: &mut Lexer<'_, R>,
) -> Result<bool, ParserError> {
    match lexer.scan_for_layout() {
        Err(e) if e.is_unexpected_eof() => Ok(true),
        Err(e) => Err(e),
        Ok(_) => Ok(false),
    }
}

pub(crate) fn error_after_read_term<R>(
    err: ParserError,
    prior_num_lines_read: usize,
    parser: &Parser<R>,
) -> CompilationError {
    if err.is_unexpected_eof() {
        let location = &parser.lexer.location;

        // rough overlap with errors 8.14.1.3 k) & l) of the ISO standard here
        if !(location.line() == prior_num_lines_read && location.column() == 0) {
            return CompilationError::from(parser.lexer.incomplete_reduction());
        }
    }

    CompilationError::from(err)
}

impl MachineState {
    pub(crate) fn read(
        &mut self,
        mut inner: Stream,
        op_dir: &OpDir,
    ) -> Result<TermWriteResult, CompilationError> {
        let (term, num_lines_read) = {
            let prior_num_lines_read = inner.lines_read;
            let mut parser = Parser::new(inner, self);
            let op_dir = CompositeOpDir::new(op_dir, None);

            parser.add_lines_read(prior_num_lines_read);

            let term = parser
                .read_term(&op_dir, Tokens::Default)
                .map_err(|err| error_after_read_term(err, prior_num_lines_read, &parser))?;

            (term, parser.lines_read() - prior_num_lines_read)
        };

        inner.lines_read += num_lines_read;
        write_term_to_heap(&term, &mut self.heap)
    }
}

#[inline]
pub(crate) fn write_term_to_heap(
    term: &Term,
    heap: &mut Heap,
) -> Result<TermWriteResult, CompilationError> {
    let term_writer = TermWriter::new(heap, HeapVarDict::with_hasher(FxBuildHasher::default()));
    let (heap_loc, var_dict) = term_writer.write_nodes(
        breadth_first_iter(term, RootIterationPolicy::Iterated).map(WriteNode::from),
    )?;
    Ok(TermWriteResult { heap_loc, var_dict })
}

trait VarSlotMap<K> {
    fn get_slot(&self, key: &K) -> Option<HeapCellValue>;
    fn insert_slot(&mut self, key: K, value: HeapCellValue);
    fn insert_anon(&mut self, _heap_offset: usize, _value: HeapCellValue) {}
}

impl VarSlotMap<VarKey> for HeapVarDict {
    #[inline]
    fn get_slot(&self, key: &VarKey) -> Option<HeapCellValue> {
        self.get(key).copied()
    }

    #[inline]
    fn insert_slot(&mut self, key: VarKey, value: HeapCellValue) {
        self.insert(key, value);
    }

    #[inline]
    fn insert_anon(&mut self, heap_offset: usize, value: HeapCellValue) {
        self.insert(VarKey::AnonVar(heap_offset), value);
    }
}

impl<'a> VarSlotMap<&'a str> for FxHashMap<&'a str, HeapCellValue> {
    #[inline]
    fn get_slot(&self, key: &&'a str) -> Option<HeapCellValue> {
        self.get(key).copied()
    }

    #[inline]
    fn insert_slot(&mut self, key: &'a str, value: HeapCellValue) {
        self.insert(key, value);
    }
}

enum WriteNode<K> {
    Pair,
    Compound(Atom, usize),
    Variable(K),
    Anonymous,
    Literal(HeapCellValue),
    External(HeapCellValue),
    CompleteString(std::rc::Rc<String>),
    PartialString(std::rc::Rc<String>),
}

impl From<TermRef<'_>> for WriteNode<VarKey> {
    fn from(term: TermRef<'_>) -> Self {
        match term {
            TermRef::Cons(..) => Self::Pair,
            TermRef::Clause(_, _, name, args) => Self::Compound(name, args.len()),
            TermRef::Var(_, _, var) => Self::Variable(VarKey::VarPtr(var)),
            TermRef::AnonVar(_) => Self::Anonymous,
            TermRef::Literal(_, _, value) => Self::Literal((*value).into()),
            TermRef::Stream(_, _, value) => Self::External(value.into()),
            TermRef::Process(_, _, value) => Self::External(value.into()),
            TermRef::CompleteString(_, _, value) => Self::CompleteString(value),
            TermRef::PartialString(_, _, value, _) => Self::PartialString(value),
        }
    }
}

pub(crate) enum HostMatchWriteError {
    UnsupportedTerm,
    Compilation(CompilationError),
}

enum HostNode<'a> {
    Term(&'a HostTerm),
    List(&'a [HostTerm]),
}

pub(crate) fn write_host_match_list(
    rows: &[HostTerm],
    atom_tbl: &AtomTable,
    arena: &mut Arena,
    heap: &mut Heap,
) -> Result<usize, HostMatchWriteError> {
    write_host_nodes(HostNode::List(rows), rows, atom_tbl, arena, heap, false, &[])
}

/// Writes a host term to the heap, rejecting unsupported variants before mutation.
pub(crate) fn write_host_term(
    term: &HostTerm,
    atom_tbl: &AtomTable,
    arena: &mut Arena,
    heap: &mut Heap,
) -> Result<usize, HostMatchWriteError> {
    write_host_nodes(
        HostNode::Term(term),
        std::slice::from_ref(term),
        atom_tbl,
        arena,
        heap,
        true,
        &[],
    )
}

/// Writes a host term using existing heap cells for the supplied variable names.
pub(crate) fn write_host_term_with_variables<'a>(
    term: &'a HostTerm, atom_tbl: &AtomTable, arena: &mut Arena, heap: &mut Heap,
    variables: &[(&'a str, HeapCellValue)],
) -> Result<usize, HostMatchWriteError> {
    write_host_nodes(HostNode::Term(term), std::slice::from_ref(term), atom_tbl, arena, heap, true, variables)
}

fn write_host_nodes<'a>(
    root: HostNode<'a>,
    roots: &'a [HostTerm],
    atom_tbl: &AtomTable,
    arena: &mut Arena,
    heap: &mut Heap,
    generic: bool,
    variables: &[(&'a str, HeapCellValue)],
) -> Result<usize, HostMatchWriteError> {
    // Pre-validate so unsupported terms leave heap, arena, and atom table untouched.
    let mut pending = vec![roots.iter()];
    while let Some(items) = pending.last_mut() {
        match items.next() {
            Some(HostTerm::Rational(_) | HostTerm::String(_)) if !generic => {
                return Err(HostMatchWriteError::UnsupportedTerm);
            }
            Some(HostTerm::Compound(_, args) | HostTerm::List(args)) => pending.push(args.iter()),
            Some(_) => {}
            None => {
                pending.pop();
            }
        }
    }

    let mut queue = VecDeque::from([root]);
    let nodes = std::iter::from_fn(|| {
        let mut next = queue.pop_front()?;
        if let HostNode::Term(HostTerm::List(items)) = next {
            next = HostNode::List(items);
        }
        let node = match next {
            HostNode::List([head, tail @ ..]) => {
                queue.push_back(HostNode::Term(head));
                queue.push_back(HostNode::List(tail));
                WriteNode::Pair
            }
            HostNode::List([]) => WriteNode::Literal(Literal::Atom(atom!("[]")).into()),
            HostNode::Term(HostTerm::Compound(name, args)) => {
                if name == "[|]" && args.len() == 2 {
                    queue.extend(args.iter().map(HostNode::Term));
                    WriteNode::Pair
                } else if args.is_empty() {
                    WriteNode::Literal(Literal::Atom(AtomTable::build_with(atom_tbl, name)).into())
                } else {
                    queue.extend(args.iter().map(HostNode::Term));
                    WriteNode::Compound(AtomTable::build_with(atom_tbl, name), args.len())
                }
            }
            HostNode::Term(HostTerm::Atom(name)) => {
                WriteNode::Literal(Literal::Atom(AtomTable::build_with(atom_tbl, name)).into())
            }
            HostNode::Term(HostTerm::Integer(value)) => {
                let small = i64::try_from(value)
                    .ok()
                    .and_then(|n| Fixnum::build_with_checked(n).ok());
                let literal = match small {
                    Some(value) => Literal::Fixnum(value),
                    None => Literal::Integer(arena_alloc!(value.clone(), arena)),
                };
                WriteNode::Literal(literal.into())
            }
            HostNode::Term(HostTerm::Float(value)) => {
                let value = ordered_float::OrderedFloat(*value);
                let offset = arena.f64_tbl.build_with(value);
                WriteNode::Literal(Literal::F64(offset, value).into())
            }
            HostNode::Term(HostTerm::Rational(value)) => {
                WriteNode::Literal(Literal::Rational(arena_alloc!(value.clone(), arena)).into())
            }
            HostNode::Term(HostTerm::String(value)) if value.is_empty() => {
                WriteNode::Literal(Literal::Atom(atom!("[]")).into())
            }
            HostNode::Term(HostTerm::String(value)) => {
                WriteNode::CompleteString(std::rc::Rc::new(value.clone()))
            }
            HostNode::Term(HostTerm::Var(name)) => WriteNode::Variable(name.as_str()),
            HostNode::Term(HostTerm::List(_)) => {
                unreachable!("host terms were validated and list nodes normalized")
            }
        };
        Some(node)
    });
    let start = heap.cell_len();
    match TermWriter::new(heap, variables.iter().copied().collect::<FxHashMap<_, _>>()).write_nodes(nodes) {
        Ok((heap_loc, _)) => Ok(heap_loc),
        Err(error) => {
            heap.truncate(start);
            Err(HostMatchWriteError::Compilation(error))
        }
    }
}

#[derive(Debug)]
struct TermWriter<'a, D> {
    heap: &'a mut Heap,
    queue: SubtermDeque,
    var_dict: D,
}

#[derive(Debug)]
pub struct TermWriteResult {
    pub heap_loc: usize,
    pub var_dict: HeapVarDict,
}

impl<'a, D> TermWriter<'a, D> {
    #[inline]
    fn new(heap: &'a mut Heap, var_dict: D) -> Self {
        TermWriter {
            heap,
            queue: SubtermDeque::new(),
            var_dict,
        }
    }

    #[inline]
    fn fill_child_slot(&mut self, value: Option<HeapCellValue>) -> Option<usize> {
        let (arity, site) = self.queue.pop_front()?;
        if let Some(value) = value {
            self.heap[site] = value;
        }
        if arity > 1 {
            self.queue.push_front((arity - 1, site + 1));
        }
        Some(site)
    }

    #[inline]
    fn push_stub_addr(&mut self) -> Result<(), CompilationError> {
        let h = self.heap.cell_len();
        self.push_cell(heap_loc_as_cell!(h))
    }

    #[inline]
    fn push_cell(&mut self, cell: HeapCellValue) -> Result<(), CompilationError> {
        Ok(self.heap.push_cell(cell)?)
    }

    fn write_nodes<K>(
        mut self,
        nodes: impl IntoIterator<Item = WriteNode<K>>,
    ) -> Result<(usize, D), CompilationError>
    where
        D: VarSlotMap<K>,
    {
        let heap_loc = self.heap.cell_len();
        for (index, node) in nodes.into_iter().enumerate() {
            let root = index == 0;
            let h = self.heap.cell_len();
            let addr = match node {
                WriteNode::Pair => {
                    let pair = h + usize::from(root);
                    let addr = list_loc_as_cell!(pair);
                    if root {
                        self.push_cell(addr)?;
                    }
                    self.queue.push_back((2, pair));
                    self.push_stub_addr()?;
                    self.push_stub_addr()?;
                    addr
                }
                WriteNode::Compound(name, arity) => {
                    if arity > MAX_ARITY {
                        return Err(CompilationError::ExceededMaxArity);
                    }
                    let header = h + usize::from(root);
                    let addr = if arity == 0 {
                        heap_loc_as_cell!(header)
                    } else {
                        str_loc_as_cell!(header)
                    };
                    if root {
                        self.push_cell(addr)?;
                    }
                    if arity > 0 {
                        self.queue.push_back((arity, header + 1));
                    }
                    self.push_cell(atom_as_cell!(name, arity))?;
                    for _ in 0..arity {
                        self.push_stub_addr()?;
                    }
                    addr
                }
                WriteNode::Literal(value) => {
                    if root {
                        self.push_cell(value)?;
                    }
                    value
                }
                WriteNode::External(value) => value,
                WriteNode::Anonymous | WriteNode::Variable(_) => {
                    if root {
                        let existing = match &node {
                            WriteNode::Variable(key) => self.var_dict.get_slot(key),
                            _ => None,
                        };
                        let addr = existing.unwrap_or_else(|| heap_loc_as_cell!(h));
                        if let WriteNode::Variable(key) = node && existing.is_none() {
                            self.var_dict.insert_slot(key, addr);
                        }
                        self.push_cell(addr)?;
                    } else {
                        let addr = match &node {
                            WriteNode::Variable(key) => self.var_dict.get_slot(key),
                            _ => None,
                        };
                        if let Some(site) = self.fill_child_slot(addr)
                            && addr.is_none()
                        {
                            let cell = heap_loc_as_cell!(site);
                            match node {
                                WriteNode::Variable(key) => self.var_dict.insert_slot(key, cell),
                                _ => self.var_dict.insert_anon(h, cell),
                            }
                        }
                    }
                    continue;
                }
                WriteNode::CompleteString(text) => {
                    if root {
                        self.push_stub_addr()?;
                    }
                    let cell = self.heap.allocate_cstr(text.as_bytes())?;
                    let string = self.heap.cell_len();
                    self.push_cell(cell)?;
                    if root {
                        self.heap[h] = cell;
                    }
                    heap_loc_as_cell!(string)
                }
                WriteNode::PartialString(text) => {
                    if root {
                        self.push_stub_addr()?;
                    }
                    let cell = self.heap.allocate_pstr(text.as_bytes())?;
                    let tail = self.heap.cell_len();
                    self.push_stub_addr()?;
                    if root {
                        self.heap[h] = cell;
                    } else {
                        self.push_cell(cell)?;
                    }
                    self.queue.push_back((1, tail));
                    heap_loc_as_cell!(tail + 1)
                }
            };
            if !root {
                self.fill_child_slot(Some(addr));
            }
        }
        Ok((heap_loc, self.var_dict))
    }
}

#[cfg(test)]
mod host_term_writer_tests {
    use super::*;

    #[test]
    fn seeded_root_and_nested_variables_reuse_heap_cell() {
        let atoms = AtomTable::new().unwrap();
        let mut arena = Arena::new().unwrap();
        let mut heap = Heap::new();
        let original = heap_loc_as_cell!(heap.cell_len());
        heap.push_cell(original).unwrap();
        let root = HostTerm::Var("X".into());
        let index = write_host_term_with_variables(&root, &atoms, &mut arena, &mut heap, &[("X", original)]).ok().unwrap();
        assert_eq!(heap[index], original);
        let nested = HostTerm::Compound("f".into(), vec![root]);
        let index = write_host_term_with_variables(&nested, &atoms, &mut arena, &mut heap, &[("X", original)]).ok().unwrap();
        assert_eq!(heap[index + 2], original);
    }

    #[test]
    fn extension_bindings_preserve_aliases_and_backtracking() {
        let mut machine = crate::MachineBuilder::default().build();
        machine.register_foreign_call_with_bindings("bind", 2, |args| {
            let (HostTerm::Var(x), HostTerm::Var(y)) = (&args[0], &args[1]) else { return Err("expected variables".into()) };
            Ok((HostTerm::Var(x.clone()), vec![(x.clone(), HostTerm::Var(y.clone())), (y.clone(), HostTerm::atom("a"))]))
        });
        let answers = machine.run_query("('$extension_call'(bind, [X,Y], Z), X=b ; X=ok).").collect::<Result<Vec<_>, _>>().unwrap();
        assert_eq!(answers.len(), 1);
        assert!(format!("{answers:?}").contains("ok"));
        let answers = machine.run_query("'$extension_call'(bind, [X,Y], Z), X=a, Y=a, Z=a.").collect::<Result<Vec<_>, _>>().unwrap();
        assert_eq!(answers.len(), 1);
        assert!(!format!("{answers:?}").contains("False"));
    }

    #[test]
    fn extension_fresh_variables_share_identity() {
        let mut machine = crate::MachineBuilder::default().build();
        machine.register_foreign_call_with_bindings("fresh", 1, |args| {
            let HostTerm::Var(x) = &args[0] else { return Err("expected variable".into()) };
            let fresh = HostTerm::Var("fresh".into());
            Ok((HostTerm::Compound("pair".into(), vec![fresh.clone(), fresh.clone()]), vec![(x.clone(), fresh)]))
        });
        let ok = machine.run_query("'$extension_call'(fresh, [X], pair(A,B)), X=a, A=a, B=a.").collect::<Result<Vec<_>, _>>().unwrap();
        assert!(!format!("{ok:?}").contains("False"));
        let fail = machine.run_query("'$extension_call'(fresh, [X], pair(A,B)), X=a, B=b.").collect::<Result<Vec<_>, _>>().unwrap();
        assert!(format!("{fail:?}").contains("False") || fail.is_empty());
    }

    #[test]
    fn extension_registration_replacement_and_unknown_variables() {
        let mut machine = crate::MachineBuilder::default().build();
        machine.register_foreign_call_with_bindings("replace", 0, |_| Ok((HostTerm::atom("old"), vec![])));
        machine.register_foreign_call("replace", 0, |_| Ok(HostTerm::atom("new")));
        let result = machine.run_query("'$extension_call'(replace, [], new).").collect::<Result<Vec<_>, _>>().unwrap();
        assert!(!format!("{result:?}").contains("False"));
        machine.register_foreign_call_with_bindings("replace", 0, |_| Ok((HostTerm::atom("latest"), vec![])));
        let result = machine.run_query("'$extension_call'(replace, [], latest).").collect::<Result<Vec<_>, _>>().unwrap();
        assert!(!format!("{result:?}").contains("False"));
        machine.register_foreign_call_with_bindings("badvar", 0, |_| Ok((HostTerm::atom("ok"), vec![("unknown".into(), HostTerm::atom("x"))])));
        assert!(machine.run_query("'$extension_call'(badvar, [], X).").collect::<Result<Vec<_>, _>>().is_err());
        let result = machine.run_query("'$extension_call'(replace, [], latest).").collect::<Result<Vec<_>, _>>().unwrap();
        assert!(!format!("{result:?}").contains("False"));
    }

    #[test]
    fn unsupported_terms_do_not_change_heap() {
        let atoms = AtomTable::new().unwrap();
        let mut arena = Arena::new().unwrap();
        let mut heap = Heap::new();
        let before = heap.cell_len();
        let value = HostTerm::List(vec![HostTerm::String("abc".into())]);
        assert!(matches!(
            write_host_match_list(&[value], &atoms, &mut arena, &mut heap),
            Err(HostMatchWriteError::UnsupportedTerm)
        ));
        assert_eq!(heap.cell_len(), before);
    }

    #[test]
    fn writes_string_and_rational_terms() {
        let atoms = AtomTable::new().unwrap();
        let mut arena = Arena::new().unwrap();
        let mut heap = Heap::new();
        for term in [
            HostTerm::String("hello".into()),
            HostTerm::String(String::new()),
            HostTerm::Rational(dashu::Rational::from(3)),
        ] {
            assert!(write_host_term(&term, &atoms, &mut arena, &mut heap).is_ok());
        }
    }

    #[test]
    fn roundtrip_nested_strings_rationals_and_variables() {
        let mut machine = crate::MachineBuilder::default().build();
        let value = HostTerm::Compound("pair".into(), vec![
            HostTerm::String("héllo".into()),
            HostTerm::Rational(dashu::Rational::from(3)),
            HostTerm::Var("X".into()), HostTerm::Var("X".into()),
        ]);
        let st = &mut machine.machine_st;
        let index = write_host_term(&value, &st.atom_tbl, &mut st.arena, &mut st.heap).ok().expect("write term");
        let cell = machine.machine_st.heap[index];
        let result = HostTerm::from_heapcell(&mut machine, cell, &mut Default::default());
        match result {
            HostTerm::Compound(name, args) => {
                assert_eq!(name, "pair");
                assert_eq!(args[0], HostTerm::String("héllo".into()));
                assert_eq!(args[1], HostTerm::Rational(dashu::Rational::from(3)));
                assert_eq!(args[2], args[3]);
            }
            other => panic!("unexpected result: {other:?}"),
        }
    }

    #[test]
    fn roundtrip_root_strings_and_rational() {
        let mut machine = crate::MachineBuilder::default().build();
        for value in [HostTerm::String("héllo".into()), HostTerm::Rational(dashu::Rational::from(3))] {
            let st = &mut machine.machine_st;
            let index = write_host_term(&value, &st.atom_tbl, &mut st.arena, &mut st.heap).ok().expect("write term");
            let cell = machine.machine_st.heap[index];
            let result = HostTerm::from_heapcell(&mut machine, cell, &mut Default::default());
            assert_eq!(result, value);
        }
    }

    #[test]
    fn empty_string_decodes_as_empty_list() {
        let mut machine = crate::MachineBuilder::default().build();
        let st = &mut machine.machine_st;
        let index = write_host_term(&HostTerm::String(String::new()), &st.atom_tbl, &mut st.arena, &mut st.heap).ok().expect("write empty string");
        let cell = machine.machine_st.heap[index];
        let result = HostTerm::from_heapcell(&mut machine, cell, &mut Default::default());
        assert_eq!(result, HostTerm::List(vec![]));
    }

    #[test]
    fn writes_a_compound_term() {
        let atoms = AtomTable::new().unwrap();
        let mut arena = Arena::new().unwrap();
        let mut heap = Heap::new();
        let value = HostTerm::Compound(
            "pair".into(),
            vec![HostTerm::Atom("x".into()), HostTerm::Var("X".into())],
        );
        assert!(write_host_term(&value, &atoms, &mut arena, &mut heap).is_ok());
        assert!(heap.cell_len() > 0);
    }
}
