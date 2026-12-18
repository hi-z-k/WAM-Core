use super::*;
use crate::MachineBuilder;
use crate::arena::alloc::ArenaHeaderTag;

const REPEATED_LOAD_PROBE_PROGRAM: &str = r#"
    :- discontiguous(repeated_loader_probe_predicate/2).
    repeated_loader_probe_predicate(
        repeated_loader_probe_subject,
        repeated_loader_probe_object).
    "#;

fn repeated_loader_probe_atom_count(machine: &crate::Machine) -> usize {
    // The atom table is process-global; count only this test's long
    // dynamic atoms so parallel tests cannot perturb the assertion.
    machine
        .machine_st
        .atom_tbl
        .active_table()
        .iter()
        .filter(|atom| atom.as_str().starts_with("repeated_loader_probe_"))
        .count()
}

fn inactive_load_state_count(machine: &crate::Machine) -> usize {
    machine
        .machine_st
        .arena
        .slab_count_by_tag(ArenaHeaderTag::InactiveLoadState)
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn repeated_module_loads_keep_heap_and_atoms_stable() {
    let mut machine = MachineBuilder::default().build();

    machine.load_module_string("facts", REPEATED_LOAD_PROBE_PROGRAM);

    let heap_len = machine.machine_st.heap.cell_len();
    let atom_count = repeated_loader_probe_atom_count(&machine);
    assert!(atom_count > 0);

    for _ in 0..100 {
        machine.load_module_string("facts", REPEATED_LOAD_PROBE_PROGRAM);
        assert_eq!(machine.machine_st.heap.cell_len(), heap_len);
        assert_eq!(repeated_loader_probe_atom_count(&machine), atom_count);
    }

    let answers = machine
        .run_query(
            "repeated_loader_probe_predicate(repeated_loader_probe_subject, repeated_loader_probe_object).",
        )
        .collect::<Result<Vec<_>, _>>()
        .expect("query should execute");
    assert_eq!(answers, [LeafAnswer::True]);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn repeated_module_loads_keep_loader_state_and_stack_stable() {
    let mut machine = MachineBuilder::default().build();

    machine.load_module_string("facts", REPEATED_LOAD_PROBE_PROGRAM);

    let stack_top = machine.machine_st.stack.top();
    let trail_entries = machine.machine_st.trail.len();
    let load_contexts = machine.load_contexts.len();
    let inactive_load_states = inactive_load_state_count(&machine);

    for _ in 0..100 {
        machine.load_module_string("facts", REPEATED_LOAD_PROBE_PROGRAM);
        assert_eq!(machine.machine_st.stack.top(), stack_top);
        assert_eq!(machine.machine_st.trail.len(), trail_entries);
        assert_eq!(machine.load_contexts.len(), load_contexts);
        assert_eq!(inactive_load_state_count(&machine), inactive_load_states);
    }
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn programmatic_query() {
    let mut machine = MachineBuilder::default().build();

    machine.load_module_string(
        "facts",
        String::from(
            r#"
            triple("a", "p1", "b").
            triple("a", "p2", "b").
            "#,
        ),
    );

    let query = r#"triple("a",P,"b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(
        complete_answer,
        [
            LeafAnswer::from_bindings([("P", Term::string("p1")),]),
            LeafAnswer::from_bindings([("P", Term::string("p2")),]),
        ],
    );

    let query = r#"triple("a","p1","b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(complete_answer, [LeafAnswer::True],);

    let query = r#"triple("x","y","z")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(complete_answer, [LeafAnswer::False],);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn failing_query() {
    let mut machine = MachineBuilder::default().build();
    let query = r#"triple("a",P,"b")."#;
    let complete_answer: Result<Vec<_>, _> = machine.run_query(query).collect();

    assert_eq!(
        complete_answer,
        Err(Term::compound(
            "error",
            [
                Term::compound(
                    "existence_error",
                    [
                        Term::atom("procedure"),
                        Term::compound("/", [Term::atom("triple"), Term::integer(3)]),
                    ]
                ),
                Term::compound("/", [Term::atom("triple"), Term::integer(3)]),
            ],
        ))
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn complex_results() {
    let mut machine = MachineBuilder::default().build();
    machine.load_module_string(
        "facts",
        r#"
        :- discontiguous(subject_class/2).
        :- discontiguous(constructor/2).

        subject_class("Todo", c).
        constructor(c, '[{action: "addLink", source: "this", predicate: "todo://state", target: "todo://ready"}]').

        subject_class("Recipe", xyz).
        constructor(xyz, '[{action: "addLink", source: "this", predicate: "recipe://title", target: "literal://string:Meta%20Muffins"}]').
        "#,
    );

    let complete_answer: Vec<_> = machine
        .run_query(r#"subject_class("Todo", C), constructor(C, Actions)."#)
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([
            ("C", Term::atom("c")),
            (
                "Actions",
                Term::atom(
                    r#"[{action: "addLink", source: "this", predicate: "todo://state", target: "todo://ready"}]"#
                )
            ),
        ])],
    );

    let complete_answer: Vec<_> = machine
        .run_query(r#"subject_class("Recipe", C), constructor(C, Actions)."#)
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([
            ("C", Term::atom("xyz")),
            (
                "Actions",
                Term::atom(
                    r#"[{action: "addLink", source: "this", predicate: "recipe://title", target: "literal://string:Meta%20Muffins"}]"#
                )
            ),
        ])],
    );

    let complete_answer: Vec<_> = machine
        .run_query("subject_class(Class, _).")
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(
        complete_answer,
        [
            LeafAnswer::from_bindings([("Class", Term::string("Todo"))]),
            LeafAnswer::from_bindings([("Class", Term::string("Recipe"))]),
        ],
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn empty_predicate() {
    let mut machine = MachineBuilder::default().build();
    machine.load_module_string(
        "facts",
        r#"
        :- discontiguous(subject_class/2).
        "#,
    );

    let complete_answer: Vec<_> = machine
        .run_query("subject_class(X, _).")
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False]);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn list_results() {
    let mut machine = MachineBuilder::default().build();
    machine.load_module_string(
        "facts",
        r#"
        list([1,2,3]).
        "#,
    );

    let complete_answer: Vec<_> = machine
        .run_query("list(X).")
        .collect::<Result<_, _>>()
        .unwrap();
    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([(
            "X",
            Term::list([Term::integer(1), Term::integer(2), Term::integer(3)]),
        )])],
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn consult() {
    let mut machine = MachineBuilder::default().build();

    machine.consult_module_string(
        "facts",
        r#"
        triple("a", "p1", "b").
        triple("a", "p2", "b").
        "#,
    );

    let query = r#"triple("a",P,"b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(
        complete_answer,
        [
            LeafAnswer::from_bindings([("P", Term::string("p1"))]),
            LeafAnswer::from_bindings([("P", Term::string("p2"))]),
        ],
    );

    let query = r#"triple("a","p1","b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::True],);

    let query = r#"triple("x","y","z")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False],);

    machine.consult_module_string(
        "facts",
        r#"
            triple("a", "new", "b").
            "#,
    );

    let query = r#"triple("a","p1","b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False],);

    let query = r#"triple("a","new","b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::True]);
}

/*
#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
#[ignore = "uses old flawed interface"]
fn integration_test() {
    let mut machine = MachineBuilder::default().build();

    // File with test commands, i.e. program code to consult and queries to run
    let code = include_str!("./lib_integration_test_commands.txt");

    // Split the code into blocks
    let blocks = code.split("=====");

    let mut i = 0;
    let mut last_result: Option<_> = None;
    // Iterate over the blocks
    for block in blocks {
        // Trim the block to remove any leading or trailing whitespace
        let block = block.trim();

        // Skip empty blocks
        if block.is_empty() {
            continue;
        }

        // Check if the block is a query
        if let Some(query) = block.strip_prefix("query") {
            // Parse and execute the query
            let result = machine.run_query(query.to_string());
            assert!(result.is_ok());

            last_result = Some(result);
        } else if let Some(code) = block.strip_prefix("consult") {
            // Load the code into the machine
            machine.consult_module_string("facts", code.to_string());
        } else if let Some(result) = block.strip_prefix("result") {
            i += 1;
            if let Some(Ok(ref last_result)) = last_result {
                println!("\n\n=====Result No. {i}=======\n{last_result}\n===============");
                assert_eq!(last_result.to_string(), result.to_string().trim(),)
            }
        }
    }
}
*/

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn findall() {
    let mut machine = MachineBuilder::default().build();

    machine.consult_module_string(
        "facts",
        r#"
        triple("a", "p1", "b").
        triple("a", "p2", "b").
        "#,
    );

    let query = r#"findall([Predicate, Target], triple(_,Predicate,Target), Result)."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([(
            "Result",
            Term::list([
                Term::list([Term::string("p1"), Term::string("b")]),
                Term::list([Term::string("p2"), Term::string("b")]),
            ])
        )])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn dont_return_partial_matches() {
    let mut machine = MachineBuilder::default().build();

    machine.consult_module_string(
        "facts",
        r#"
        :- discontiguous(property_resolve/2).
        subject_class("Todo", c).
        "#,
    );

    let query = r#"property_resolve(C, "isLiked"), subject_class("Todo", C)."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False]);

    let query = r#"subject_class("Todo", C), property_resolve(C, "isLiked")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False]);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn dont_return_partial_matches_without_discountiguous() {
    let mut machine = MachineBuilder::default().build();

    machine.consult_module_string(
        "facts",
        r#"
        a("true for a").
        b("true for b").
        "#,
    );

    let query = r#"a("true for a")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::True]);

    let query = r#"a("true for a"), b("true for b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::True]);

    let query = r#"a("true for b"), b("true for b")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False]);

    let query = r#"a("true for a"), b("true for a")."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();
    assert_eq!(complete_answer, [LeafAnswer::False]);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn non_existent_predicate_should_not_cause_panic_when_other_predicates_are_defined() {
    let mut machine = MachineBuilder::default().build();

    machine.consult_module_string(
        "facts",
        r#"
        triple("a", "p1", "b").
        triple("a", "p2", "b").
        "#,
    );

    let query = r#"non_existent_predicate("a","p1","b")."#;
    let complete_answer: Result<Vec<_>, _> = machine.run_query(query).collect();

    assert_eq!(
        complete_answer,
        Err(Term::compound(
            "error",
            [
                Term::compound(
                    "existence_error",
                    [
                        Term::atom("procedure"),
                        Term::compound(
                            "/",
                            [Term::atom("non_existent_predicate"), Term::integer(3)],
                        ),
                    ],
                ),
                Term::compound(
                    "/",
                    [Term::atom("non_existent_predicate"), Term::integer(3)]
                ),
            ],
        ))
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn atom_quoting() {
    let mut machine = MachineBuilder::default().build();

    let query = "X = '.'.";
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([("X", Term::atom("."))])]
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn rational_number() {
    use crate::parser::dashu::rational::RBig;
    let mut machine = MachineBuilder::default().build();

    let query = "X is 1 rdiv 2.";
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([(
            "X",
            Term::rational(RBig::from_parts(1.into(), 2u32.into()))
        )])]
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn big_integer() {
    use crate::parser::dashu::integer::IBig;
    let mut machine = MachineBuilder::default().build();

    let query = "X is 10^100.";
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([(
            "X",
            Term::integer(IBig::from(10).pow(100))
        )])],
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn complicated_term() {
    let mut machine = MachineBuilder::default().build();

    let query = r#"X = a("asdf", [42, 2.54, asdf, a, [a,b|_], Z])."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    let expected = Term::Compound(
        // Compound term
        "a".into(),
        vec![
            Term::String("asdf".into()), // String
            Term::List(vec![
                Term::Integer(42.into()),  // Fixnum
                Term::Float(2.54),         // Float
                Term::Atom("asdf".into()), // Atom
                Term::Atom("a".into()),    // Char
                Term::Compound(
                    // Partial string
                    ".".into(),
                    vec![
                        Term::Atom("a".into()),
                        Term::Compound(
                            ".".into(),
                            vec![
                                Term::Atom("b".into()),
                                Term::Var("_A".into()), // Anonymous variable
                            ],
                        ),
                    ],
                ),
                Term::Var("Z".into()), // Named variable
            ]),
        ],
    );

    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([("X", expected)])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn issue_2341() {
    let mut machine = MachineBuilder::default().build();

    machine.load_module_string(
        "facts",
        r#"
        male(stephen).
        parent(albert,edward).
        father(F,C):-parent(F,C),male(F).
        "#,
    );

    let query = r#"father(F,C)."#;
    let complete_answer: Vec<_> = machine.run_query(query).collect::<Result<_, _>>().unwrap();

    assert_eq!(complete_answer, [LeafAnswer::False]);
}

#[test]
#[cfg_attr(miri, ignore)]
fn query_iterator_determinism() {
    let mut machine = MachineBuilder::default().build();

    {
        let mut iterator = machine.run_query("X = 1.");

        iterator.next();
        assert_eq!(iterator.next(), None);
    }

    {
        let mut iterator = machine.run_query("X = 1 ; false.");

        iterator.next();

        assert_eq!(iterator.next(), Some(Ok(LeafAnswer::False)));
        assert_eq!(iterator.next(), None);
    }

    {
        let mut iterator = machine.run_query("false.");

        assert_eq!(iterator.next(), Some(Ok(LeafAnswer::False)));
        assert_eq!(iterator.next(), None);
    }
}

#[test]
#[cfg_attr(miri, ignore)]
fn query_iterator_backtracking_when_no_variables() {
    let mut machine = MachineBuilder::default().build();

    let mut iterator = machine.run_query("true;false.");

    assert_eq!(iterator.next(), Some(Ok(LeafAnswer::True)));
    assert_eq!(iterator.next(), Some(Ok(LeafAnswer::False)));
    assert_eq!(iterator.next(), None);
}

#[test]
#[cfg_attr(miri, ignore)]
fn differentiate_anonymous_variables() {
    let mut machine = MachineBuilder::default().build();

    let complete_answer: Vec<_> = machine
        .run_query("A = [_,_], _B = 1 ; B = [_,_].")
        .collect::<Result<_, _>>()
        .unwrap();

    assert_eq!(
        complete_answer,
        [
            LeafAnswer::from_bindings([
                (
                    "A",
                    Term::list([Term::variable("_A"), Term::variable("_C")])
                ),
                ("_B", Term::integer(1)),
            ]),
            LeafAnswer::from_bindings([(
                "B",
                Term::list([Term::variable("_A"), Term::variable("_C")])
            ),]),
        ]
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn order_of_variables_in_binding() {
    let mut machine = MachineBuilder::default().build();

    let complete_answer: Vec<_> = machine
        .run_query("X = Y, Z = W.")
        .collect::<Result<_, _>>()
        .unwrap();

    assert_eq!(
        complete_answer,
        [LeafAnswer::from_bindings([
            ("X", Term::variable("Y")),
            ("Z", Term::variable("W")),
        ])]
    );
}

#[test]
#[cfg_attr(miri, ignore)]
fn errors_and_exceptions() {
    let mut machine = MachineBuilder::default().build();

    let complete_answer: Vec<_> = machine.run_query("functor(_,_,_).").collect();

    assert_eq!(
        complete_answer,
        [Err(Term::compound(
            "error",
            [
                Term::atom("instantiation_error"),
                Term::compound("/", [Term::atom("functor"), Term::integer(3)]),
            ],
        ))]
    );

    let complete_answer: Vec<_> = machine.run_query("throw(a).").collect();

    assert_eq!(
        complete_answer,
        [Ok(LeafAnswer::Exception(Term::atom("a")))]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn install_unit_fact_runs() {
    let mut machine = MachineBuilder::default().build();
    machine.install_unit_fact("f", 1);
    let answers: Vec<_> = machine.run_query("f(1).").collect();
    assert_eq!(answers, vec![Ok(LeafAnswer::True)]);
}

#[test]
fn add_clauses_runs() {
    use crate::machine::lib_machine::Term;
    let mut machine = MachineBuilder::default().build();
    let f = |n: i32| Term::compound("f", vec![Term::integer(n)]);
    let g = Term::compound("g", vec![Term::Var("X".into())]);
    let rule = Term::compound(
        ":-",
        vec![g, Term::compound("f", vec![Term::Var("X".into())])],
    );
    machine.add_clauses(vec![f(1), f(2), rule]).unwrap();
    let answers: Vec<_> = machine.run_query("g(X).").collect();
    assert_eq!(answers.len(), 2);
}

#[test]
fn add_clauses_rejects_float() {
    use crate::machine::lib_machine::Term;
    let mut machine = MachineBuilder::default().build();
    assert!(
        machine
            .add_clauses(vec![Term::Compound("f".into(), vec![Term::Float(1.5)])])
            .is_err()
    );
}

#[test]
fn add_clauses_two_predicates() {
    use crate::machine::lib_machine::Term;
    let mut machine = MachineBuilder::default().build();
    let f1 = Term::Compound("f".into(), vec![Term::integer(1)]);
    let g2 = Term::Compound("g".into(), vec![Term::integer(2)]);
    let f3 = Term::Compound("f".into(), vec![Term::integer(3)]);
    // Clauses of one predicate must be adjacent: a later non-adjacent
    // run would replace the earlier one (callers sort by predicate).
    machine.add_clauses(vec![f1, f3, g2]).unwrap();

    let f_answers: Vec<_> = machine.run_query("f(X).").collect();
    assert_eq!(f_answers.len(), 2);
    let g_answers: Vec<_> = machine.run_query("g(X).").collect();
    assert_eq!(g_answers.len(), 1);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn failed_add_clauses_preserves_existing_dynamic_clauses() {
    use crate::machine::lib_machine::Term;

    let mut machine = MachineBuilder::default().build();
    let dynamic_p = Term::compound(
        ":-",
        vec![Term::compound(
            "dynamic",
            vec![Term::compound(
                "/",
                vec![Term::atom("p"), Term::integer(1)],
            )],
        )],
    );
    let p = |n: i32| Term::compound("p", vec![Term::integer(n)]);

    machine.add_clauses(vec![dynamic_p, p(1), p(2)]).unwrap();

    let answers: Vec<_> = machine
        .run_predicate_for_var("p", &[Term::Var("X".into())], "X")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        answers,
        [
            LeafAnswer::from_bindings([("X", Term::integer(1))]),
            LeafAnswer::from_bindings([("X", Term::integer(2))]),
        ]
    );

    let err = machine
        .add_clauses(vec![
            p(3),
            Term::compound(
                ":-",
                vec![Term::compound("q", vec![Term::integer(3)]), Term::integer(42)],
            ),
        ])
        .unwrap_err();
    assert!(!err.is_empty());

    let answers: Vec<_> = machine
        .run_predicate_for_var("p", &[Term::Var("X".into())], "X")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        answers,
        [
            LeafAnswer::from_bindings([("X", Term::integer(1))]),
            LeafAnswer::from_bindings([("X", Term::integer(2))]),
        ],
        "failed add_clauses must preserve dynamic p/1 clauses"
    );

    machine.add_clauses(vec![p(3)]).unwrap();
    let answers: Vec<_> = machine
        .run_predicate_for_var("p", &[Term::Var("X".into())], "X")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        answers,
        [LeafAnswer::from_bindings([("X", Term::integer(3))])],
        "p/1 must remain callable through a fresh code index after rollback"
    );
}

#[test]
fn add_clauses_list_term() {
    use crate::machine::lib_machine::Term;
    let mut machine = MachineBuilder::default().build();
    let fact = Term::Compound(
        "l".into(),
        vec![Term::List(vec![Term::integer(1), Term::integer(2)])],
    );
    machine.add_clauses(vec![fact]).unwrap();

    let answers: Vec<_> = machine.run_query("l([1,2]).").collect();
    assert_eq!(answers, vec![Ok(LeafAnswer::True)]);
}

#[test]
fn add_clauses_cons_cell_term() {
    use crate::machine::lib_machine::Term;
    let mut machine = MachineBuilder::default().build();
    // len_of([_|T]) :- T = [2,3].
    let head = Term::Compound(
        "h".into(),
        vec![Term::Compound(
            "[|]".into(),
            vec![Term::Var("H".into()), Term::Var("T".into())],
        )],
    );
    machine.add_clauses(vec![head]).unwrap();

    let answers: Vec<_> = machine.run_query("h([1,2,3]).").collect();
    assert_eq!(answers, vec![Ok(LeafAnswer::True)]);
    let none: Vec<_> = machine.run_query("h([]).").collect();
    assert_eq!(none, vec![Ok(LeafAnswer::False)]);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn run_predicate_direct_early_exit_and_exception_cleanup() {
    let mut machine = MachineBuilder::default().build();
    machine
        .add_clauses(vec![
            Term::Compound("pick".into(), vec![Term::atom("a")]),
            Term::Compound("pick".into(), vec![Term::atom("b")]),
            Term::Compound("pick".into(), vec![Term::atom("c")]),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(
                        "id".into(),
                        vec![Term::Var("X".into()), Term::Var("Out".into())],
                    ),
                    Term::Compound(
                        "=".into(),
                        vec![Term::Var("Out".into()), Term::Var("X".into())],
                    ),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(
                        "same".into(),
                        vec![Term::Var("X".into()), Term::Var("Y".into())],
                    ),
                    Term::Compound(
                        "==".into(),
                        vec![Term::Var("X".into()), Term::Var("Y".into())],
                    ),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("boom".into(), vec![Term::Var("_".into())]),
                    Term::Compound("throw".into(), vec![Term::atom("kaboom")]),
                ],
            ),
        ])
        .unwrap();

    // Early exit after 1 of 3 answers must unwind remaining choice points.
    let heap_before = machine.machine_st.heap.cell_len();
    let stack_before = machine.machine_st.stack.top();
    {
        let mut iter = machine
            .run_predicate_for_var("pick", &[Term::Var("Res".into())], "Res")
            .unwrap();
        let first = iter.next().unwrap().unwrap();
        assert_eq!(first, LeafAnswer::from_bindings([("Res", Term::atom("a"))]));
    }
    assert_eq!(machine.machine_st.heap.cell_len(), heap_before);
    assert_eq!(machine.machine_st.stack.top(), stack_before);

    // Repeated variable aliasing and output variable preservation.
    let same_ok: Vec<_> = machine
        .run_predicate("same", &[Term::Var("V_x".into()), Term::Var("V_x".into())])
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(same_ok.len(), 1);
    assert!(matches!(same_ok[0], LeafAnswer::LeafAnswer { .. }));

    let same_diff: Vec<_> = machine
        .run_predicate("same", &[Term::Var("V_x".into()), Term::Var("V_y".into())])
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(same_diff, vec![LeafAnswer::False]);

    let id_ans: Vec<_> = machine
        .run_predicate_for_var(
            "id",
            &[Term::Var("V_x".into()), Term::Var("Res".into())],
            "Res",
        )
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        id_ans,
        vec![LeafAnswer::from_bindings([(
            "Res",
            Term::Var("V_x".into())
        )])]
    );

    // Thrown exception followed by another query must clear ball and stack cleanly.
    let exc: Vec<_> = machine
        .run_predicate_for_var("boom", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect();
    assert_eq!(exc, vec![Ok(LeafAnswer::Exception(Term::atom("kaboom")))]);
    assert!(machine.machine_st.ball.stub.is_empty());
    assert_eq!(machine.machine_st.heap.cell_len(), heap_before);
    assert_eq!(machine.machine_st.stack.top(), stack_before);

    let after: Vec<_> = machine
        .run_predicate_for_var("pick", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        after,
        vec![
            LeafAnswer::from_bindings([("Res", Term::atom("a"))]),
            LeafAnswer::from_bindings([("Res", Term::atom("b"))]),
            LeafAnswer::from_bindings([("Res", Term::atom("c"))]),
        ]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn compile_and_reclaim_query_region_shrinks_code_and_keeps_survivors() {
    let mut machine = MachineBuilder::default().build();
    let base = machine.code_len();

    let make_const = |name: &str, val: i64| {
        Term::Compound(
            ":-".into(),
            vec![
                Term::Compound(name.into(), vec![Term::Var("Res".into())]),
                Term::Compound(
                    "=".into(),
                    vec![Term::Var("Res".into()), Term::integer(val)],
                ),
            ],
        )
    };

    let r0 = machine
        .compile_query_region(vec![make_const("$qr0", 10)])
        .unwrap();
    let r1 = machine
        .compile_query_region(vec![make_const("$qr1", 20)])
        .unwrap();
    let r2 = machine
        .compile_query_region(vec![make_const("$qr2", 30)])
        .unwrap();
    let len_all = machine.code_len();
    assert!(len_all > base);

    // Evict middle region r1 and shift r2 down.
    let mut survivors = vec![r0.clone(), r2.clone()];
    assert!(machine.reclaim_query_region(&r1, &mut survivors, base));
    assert_eq!(machine.code_len(), len_all - (r1.end - r1.start));

    // Evicted predicate is now undefined.
    assert!(
        machine
            .run_predicate_for_var("$qr1", &[Term::Var("Res".into())], "Res")
            .is_err()
    );

    // Remaining survivors still execute and return exact answers.
    let a0: Vec<_> = machine
        .run_predicate_for_var("$qr0", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let a2: Vec<_> = machine
        .run_predicate_for_var("$qr2", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        a0,
        vec![LeafAnswer::from_bindings([("Res", Term::integer(10))])]
    );
    assert_eq!(
        a2,
        vec![LeafAnswer::from_bindings([("Res", Term::integer(30))])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn compact_query_regions_preserves_indexed_branching_and_aux_calls() {
    let mut machine = MachineBuilder::default().build();
    let base = machine.code_len();

    let r_dead = machine
        .compile_query_region(vec![Term::Compound(
            ":-".into(),
            vec![
                Term::Compound("$qr_dead".into(), vec![Term::Var("Res".into())]),
                Term::Compound("=".into(), vec![Term::Var("Res".into()), Term::integer(0)]),
            ],
        )])
        .unwrap();

    // Survivor region with multi-clause indexed aux predicate (`IndexingCode` / `TryMeElse` /
    // `TrustMe`), disjunction (`;` -> `JmpByCall`), and `CallNamed` from main to aux.
    let r_surv = machine
        .compile_query_region(vec![
            Term::Compound("$qr_aux".into(), vec![Term::integer(1), Term::integer(10)]),
            Term::Compound("$qr_aux".into(), vec![Term::integer(1), Term::integer(11)]),
            Term::Compound("$qr_aux".into(), vec![Term::integer(2), Term::integer(20)]),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(
                        "$qr_main".into(),
                        vec![Term::atom("a"), Term::Var("Out".into())],
                    ),
                    Term::Compound(
                        ";".into(),
                        vec![
                            Term::Compound(
                                "$qr_aux".into(),
                                vec![Term::integer(1), Term::Var("Out".into())],
                            ),
                            Term::Compound(
                                "$qr_aux".into(),
                                vec![Term::integer(2), Term::Var("Out".into())],
                            ),
                        ],
                    ),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(
                        "$qr_main".into(),
                        vec![Term::atom("b"), Term::Var("Out".into())],
                    ),
                    Term::Compound("=".into(), vec![Term::Var("Out".into()), Term::integer(99)]),
                ],
            ),
        ])
        .unwrap();

    assert_eq!(r_surv.preds.len(), 2);
    let len_before = machine.code_len();
    let mut survivors = vec![r_surv.clone()];
    assert!(machine.reclaim_query_region(&r_dead, &mut survivors, base));
    assert_eq!(machine.code_len(), len_before - (r_dead.end - r_dead.start));
    assert!(survivors[0].start < r_surv.start);

    // Non-disjoint / overlapping survivor check must fail cleanly without mutating code.
    let overlap = survivors[0].clone();
    assert!(!machine.compact_query_regions(
        &[(survivors[0].start, survivors[0].end)],
        &mut [overlap],
        base,
    ));

    let a: Vec<_> = machine
        .run_predicate_for_var(
            "$qr_main",
            &[Term::atom("a"), Term::Var("Out".into())],
            "Out",
        )
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        a,
        vec![
            LeafAnswer::from_bindings([("Out", Term::integer(10))]),
            LeafAnswer::from_bindings([("Out", Term::integer(11))]),
            LeafAnswer::from_bindings([("Out", Term::integer(20))]),
        ]
    );

    let b: Vec<_> = machine
        .run_predicate_for_var(
            "$qr_main",
            &[Term::atom("b"), Term::Var("Out".into())],
            "Out",
        )
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        b,
        vec![LeafAnswer::from_bindings([("Out", Term::integer(99))])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn compile_query_region_rolls_back_partial_predicates_and_code_on_error() {
    let mut machine = MachineBuilder::default().build();

    let existing = machine
        .compile_query_region(vec![Term::Compound(
            ":-".into(),
            vec![
                Term::Compound("$qr_existing".into(), vec![Term::Var("Res".into())]),
                Term::Compound("=".into(), vec![Term::Var("Res".into()), Term::integer(7)]),
            ],
        )])
        .unwrap();
    let base = machine.code_len();
    assert_eq!(existing.end, base);

    // 1. Predicate 1 succeeds (`$qr_aux_ok/1`), predicate 2 overwrites `$qr_existing/1`, and
    // predicate 3 fails in `add_clauses` (`InadmissibleQueryTerm`) while referencing an undefined
    // callee `$qr_missing_callee/1`. All mutations must be rolled back atomically.
    let err = machine
        .compile_query_region(vec![
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("$qr_aux_ok".into(), vec![Term::Var("Res".into())]),
                    Term::Compound("=".into(), vec![Term::Var("Res".into()), Term::integer(11)]),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("$qr_existing".into(), vec![Term::Var("Res".into())]),
                    Term::Compound("=".into(), vec![Term::Var("Res".into()), Term::integer(99)]),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("$qr_bad".into(), vec![Term::Var("Res".into())]),
                    Term::Compound(
                        ",".into(),
                        vec![
                            Term::Compound(
                                "$qr_missing_callee".into(),
                                vec![Term::Var("Res".into())],
                            ),
                            Term::integer(42),
                        ],
                    ),
                ],
            ),
        ])
        .unwrap_err();
    assert!(!err.is_empty());
    assert_eq!(machine.code_len(), base);

    for (name, arity) in [("$qr_aux_ok", 1), ("$qr_bad", 1), ("$qr_missing_callee", 1)] {
        let atom = AtomTable::build_with(&machine.machine_st.atom_tbl, name);
        assert!(
            !machine.indices.code_dir.contains_key(&(atom, arity)),
            "{name}/{arity} should not remain in code_dir after failed compile_query_region"
        );
        assert!(
            machine
                .run_predicate_for_var(name, &[Term::Var("Res".into())], "Res")
                .is_err(),
            "{name}/{arity} should not be callable after failed compile_query_region"
        );
    }

    let existing_res: Vec<_> = machine
        .run_predicate_for_var("$qr_existing", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        existing_res,
        vec![LeafAnswer::from_bindings([("Res", Term::integer(7))])]
    );

    // 2. Directives (`:-/1`) must also be rejected without installing prior predicates or ops.
    let dir_err = machine
        .compile_query_region(vec![
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("$qr_before_dir".into(), vec![Term::Var("Res".into())]),
                    Term::Compound("=".into(), vec![Term::Var("Res".into()), Term::integer(1)]),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![Term::Compound(
                    "op".into(),
                    vec![
                        Term::integer(500),
                        Term::atom("xfx"),
                        Term::atom("$qr_leaked_op"),
                    ],
                )],
            ),
        ])
        .unwrap_err();
    assert!(!dir_err.is_empty());
    assert_eq!(machine.code_len(), base);
    let aux_atom = AtomTable::build_with(&machine.machine_st.atom_tbl, "$qr_before_dir");
    assert!(!machine.indices.code_dir.contains_key(&(aux_atom, 1)));
    let op_atom = AtomTable::build_with(&machine.machine_st.atom_tbl, "$qr_leaked_op");
    assert!(
        !machine
            .indices
            .op_dir
            .contains_key(&(op_atom, crate::machine::Fixity::In))
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn failed_load_preserves_existing_undefined_user_code_index() {
    let mut machine = MachineBuilder::default().build();

    // 1. Prior load defines `caller/1` making a forward call to undefined `callee/1`.
    machine
        .add_clauses(vec![Term::Compound(
            ":-".into(),
            vec![
                Term::Compound("$qr_fwd_caller".into(), vec![Term::Var("Res".into())]),
                Term::Compound("$qr_fwd_callee".into(), vec![Term::Var("Res".into())]),
            ],
        )])
        .unwrap();

    let callee_atom = AtomTable::build_with(&machine.machine_st.atom_tbl, "$qr_fwd_callee");
    let prior_idx = machine
        .indices
        .code_dir
        .get(&(callee_atom, 1))
        .map(|idx| CodeIndexOffset::from(idx).to_u64())
        .expect("forward call should register undefined CodeIndex in user code_dir");

    // 2. Later load temporarily defines `$qr_fwd_callee/1` and then fails on a later clause.
    let err = machine
        .add_clauses(vec![
            Term::Compound("$qr_fwd_callee".into(), vec![Term::integer(10)]),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("$qr_fwd_bad".into(), vec![Term::Var("Res".into())]),
                    Term::integer(42),
                ],
            ),
        ])
        .unwrap_err();
    assert!(!err.is_empty());

    assert_eq!(
        machine
            .indices
            .code_dir
            .get(&(callee_atom, 1))
            .map(|idx| CodeIndexOffset::from(idx).to_u64()),
        Some(prior_idx),
        "failed load must preserve prior undefined CodeIndex in user code_dir"
    );

    // 3. Subsequent definition must reuse the existing CodeIndex so `$qr_fwd_caller/1` sees it.
    machine
        .add_clauses(vec![Term::Compound(
            "$qr_fwd_callee".into(),
            vec![Term::integer(42)],
        )])
        .unwrap();

    assert_eq!(
        machine
            .indices
            .code_dir
            .get(&(callee_atom, 1))
            .map(|idx| CodeIndexOffset::from(idx).to_u64()),
        Some(prior_idx),
    );

    let res: Vec<_> = machine
        .run_predicate_for_var("$qr_fwd_caller", &[Term::Var("Res".into())], "Res")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        res,
        vec![LeafAnswer::from_bindings([("Res", Term::integer(42))])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn run_predicate_handles_cut_exhaustion_callback_error_and_preserves_host_effects() {
    use crate::{SpaceHookError, SpaceHooks};
    use std::sync::{Arc, Mutex};

    struct RecordingHooks {
        log: Arc<Mutex<Vec<Term>>>,
        fail_on_match: bool,
    }

    impl SpaceHooks for RecordingHooks {
        fn add(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
            self.log.lock().unwrap().push(term.clone());
            Ok(())
        }

        fn remove(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
            Ok(())
        }

        fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
            if self.fail_on_match {
                Err(SpaceHookError::new("hook failed"))
            } else {
                Ok(self.log.lock().unwrap().clone())
            }
        }
    }

    let mut machine = MachineBuilder::default().build();
    let log = Arc::new(Mutex::new(Vec::new()));
    machine.set_space_hooks(RecordingHooks {
        log: Arc::clone(&log),
        fail_on_match: true,
    });

    machine
        .add_clauses(vec![
            Term::Compound("cut_pick".into(), vec![Term::integer(1)]),
            Term::Compound("cut_pick".into(), vec![Term::integer(2)]),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("first_cut".into(), vec![Term::Var("Out".into())]),
                    Term::Compound(
                        ",".into(),
                        vec![
                            Term::Compound("cut_pick".into(), vec![Term::Var("Out".into())]),
                            Term::atom("!"),
                        ],
                    ),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("commit_then_fail".into(), vec![Term::Var("Out".into())]),
                    Term::Compound(
                        ",".into(),
                        vec![
                            Term::Compound(
                                "$sp_hadd".into(),
                                vec![Term::atom("s"), Term::atom("committed")],
                            ),
                            Term::Compound(
                                "$sp_hmatch".into(),
                                vec![Term::atom("s"), Term::atom("any"), Term::Var("Out".into())],
                            ),
                        ],
                    ),
                ],
            ),
            Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound("nested_catch".into(), vec![Term::Var("Out".into())]),
                    Term::Compound(
                        "catch".into(),
                        vec![
                            Term::Compound("throw".into(), vec![Term::atom("inner")]),
                            Term::Var("E".into()),
                            Term::Compound(
                                "=".into(),
                                vec![Term::Var("Out".into()), Term::Var("E".into())],
                            ),
                        ],
                    ),
                ],
            ),
        ])
        .unwrap();

    let heap_before = machine.machine_st.heap.cell_len();
    let stack_before = machine.machine_st.stack.top();

    // Cut + exhaustion.
    let cut_res: Vec<_> = machine
        .run_predicate_for_var("first_cut", &[Term::Var("Out".into())], "Out")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        cut_res,
        vec![LeafAnswer::from_bindings([("Out", Term::integer(1))])]
    );
    assert_eq!(machine.machine_st.heap.cell_len(), heap_before);
    assert_eq!(machine.machine_st.stack.top(), stack_before);

    // Host callback error after committed host mutation preserves committed effect and cleans WAM state.
    let cb_res: Vec<_> = machine
        .run_predicate_for_var("commit_then_fail", &[Term::Var("Out".into())], "Out")
        .unwrap()
        .collect();
    assert_eq!(
        cb_res,
        vec![Ok(LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("hook failed")]
        )))]
    );
    assert_eq!(*log.lock().unwrap(), vec![Term::atom("committed")]);
    assert_eq!(machine.machine_st.heap.cell_len(), heap_before);
    assert_eq!(machine.machine_st.stack.top(), stack_before);

    // Nested exception caught in Prolog.
    let caught: Vec<_> = machine
        .run_predicate_for_var("nested_catch", &[Term::Var("Out".into())], "Out")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        caught,
        vec![LeafAnswer::from_bindings([("Out", Term::atom("inner"))])]
    );
    assert_eq!(machine.machine_st.heap.cell_len(), heap_before);
    assert_eq!(machine.machine_st.stack.top(), stack_before);

    // Known-good call after all the above still succeeds.
    let ok: Vec<_> = machine
        .run_predicate_for_var("cut_pick", &[Term::Var("Out".into())], "Out")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        ok,
        vec![
            LeafAnswer::from_bindings([("Out", Term::integer(1))]),
            LeafAnswer::from_bindings([("Out", Term::integer(2))]),
        ]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn repeated_query_region_eviction_and_deep_terms_plateau_after_warmup() {
    let mut machine = MachineBuilder::default().build();
    let base = machine.code_len();

    machine
        .add_clauses(vec![Term::Compound(
            ":-".into(),
            vec![
                Term::Compound(
                    "echo".into(),
                    vec![Term::Var("In".into()), Term::Var("Out".into())],
                ),
                Term::Compound(
                    "=".into(),
                    vec![Term::Var("Out".into()), Term::Var("In".into())],
                ),
            ],
        )])
        .unwrap();

    let query_base = machine.code_len();
    let deep_list = Term::List((0..200).map(Term::integer).collect());

    let mut warmup_code = 0;
    let mut warmup_heap = 0;
    let mut warmup_stack = 0;

    for i in 0..10 {
        let pred = format!("$qr_iter_{i}");
        let region = machine
            .compile_query_region(vec![Term::Compound(
                ":-".into(),
                vec![
                    Term::Compound(
                        pred.clone(),
                        vec![Term::Var("In".into()), Term::Var("Out".into())],
                    ),
                    Term::Compound(
                        "echo".into(),
                        vec![Term::Var("In".into()), Term::Var("Out".into())],
                    ),
                ],
            )])
            .unwrap();

        let ans: Vec<_> = machine
            .run_predicate_for_var(&pred, &[deep_list.clone(), Term::Var("Out".into())], "Out")
            .unwrap()
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(
            ans,
            vec![LeafAnswer::from_bindings([("Out", deep_list.clone())])]
        );

        assert!(machine.reclaim_query_region(&region, &mut [], query_base));

        if i == 0 {
            warmup_code = machine.code_len();
            warmup_heap = machine.machine_st.heap.cell_len();
            warmup_stack = machine.machine_st.stack.top();
        } else {
            assert_eq!(machine.code_len(), warmup_code);
            assert_eq!(machine.machine_st.heap.cell_len(), warmup_heap);
            assert_eq!(machine.machine_st.stack.top(), warmup_stack);
        }
    }
    assert_eq!(machine.code_len(), query_base);
    assert!(query_base > base);
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn failed_load_preserves_existing_undefined_module_code_index() {
    let mut machine = MachineBuilder::default().build();

    // 1. Load module `fwd_target` with a forward call to undefined `m_callee/1`.
    machine.load_module_string(
        "fwd_target",
        r#"
        :- module(fwd_target, [m_caller/1, m_existing/1]).
        m_existing(1).
        m_caller(Res) :- m_callee(Res).
        "#,
    );

    let target_mod = AtomTable::build_with(&machine.machine_st.atom_tbl, "fwd_target");
    let callee_atom = AtomTable::build_with(&machine.machine_st.atom_tbl, "m_callee");
    let prior_idx = machine
        .indices
        .modules
        .get(&target_mod)
        .expect("fwd_target module should exist")
        .code_dir
        .get(&(callee_atom, 1))
        .map(|idx| CodeIndexOffset::from(idx).to_u64())
        .expect("forward call should register undefined CodeIndex in module code_dir");

    // 2. Later failed load of `fwd_target` temporarily defines `m_callee/1` before failing.
    machine.load_module_string(
        "fwd_target",
        r#"
        :- module(fwd_target, [m_caller/1, m_existing/1, m_callee/1]).
        m_existing(1).
        m_caller(Res) :- m_callee(Res).
        m_callee(10).
        m_bad(_) :- 42.
        "#,
    );

    assert_eq!(
        machine
            .indices
            .modules
            .get(&target_mod)
            .and_then(|m| m.code_dir.get(&(callee_atom, 1)))
            .map(|idx| CodeIndexOffset::from(idx).to_u64()),
        Some(prior_idx),
        "failed module load must preserve prior undefined CodeIndex in module code_dir"
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn module_reload_after_failed_load_preserves_forward_refs() {
    let mut machine = MachineBuilder::default().build();

    machine.load_module_string(
        "fwd_target",
        r#"
        :- module(fwd_target, [m_caller/1]).
        m_caller(X) :- m_callee(X).
        "#,
    );

    // Fails during load (type_error(callable, 42) in m_bad/1 body); loader
    // reports the error but must leave machine state reusable.
    machine.load_module_string(
        "fwd_target",
        r#"
        :- module(fwd_target, [m_caller/1, m_callee/1]).
        m_caller(X) :- m_callee(X).
        m_callee(10).
        m_bad(_) :- 42.
        "#,
    );

    machine.load_module_string(
        "fwd_target",
        r#"
        :- module(fwd_target, [m_caller/1, m_callee/1]).
        m_caller(X) :- m_callee(X).
        m_callee(42).
        "#,
    );

    let answers = machine
        .run_query("fwd_target:m_caller(X).")
        .collect::<Result<Vec<_>, _>>()
        .expect("query should execute after reload");
    assert_eq!(
        answers,
        [LeafAnswer::from_bindings([("X", Term::integer(42))])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn run_predicate_term_write_failure_matches_query_state_drop_cleanup() {
    let mut machine = MachineBuilder::default().build();
    machine
        .add_clauses(vec![Term::Compound(
            ":-".into(),
            vec![
                Term::Compound(
                    "echo".into(),
                    vec![Term::Var("In".into()), Term::Var("Out".into())],
                ),
                Term::Compound(
                    "=".into(),
                    vec![Term::Var("Out".into()), Term::Var("In".into())],
                ),
            ],
        )])
        .unwrap();

    // Dirty transient execution fields before the failing term-write call to ensure
    // `run_predicate_with_out` error rollback shares `QueryState::drop` cleanup parity.
    machine
        .machine_st
        .pdl
        .push((heap_loc_as_cell!(0), heap_loc_as_cell!(0)));
    machine.machine_st.fail = true;
    machine
        .machine_st
        .ball
        .stub
        .push_cell(heap_loc_as_cell!(0))
        .unwrap();

    let prev_b = machine.machine_st.b;
    let prev_b0 = machine.machine_st.b0;
    let prev_e = machine.machine_st.e;
    let prev_cp = machine.machine_st.cp;
    let prev_tr = machine.machine_st.tr;
    let prev_h = machine.machine_st.heap.cell_len();
    let prev_hb = machine.machine_st.hb;
    let prev_block = machine.machine_st.block;
    let prev_stack = machine.machine_st.stack.top();
    let prev_trail_len = machine.machine_st.trail.len();
    let prev_attr_q = machine.machine_st.attr_var_init.attr_var_queue.len();

    let too_many_args = Term::Compound("over".into(), vec![Term::atom("a"); MAX_ARITY + 1]);
    let partial_then_err = Term::List(vec![Term::integer(1), too_many_args]);
    let err = machine
        .run_predicate_for_var("echo", &[partial_then_err, Term::Var("Out".into())], "Out")
        .err()
        .expect("compound exceeding MAX_ARITY should fail during term write");
    assert!(err.contains("exceeded max arity"));

    assert_eq!(machine.machine_st.b, prev_b);
    assert_eq!(machine.machine_st.b0, prev_b0);
    assert_eq!(machine.machine_st.e, prev_e);
    assert_eq!(machine.machine_st.cp, prev_cp);
    assert_eq!(machine.machine_st.tr, prev_tr);
    assert_eq!(machine.machine_st.hb, prev_hb);
    assert_eq!(machine.machine_st.block, prev_block);
    assert_eq!(machine.machine_st.heap.cell_len(), prev_h);
    assert_eq!(machine.machine_st.stack.top(), prev_stack);
    assert_eq!(machine.machine_st.trail.len(), prev_trail_len);
    assert_eq!(
        machine.machine_st.attr_var_init.attr_var_queue.len(),
        prev_attr_q
    );
    assert!(machine.machine_st.attr_var_init.bindings.is_empty());
    assert!(machine.machine_st.pdl.is_empty());
    assert!(!machine.machine_st.fail);
    assert!(machine.machine_st.ball.stub.is_empty());

    let ok: Vec<_> = machine
        .run_predicate_for_var("echo", &[Term::integer(42), Term::Var("Out".into())], "Out")
        .unwrap()
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        ok,
        vec![LeafAnswer::from_bindings([("Out", Term::integer(42))])]
    );
}

#[test]
#[cfg_attr(miri, ignore = "it takes too long to run")]
fn query_state_drop_unwinds_attr_var_state_and_bounds_hb_to_prev_h() {
    let mut machine = MachineBuilder::default().build();
    machine.load_module_string(
        "attr_drop_test",
        r#"
        :- module(attr_drop_test, [pick_dif/1]).
        :- use_module(library(dif)).
        pick_dif(X) :- dif(X, 1), (X = 2 ; X = 3).
        "#,
    );

    let prev_b = machine.machine_st.b;
    let prev_tr = machine.machine_st.tr;
    let prev_h = machine.machine_st.heap.cell_len();
    let prev_hb = machine.machine_st.hb;
    let prev_stack = machine.machine_st.stack.top();
    let prev_attr_q = machine.machine_st.attr_var_init.attr_var_queue.len();

    {
        let mut iter = machine.run_query("attr_drop_test:pick_dif(X).");
        let first = iter.next().unwrap().unwrap();
        assert_eq!(first, LeafAnswer::from_bindings([("X", Term::integer(2))]));
        // Drop `QueryState` early before consuming the second branch.
    }

    assert_eq!(machine.machine_st.b, prev_b);
    assert_eq!(machine.machine_st.tr, prev_tr);
    assert_eq!(machine.machine_st.trail.len(), prev_tr);
    assert_eq!(machine.machine_st.heap.cell_len(), prev_h);
    assert_eq!(machine.machine_st.hb, prev_hb);
    assert_eq!(machine.machine_st.stack.top(), prev_stack);
    assert_eq!(
        machine.machine_st.attr_var_init.attr_var_queue.len(),
        prev_attr_q
    );
    assert!(machine.machine_st.attr_var_init.bindings.is_empty());

    // Subsequent `dif` query must not observe stale constraints or attr-var queue entries.
    let fail_ans: Vec<_> = machine
        .run_query("dif:dif(Y, 2), Y = 2.")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(fail_ans, vec![LeafAnswer::False]);

    let ok_ans: Vec<_> = machine
        .run_query("dif:dif(Y, 2), Y = 3.")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        ok_ans,
        vec![LeafAnswer::from_bindings([("Y", Term::integer(3))])]
    );

    // Verify `QueryCleanup::restore` bounds `hb` to `prev_h` during `unwind_trail` so
    // `TrailedAttrVarListLink` cannot point a pre-existing cell at a truncated heap slot
    // when an inner choice point raised `hb` above `prev_h`.
    machine
        .machine_st
        .heap
        .push_cell(heap_loc_as_cell!(0))
        .unwrap();
    machine
        .machine_st
        .heap
        .push_cell(heap_loc_as_cell!(1))
        .unwrap();
    let link_site = machine.machine_st.heap.cell_len() - 1;
    let cleanup = QueryCleanup::capture(&machine.machine_st);
    machine.allocate_stub_choice_point().unwrap();
    let stub_b = machine.machine_st.b;

    let truncated_target = machine.machine_st.heap.cell_len();
    machine
        .machine_st
        .heap
        .push_cell(list_loc_as_cell!(truncated_target + 1))
        .unwrap();
    machine
        .machine_st
        .heap
        .push_cell(heap_loc_as_cell!(truncated_target + 1))
        .unwrap();

    // Simulate an inner choice point raising `hb` past `truncated_target`.
    machine.machine_st.hb = machine.machine_st.heap.cell_len();
    machine.machine_st.heap[link_site] = list_loc_as_cell!(truncated_target);
    machine
        .machine_st
        .trail(crate::types::TrailRef::AttrVarListLink(
            link_site,
            truncated_target,
        ));

    cleanup.restore(&mut machine, stub_b);
    assert_eq!(
        machine.machine_st.heap[link_site],
        heap_loc_as_cell!(link_site)
    );
    assert_eq!(machine.machine_st.heap.cell_len(), cleanup.prev_h);
    assert_eq!(machine.machine_st.hb, cleanup.prev_hb);
}

#[test]
fn extension_call_identity_and_errors() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_foreign_call("identity", 1, |args| Ok(args[0].clone()));
    let result = machine.run_query("'$extension_call'(identity, [hello], X).").collect::<Result<Vec<_>, _>>();
    assert_eq!(result.unwrap(), vec![LeafAnswer::from_bindings([("X", Term::atom("hello"))])]);
    let missing = machine.run_query("'$extension_call'(missing, [], X).").collect::<Result<Vec<_>, _>>();
    assert!(missing.is_err());
    machine.register_foreign_call("bad", 0, |_| Err("boom".into()));
    assert!(machine.run_query("'$extension_call'(bad, [], X).").collect::<Result<Vec<_>, _>>().is_err());
    let recovered = machine.run_query("'$extension_call'(identity, [again], X).").collect::<Result<Vec<_>, _>>();
    assert_eq!(recovered.unwrap(), vec![LeafAnswer::from_bindings([("X", Term::atom("again"))])]);
    let mut other = crate::MachineBuilder::default().build();
    assert!(other.run_query("'$extension_call'(identity, [hello], X).").collect::<Result<Vec<_>, _>>().is_err());
}

#[test]
fn typed_extension_callback_throws_supplied_exception_term() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_foreign_call_typed("bad_space", 0, |_| {
        Err(crate::ExtensionError::Exception(Term::compound("$space_error", vec![Term::atom("custom")])) )
    });
    let result = machine.run_query("catch('$extension_call'(bad_space, [], X), E, true), E = '$space_error'(custom).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("E", Term::compound("$space_error", vec![Term::atom("custom")]))])]);
}

#[test]
fn typed_extension_callback_preserves_nested_list_exception() {
    let expected = Term::compound("problem", vec![Term::List(vec![Term::atom("a"), Term::compound("b", vec![Term::integer(7)])])]);
    let mut machine = crate::MachineBuilder::default().build();
    let callback_term = expected.clone();
    machine.register_foreign_call_typed("nested_error", 0, move |_| {
        Err(crate::ExtensionError::Exception(callback_term.clone()))
    });
    let result = machine.run_query("catch('$extension_call'(nested_error, [], X), E, true), E = problem([a, b(7)]).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("E", expected)])]);
}

#[test]
fn extension_callback_registration_replaces_all_callback_kinds() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_foreign_call("replace", 0, |_| Ok(Term::atom("old")));
    machine.register_foreign_call_typed("replace", 0, |_| Ok(Term::atom("typed")));
    let result = machine.run_query("'$extension_call'(replace, [], X).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("X", Term::atom("typed"))])]);

    machine.register_foreign_call_typed("replace", 0, |_| Ok(Term::atom("typed_old")));
    machine.register_foreign_call("replace", 0, |_| Ok(Term::atom("untyped")));
    let result = machine.run_query("'$extension_call'(replace, [], X).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("X", Term::atom("untyped"))])]);

    machine.register_foreign_call_with_bindings("replace", 0, |_| Ok((Term::atom("binding_old"), vec![])));
    machine.register_foreign_call_with_bindings_typed("replace", 0, |_| Ok((Term::atom("binding_typed"), vec![])));
    let result = machine.run_query("'$extension_call'(replace, [], X).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("X", Term::atom("binding_typed"))])]);

    machine.register_foreign_call_with_bindings_typed("replace", 0, |_| Ok((Term::atom("binding_typed_old"), vec![])));
    machine.register_foreign_call_with_bindings("replace", 0, |_| Ok((Term::atom("binding_untyped"), vec![])));
    let result = machine.run_query("'$extension_call'(replace, [], X).")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(result, vec![LeafAnswer::from_bindings([("X", Term::atom("binding_untyped"))])]);
}

#[test]
fn extension_call_rejects_variables_and_preserves_term_values() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_foreign_call("identity", 1, |args| Ok(args[0].clone()));
    let err = machine.run_query("'$extension_call'(identity, [X], Y), X=a, Y=b.").collect::<Result<Vec<_>, _>>().unwrap_err();
    assert_eq!(err, Term::compound("error", vec![Term::compound("foreign_error", vec![Term::atom("extension arguments must be ground")]), Term::atom("context")]));
    machine.register_foreign_call("variable", 0, |_| Ok(crate::Term::Var("X".into())));
    assert!(machine.run_query("'$extension_call'(variable, [], X).").collect::<Result<Vec<_>, _>>().is_err());
    machine.register_foreign_call("string", 0, |_| Ok(crate::Term::String("hello".into())));
    assert_eq!(machine.run_query("'$extension_call'(string, [], X), X = [h,e,l,l,o].").collect::<Result<Vec<_>, _>>().unwrap(), vec![LeafAnswer::from_bindings([("X", Term::string("hello"))])]);
    assert_eq!(machine.run_query("'$extension_call'(string, [], X), X = [n,o].").collect::<Result<Vec<_>, _>>().unwrap(), vec![LeafAnswer::False]);
    machine.register_foreign_call("rational", 0, |_| Ok(crate::Term::Rational(dashu::Rational::from(3))));
    assert_eq!(machine.run_query("'$extension_call'(rational, [], X).").collect::<Result<Vec<_>, _>>().unwrap(), vec![LeafAnswer::from_bindings([("X", Term::rational(dashu::Rational::from(3)) )])]);
}

#[test]
fn extension_call_rejects_cyclic_arguments() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_foreign_call("identity", 1, |args| Ok(args[0].clone()));
    let error = machine.run_query("X = f(X), '$extension_call'(identity, [X], Y).")
        .collect::<Result<Vec<_>, _>>().unwrap_err();
    assert_eq!(error, Term::compound("error", vec![Term::compound("foreign_error", vec![Term::atom("cyclic extension arguments are unsupported")]), Term::atom("context")]));
    assert!(machine.run_query("'$extension_call'(identity, [ok], X).")
        .collect::<Result<Vec<_>, _>>().is_ok());
}

#[test]
fn extension_cursor_releases_on_exhaustion_cut_exception_and_query_drop() {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    struct Answers {
        next: i32,
        visited: Arc<AtomicUsize>,
        dropped: Arc<AtomicUsize>,
    }

    impl Iterator for Answers {
        type Item = Result<crate::ExtensionAnswer, String>;

        fn next(&mut self) -> Option<Self::Item> {
            self.visited.fetch_add(1, Ordering::Relaxed);
            if self.next == 3 {
                return None;
            }
            self.next += 1;
            Some(Ok((Term::integer(self.next), vec![])))
        }
    }

    impl Drop for Answers {
        fn drop(&mut self) {
            self.dropped.fetch_add(1, Ordering::Relaxed);
        }
    }

    let mut machine = crate::MachineBuilder::default().build();
    let visited = Arc::new(AtomicUsize::new(0));
    let dropped = Arc::new(AtomicUsize::new(0));
    machine.register_extension_cursor("numbers", 0, {
        let visited = visited.clone();
        let dropped = dropped.clone();
        move |_| Ok(Box::new(Answers { next: 0, visited: visited.clone(), dropped: dropped.clone() }))
    });
    let answers = machine.run_query("iso_ext:extension_answers(numbers, [], X), X > 1.")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(answers, vec![LeafAnswer::from_bindings([("X", Term::integer(2))]), LeafAnswer::from_bindings([("X", Term::integer(3))]), LeafAnswer::False]);
    assert_eq!(dropped.load(Ordering::Relaxed), 1);

    for goal in [
        "once(iso_ext:extension_answers(numbers, [], X)).",
        "catch((iso_ext:extension_answers(numbers, [], X), throw(stop)), stop, true).",
    ] {
        let before = dropped.load(Ordering::Relaxed);
        let mut query = machine.run_query(goal);
        assert!(query.next().unwrap().is_ok());
        assert_eq!(dropped.load(Ordering::Relaxed), before + 1);
    }

    let before = visited.load(Ordering::Relaxed);
    let mut query = machine.run_query("iso_ext:extension_answers(numbers, [], 2).");
    assert_eq!(query.next().unwrap().unwrap(), LeafAnswer::True);
    assert_eq!(visited.load(Ordering::Relaxed), before + 2);
    assert_eq!(dropped.load(Ordering::Relaxed), 3);
    drop(query);
    assert_eq!(dropped.load(Ordering::Relaxed), 4);
    assert_eq!(machine.run_query("true.").next().unwrap().unwrap(), LeafAnswer::True);
}

#[test]
fn extension_cursor_panic_restores_query_scope() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_extension_cursor("panic_cursor", 0, |_| panic!("factory panic"));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let mut query = machine.run_query("iso_ext:extension_answers(panic_cursor, [], X).");
        query.next();
    }));
    assert!(result.is_err());
    assert!(!machine.indices.extension_cursors.active);
    assert!(machine.indices.extension_cursors.open.is_empty());
    assert_eq!(machine.run_query("true.").next().unwrap().unwrap(), LeafAnswer::True);
}

#[test]
fn extension_cursor_preserves_input_variables_across_redo() {
    let mut machine = crate::MachineBuilder::default().build();
    machine.register_extension_cursor("bindings", 2, |args| {
        let Term::Compound(_, nested) = &args[0] else { return Err("expected compound".into()); };
        let Term::Var(x) = &nested[0] else { return Err("expected variable".into()); };
        let Term::Var(alias) = &nested[1] else { return Err("expected alias".into()); };
        let Term::Var(y) = &args[1] else { return Err("expected second variable".into()); };
        assert_eq!(x, alias);
        let (x, y) = (x.clone(), y.clone());
        let answers = [("bad", "first"), ("good", "second"), ("good", "third")]
            .into_iter().map(move |(a, b)| Ok((Term::atom(b), vec![(x.clone(), Term::atom(a)), (y.clone(), Term::atom(b))])));
        Ok(Box::new(answers))
    });
    let answers = machine.run_query("iso_ext:extension_answers(bindings, [pair(X,X),Y], Result), X=good.")
        .collect::<Result<Vec<_>, _>>().unwrap();
    assert_eq!(answers, vec![
        LeafAnswer::from_bindings([("X", Term::atom("good")), ("Y", Term::atom("second")), ("Result", Term::atom("second"))]),
        LeafAnswer::from_bindings([("X", Term::atom("good")), ("Y", Term::atom("third")), ("Result", Term::atom("third"))]),
        LeafAnswer::False,
    ]);
}
