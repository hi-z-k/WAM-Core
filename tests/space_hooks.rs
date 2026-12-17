use wam_core::{LeafAnswer, MachineBuilder, SpaceHookError, SpaceHooks, Term};

struct Mem(Vec<Term>);

impl SpaceHooks for Mem {
    fn add(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
        self.0.push(term.clone());
        Ok(())
    }

    fn remove(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
        self.0.retain(|stored| stored != term);
        Ok(())
    }

    fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
        Ok(self.0.clone())
    }
}

#[test]
fn space_hooks_add_and_match() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(Vec::new()));

    let add_ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, foo(1)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(add_ans, vec![LeafAnswer::True]);

    let match_ans: Vec<_> = m
        .run_query("'$sp_hmatch'(s, foo(X), T).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        match_ans,
        vec![LeafAnswer::from_bindings([(
            "T",
            Term::list([Term::compound("foo", [Term::integer(1)])])
        )])]
    );
}

#[test]
fn space_hook_snapshot_preserves_order_and_variable_identity() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(vec![
        Term::compound("row", [Term::variable("X"), Term::variable("Y")]),
        Term::compound("row", [Term::variable("X"), Term::variable("Z")]),
    ]));
    let answers = m
        .run_query("'$sp_hmatch'(s, any, [row(A,B),row(C,D)]), A = first, C = first, B = second, D = third.")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert!(!answers.is_empty());
    assert!(
        answers
            .iter()
            .all(|answer| !matches!(answer, LeafAnswer::False | LeafAnswer::Exception(_)))
    );
    let conflicting = m
        .run_query("'$sp_hmatch'(s, any, [row(A,_),row(C,_)]), A = first, C = other.")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(conflicting, vec![LeafAnswer::False]);

    m.set_space_hooks(Mem(vec![Term::atom("first"), Term::atom("second")]));
    let ordered = m
        .run_query("'$sp_hmatch'(s, any, [first,second]).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(ordered, vec![LeafAnswer::True]);
    let reversed = m
        .run_query("'$sp_hmatch'(s, any, [second,first]).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(reversed, vec![LeafAnswer::False]);
}

#[test]
fn space_hook_snapshot_handles_empty_and_large_flat_results() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(Vec::new()));
    let empty = m
        .run_query("'$sp_hmatch'(s, any, []).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(empty, vec![LeafAnswer::True]);

    let lists = m
        .run_query("use_module(library(lists)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(lists, vec![LeafAnswer::True]);
    m.set_space_hooks(Mem((0..10_000).map(Term::integer).collect()));
    let large = m
        .run_query("'$sp_hmatch'(s, any, Rows), length(Rows, 10000).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert!(!large.is_empty());
    assert!(
        large
            .iter()
            .all(|answer| !matches!(answer, LeafAnswer::False | LeafAnswer::Exception(_)))
    );
}

#[test]
fn space_hook_snapshot_preserves_improper_list_and_numeric_cells() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(vec![
        Term::compound("[|]", [Term::atom("head"), Term::atom("tail")]),
        Term::integer(u64::MAX),
        Term::float(1.25),
        Term::compound("unit", []),
    ]));
    let answer = m
        .run_query("'$sp_hmatch'(s, any, [[head|tail],18446744073709551615,1.25,unit]).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(answer, vec![LeafAnswer::True]);
}

#[test]
fn space_hook_snapshot_preserves_duplicates_and_isolation_across_mutations() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(vec![
        Term::compound("row", [Term::atom("first")]),
        Term::compound("row", [Term::atom("first")]),
        Term::compound("row", [Term::atom("second")]),
    ]));
    assert_eq!(
        m.run_query("use_module(library(lists)).")
            .collect::<Result<Vec<_>, _>>()
            .unwrap(),
        vec![LeafAnswer::True]
    );

    let enumerated: Vec<_> = m
        .run_query(
            "findall(X, ('$sp_hmatch'(s, any, Rows), member(row(X), Rows), '$sp_hadd'(s, row(third))), Xs).",
        )
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        enumerated,
        vec![LeafAnswer::from_bindings([(
            "Xs",
            Term::list([
                Term::atom("first"),
                Term::atom("first"),
                Term::atom("second"),
            ]),
        )])]
    );

    let after = m
        .run_query(
            "'$sp_hmatch'(s, any, [row(first),row(first),row(second),row(third),row(third),row(third)]).",
        )
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(after, vec![LeafAnswer::True]);
}

#[test]
fn space_hook_snapshot_handles_zero_arity_compound_and_nested_terms() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Mem(vec![
        Term::compound("unit", []),
        Term::atom("after"),
        Term::compound(
            "wrap",
            [
                Term::compound("inner", []),
                Term::list([Term::integer(-7), Term::float(-0.5)]),
                Term::compound("[|]", [Term::atom("solo")]),
            ],
        ),
        Term::integer(1u128 << 100),
        Term::integer(-(1i128 << 100)),
    ]));
    let answer = m
        .run_query(
            "'$sp_hmatch'(s, any, [unit, after, wrap(inner, [-7, -0.5], '[|]'(solo)), 1267650600228229401496703205376, -1267650600228229401496703205376]).",
        )
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(answer, vec![LeafAnswer::True]);
}

#[test]
fn space_hook_snapshot_handles_deep_nesting_without_stack_overflow() {
    struct DeepHook;
    impl SpaceHooks for DeepHook {
        fn add(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
            Ok(())
        }
        fn remove(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
            Ok(())
        }
        fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
            let mut deep = Term::atom("leaf");
            for _ in 0..50_000 {
                deep = Term::list([deep]);
            }
            Ok(vec![deep])
        }
    }
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(DeepHook);
    let answer = m
        .run_query("'$sp_hmatch'(s, any, [[_|_]|_]).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        answer,
        vec![LeafAnswer::from_bindings(std::iter::empty::<(&str, Term)>())]
    );
}

#[test]
fn space_hook_snapshot_unsupported_fallback_and_max_arity_error() {
    let mut m = MachineBuilder::default().build();

    let rational_ans = m
        .run_query("X is 1 rdiv 3.")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    let rational = match &rational_ans[0] {
        LeafAnswer::LeafAnswer { bindings, .. } => bindings["X"].clone(),
        other => panic!("expected rational binding, got {other:?}"),
    };

    struct DynamicHooks(Vec<Term>);
    impl SpaceHooks for DynamicHooks {
        fn add(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
            self.0.push(term.clone());
            Ok(())
        }
        fn remove(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
            self.0.retain(|stored| stored != term);
            Ok(())
        }
        fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
            Ok(self.0.clone())
        }
    }

    m.set_space_hooks(DynamicHooks(vec![Term::list([rational])]));
    let rational_err = m
        .run_query("catch('$sp_hmatch'(s, any, _), E, true).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        rational_err,
        vec![LeafAnswer::from_bindings([(
            "E",
            Term::compound("$space_error", [Term::atom("unsupported term kind")])
        )])]
    );

    m.set_space_hooks(DynamicHooks(vec![Term::compound(
        "too_wide",
        (0..256).map(Term::integer),
    )]));
    let arity_err = m
        .run_query("catch('$sp_hmatch'(s, any, _), E, true).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        arity_err,
        vec![LeafAnswer::from_bindings([(
            "E",
            Term::compound("$space_error", [Term::atom("ExceededMaxArity")])
        )])]
    );

    m.set_space_hooks(DynamicHooks(vec![Term::atom("ok")]));
    let recovered = m
        .run_query("'$sp_hmatch'(s, any, [ok]).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(recovered, vec![LeafAnswer::True]);
}

#[test]
fn space_hooks_unset_fails() {
    let mut m = MachineBuilder::default().build();
    let ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, foo(1)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(ans, vec![LeafAnswer::False]);
}

struct FailingHooks;

impl SpaceHooks for FailingHooks {
    fn add(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Err(SpaceHookError::new("add failed: unsupported atom"))
    }

    fn remove(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Err(SpaceHookError::new("remove failed: unknown atom"))
    }

    fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
        Err(SpaceHookError::new("match failed: invalid pattern"))
    }
}

struct UnsupportedSnapshotHooks;

#[test]
fn query_exception_preserves_nested_term_after_heap_allocation() {
    let mut machine = MachineBuilder::default().build();
    let answers: Vec<_> = machine
        .run_query("X = [a(b(c)), 1, 2, 3], throw(error(problem(foo(1)), context(bar))).")
        .collect();
    assert_eq!(
        answers,
        vec![Err(Term::compound(
            "error",
            [
                Term::compound("problem", [Term::compound("foo", [Term::integer(1)])]),
                Term::compound("context", [Term::atom("bar")]),
            ],
        ))]
    );
}

impl SpaceHooks for UnsupportedSnapshotHooks {
    fn add(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Ok(())
    }

    fn remove(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Ok(())
    }

    fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
        Ok(vec![Term::string("unsupported")])
    }
}

#[test]
fn space_hooks_errors_throw_space_error() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(FailingHooks);

    let add_ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, foo(1)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        add_ans,
        vec![LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("add failed: unsupported atom")],
        ))]
    );

    let remove_ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, '$host_remove'(foo(1))).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        remove_ans,
        vec![LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("remove failed: unknown atom")],
        ))]
    );

    let match_ans: Vec<_> = m
        .run_query("'$sp_hmatch'(s, foo(X), T).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        match_ans,
        vec![LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("match failed: invalid pattern")],
        ))]
    );
}

#[test]
fn space_hooks_invalid_input_and_snapshot_errors() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(UnsupportedSnapshotHooks);

    let bad_space: Vec<_> = m
        .run_query("'$sp_hadd'(1, foo(1)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_space, vec![LeafAnswer::False]);

    let bad_remove: Vec<_> = m
        .run_query("'$sp_hadd'(s, '$host_remove'(a, b)).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_remove, vec![LeafAnswer::False]);

    let bad_snapshot: Vec<_> = m
        .run_query("'$sp_hmatch'(s, foo(X), T).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        bad_snapshot,
        vec![LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("unsupported term kind")],
        ))]
    );
}

#[test]
fn space_hooks_contains_exact_default_and_unset() {
    let mut m = MachineBuilder::default().build();
    let unset: Vec<_> = m
        .run_query("'$sp_hexists'(s, foo(1), R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(unset, vec![LeafAnswer::False]);

    m.set_space_hooks(Mem(vec![Term::atom("alpha")]));
    let default_ans: Vec<_> = m
        .run_query("'$sp_hexists'(s, alpha, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        default_ans,
        vec![LeafAnswer::from_bindings([("R", Term::atom("fallback"))])]
    );

    let bad_space: Vec<_> = m
        .run_query("'$sp_hexists'(1, alpha, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_space, vec![LeafAnswer::False]);
}

struct ExactHooks {
    items: Vec<Term>,
    fail_on_space: Option<String>,
}

impl SpaceHooks for ExactHooks {
    fn add(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
        self.items.push(term.clone());
        Ok(())
    }

    fn remove(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
        self.items.retain(|stored| stored != term);
        Ok(())
    }

    fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
        Ok(self.items.clone())
    }

    fn contains_exact(
        &mut self,
        space: &str,
        pattern: &Term,
    ) -> Result<Option<bool>, SpaceHookError> {
        if self.fail_on_space.as_deref() == Some(space) {
            return Err(SpaceHookError::new("exists failed: invalid space"));
        }
        match pattern {
            Term::Atom(_) | Term::Integer(_) | Term::List(_) => {
                Ok(Some(self.items.contains(pattern)))
            }
            _ => Ok(None),
        }
    }
}

#[test]
fn space_hooks_contains_exact_unifies_yes_no_fallback_and_errors() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(ExactHooks {
        items: vec![Term::atom("present"), Term::integer(-7)],
        fail_on_space: Some("bad".to_string()),
    });

    let hit: Vec<_> = m
        .run_query("'$sp_hexists'(s, present, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        hit,
        vec![LeafAnswer::from_bindings([("R", Term::atom("yes"))])]
    );

    let hit_bound: Vec<_> = m
        .run_query("'$sp_hexists'(s, -7, yes).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(hit_bound, vec![LeafAnswer::True]);

    let miss: Vec<_> = m
        .run_query("'$sp_hexists'(s, missing, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        miss,
        vec![LeafAnswer::from_bindings([("R", Term::atom("no"))])]
    );

    let miss_conflict: Vec<_> = m
        .run_query("'$sp_hexists'(s, missing, yes).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(miss_conflict, vec![LeafAnswer::False]);

    let fallback: Vec<_> = m
        .run_query("'$sp_hexists'(s, Var, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        fallback,
        vec![LeafAnswer::from_bindings([("R", Term::atom("fallback"))])]
    );

    let err: Vec<_> = m
        .run_query("'$sp_hexists'(bad, present, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        err,
        vec![LeafAnswer::Exception(Term::compound(
            "$space_error",
            [Term::atom("exists failed: invalid space")],
        ))]
    );
}

#[test]
fn space_hooks_contains_exact_term_string_peano_unicode_and_fallbacks() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, Mutex};

    fn normalize_term_string_for_exact(term: &Term) -> Option<Term> {
        match term {
            Term::Atom(s) => {
                if s == "[]" || s.starts_with('$') || s.bytes().all(|b| b.is_ascii_digit()) {
                    None
                } else {
                    Some(Term::Atom(s.clone()))
                }
            }
            Term::Integer(i) => Some(Term::Integer(i.clone())),
            Term::List(items) => items
                .iter()
                .map(normalize_term_string_for_exact)
                .collect::<Option<Vec<_>>>()
                .map(Term::List),
            Term::String(s) => {
                if s.is_empty() {
                    return None;
                }
                let mut buf = [0u8; 4];
                let mut items = Vec::with_capacity(s.chars().count());
                for ch in s.chars() {
                    let piece = ch.encode_utf8(&mut buf);
                    if piece == "$" || piece.bytes().all(|b| b.is_ascii_digit()) {
                        return None;
                    }
                    items.push(Term::Atom(piece.to_owned()));
                }
                Some(Term::List(items))
            }
            _ => None,
        }
    }

    struct InstrumentedPeanoExactHooks {
        items: Vec<Term>,
        exact_calls: Arc<Mutex<Vec<(String, Term, Option<bool>)>>>,
        match_calls: Arc<AtomicUsize>,
    }

    impl SpaceHooks for InstrumentedPeanoExactHooks {
        fn add(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
            let normalized = normalize_term_string_for_exact(term).unwrap_or_else(|| term.clone());
            self.items.push(normalized);
            Ok(())
        }

        fn remove(&mut self, _space: &str, term: &Term) -> Result<(), SpaceHookError> {
            let normalized = normalize_term_string_for_exact(term).unwrap_or_else(|| term.clone());
            self.items.retain(|stored| stored != &normalized);
            Ok(())
        }

        fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
            self.match_calls.fetch_add(1, Ordering::Relaxed);
            Ok(self.items.clone())
        }

        fn contains_exact(
            &mut self,
            space: &str,
            pattern: &Term,
        ) -> Result<Option<bool>, SpaceHookError> {
            let result = normalize_term_string_for_exact(pattern)
                .map(|normalized| self.items.contains(&normalized));
            self.exact_calls
                .lock()
                .unwrap()
                .push((space.to_owned(), pattern.clone(), result));
            Ok(result)
        }
    }

    let exact_calls = Arc::new(Mutex::new(Vec::new()));
    let match_calls = Arc::new(AtomicUsize::new(0));
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(InstrumentedPeanoExactHooks {
        items: Vec::new(),
        exact_calls: Arc::clone(&exact_calls),
        match_calls: Arc::clone(&match_calls),
    });

    for fact in [
        "['Z']",
        "['S', 'Z']",
        "[num, ['S', 'Z']]",
        "[num, ['S', ['S', 'Z']]]",
        "['α', 'β']",
        "[]",
        "'$str'('SZ')",
        "[a, 5]",
        "1267650600228229401496703205376",
    ] {
        let add_ans: Vec<_> = m
            .run_query(format!("'$sp_hadd'('&self', {fact})."))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(add_ans, vec![LeafAnswer::True], "add failed for {fact}");
    }

    let expected_calls = [
        (
            "'$sp_hexists'('&self', ['Z'], R).",
            "yes",
            Term::string("Z"),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', ['S', 'Z'], R).",
            "yes",
            Term::string("SZ"),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', [num, ['S', 'Z']], R).",
            "yes",
            Term::list([Term::atom("num"), Term::string("SZ")]),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', [num, ['S', ['S', 'Z']]], R).",
            "yes",
            Term::list([
                Term::atom("num"),
                Term::list([Term::atom("S"), Term::string("SZ")]),
            ]),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', [num, ['S', ['S', ['S', 'Z']]]], R).",
            "no",
            Term::list([
                Term::atom("num"),
                Term::list([
                    Term::atom("S"),
                    Term::list([Term::atom("S"), Term::string("SZ")]),
                ]),
            ]),
            Some(false),
        ),
        (
            "'$sp_hexists'('&self', ['α', 'β'], R).",
            "yes",
            Term::string("αβ"),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', ['α', 'γ'], R).",
            "no",
            Term::string("αγ"),
            Some(false),
        ),
        (
            "'$sp_hexists'('&self', [], R).",
            "yes",
            Term::list([]),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', '$str'('SZ'), R).",
            "fallback",
            Term::compound("$str", [Term::atom("SZ")]),
            None,
        ),
        (
            "'$sp_hexists'('&self', [a, 5], R).",
            "yes",
            Term::list([Term::atom("a"), Term::integer(5)]),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', [a, '5'], R).",
            "fallback",
            Term::string("a5"),
            None,
        ),
        (
            "'$sp_hexists'('&self', [a, '$'], R).",
            "fallback",
            Term::string("a$"),
            None,
        ),
        (
            "'$sp_hexists'('&self', [num, ['S', X]], R).",
            "fallback",
            Term::list([
                Term::atom("num"),
                Term::list([Term::atom("S"), Term::variable("_A")]),
            ]),
            None,
        ),
        (
            "'$sp_hexists'('&self', 1267650600228229401496703205376, R).",
            "yes",
            Term::integer("1267650600228229401496703205376".parse::<dashu::Integer>().unwrap()),
            Some(true),
        ),
        (
            "'$sp_hexists'('&self', 1.5, R).",
            "fallback",
            Term::float(1.5),
            None,
        ),
    ];

    for (query, expected_atom, expected_term, expected_result) in expected_calls {
        exact_calls.lock().unwrap().clear();
        let ans: Vec<_> = m
            .run_query(query)
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        assert_eq!(
            ans,
            vec![LeafAnswer::from_bindings([("R", Term::atom(expected_atom))])],
            "unexpected answer for {query}"
        );
        let calls = exact_calls.lock().unwrap();
        assert_eq!(calls.len(), 1, "expected 1 hook call for {query}");
        assert_eq!(calls[0].0, "&self");
        assert_eq!(calls[0].1, expected_term, "term mismatch for {query}");
        assert_eq!(calls[0].2, expected_result, "result mismatch for {query}");
    }

    exact_calls.lock().unwrap().clear();
    let rational_ans: Vec<_> = m
        .run_query("X is 1 rdiv 3, '$sp_hexists'('&self', X, R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(rational_ans.len(), 1);
    match &rational_ans[0] {
        LeafAnswer::LeafAnswer { bindings, .. } => {
            assert_eq!(bindings["R"], Term::atom("fallback"));
        }
        other => panic!("expected fallback rational binding, got {other:?}"),
    }
    let calls = exact_calls.lock().unwrap();
    assert_eq!(calls.len(), 1);
    assert!(matches!(calls[0].1, Term::Rational(_)));
    assert_eq!(calls[0].2, None);
    assert_eq!(match_calls.load(Ordering::Relaxed), 0);
}
