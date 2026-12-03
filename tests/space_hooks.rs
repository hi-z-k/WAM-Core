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
