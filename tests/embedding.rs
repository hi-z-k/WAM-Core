//! Verify the library through the same public API that hosts use.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use wam_core::{
    ExtensionAnswer, LeafAnswer, Machine, MachineBuilder, OutputStreamConfig, QueryState,
    StreamConfig, Term,
};

#[test]
fn host_runs_query_and_receives_output() {
    let output = Arc::new(Mutex::new(Vec::new()));
    let captured = Arc::clone(&output);
    let writer = OutputStreamConfig::callback(Box::new(move |buffer| {
        captured
            .lock()
            .expect("host output lock poisoned")
            .append(buffer.get_mut());
        buffer.set_position(0);
    }));
    let streams = StreamConfig::in_memory().with_user_output(writer);
    let mut machine = MachineBuilder::new().with_streams(streams).build();

    let mut answers = machine.run_query("write(host), flush_output, X is 1+2.");
    assert_eq!(
        answers.next(),
        Some(Ok(LeafAnswer::from_bindings([("X", Term::integer(3))]))),
        "the host should receive the query binding",
    );
    assert_eq!(answers.next(), None, "the query should have one answer");
    assert_eq!(
        output.lock().expect("host output lock poisoned").as_slice(),
        b"host",
        "the host callback should receive the query output",
    );
}

const FAMILY: [(&str, &str); 4] = [
    ("ada", "bea"),
    ("ada", "cal"),
    ("bea", "dan"),
    ("dan", "eli"),
];

enum ParentSource<'a> {
    Facts(&'a [(&'a str, &'a str)]),
    Callback,
}

fn install_ancestor(machine: &mut Machine, parents: ParentSource<'_>) {
    let x = Term::variable("X");
    let y = Term::variable("Y");
    let z = Term::variable("Z");
    let parent = |from, to| Term::compound("parent", [from, to]);
    let ancestor = |from, to| Term::compound("ancestor", [from, to]);
    let rule = |head, body| Term::compound(":-", [head, body]);
    let mut clauses: Vec<_> = match parents {
        ParentSource::Facts(edges) => edges
            .iter()
            .map(|&(from, to)| parent(Term::atom(from), Term::atom(to)))
            .collect(),
        ParentSource::Callback => vec![rule(
            parent(x.clone(), y.clone()),
            Term::compound(
                ":",
                [
                    Term::atom("iso_ext"),
                    Term::compound(
                        "extension_answers",
                        [Term::atom("children"), Term::list([x.clone()]), y.clone()],
                    ),
                ],
            ),
        )],
    };
    clauses.extend([
        rule(ancestor(x.clone(), y.clone()), parent(x.clone(), y.clone())),
        rule(
            ancestor(x.clone(), y.clone()),
            Term::conjunction([parent(x, z.clone()), ancestor(z, y)]),
        ),
    ]);
    machine
        .add_clauses(clauses)
        .expect("install ancestor rules");
}

fn ancestor_query<'machine>(machine: &'machine mut Machine, person: &str) -> QueryState<'machine> {
    machine
        .run_predicate(
            "ancestor",
            &[Term::atom(person), Term::variable("Descendant")],
        )
        .expect("start ancestor query")
}

fn descendant(name: &str) -> LeafAnswer {
    LeafAnswer::from_bindings([("Descendant", Term::atom(name))])
}

fn descendants(machine: &mut Machine) -> Vec<LeafAnswer> {
    ancestor_query(machine, "ada")
        .filter(|answer| *answer != Ok(LeafAnswer::False))
        .collect::<Result<_, _>>()
        .expect("complete ancestor query")
}

type Child = Result<&'static str, &'static str>;

struct Children {
    answers: std::vec::IntoIter<Child>,
    closed: Arc<AtomicUsize>,
}

impl Iterator for Children {
    type Item = Result<ExtensionAnswer, String>;

    fn next(&mut self) -> Option<Self::Item> {
        self.answers.next().map(|answer| {
            answer
                .map(|name| (Term::atom(name), Vec::new()))
                .map_err(str::to_owned)
        })
    }
}

impl Drop for Children {
    fn drop(&mut self) {
        self.closed.fetch_add(1, Ordering::Relaxed);
    }
}

fn register_children(
    machine: &mut Machine,
    lookup: impl Fn(&str) -> Vec<Child> + Send + 'static,
    closed: Arc<AtomicUsize>,
) {
    machine.register_extension_cursor("children", 1, move |args| {
        let [Term::Atom(person)] = args else {
            return Err("children expects one person atom".into());
        };
        Ok(Box::new(Children {
            answers: lookup(person).into_iter(),
            closed: Arc::clone(&closed),
        }))
    });
}

#[test]
fn typed_ancestor_frontend_uses_facts_and_swappable_providers() {
    let expected = ["bea", "cal", "dan", "eli"].map(descendant);
    let mut bare = MachineBuilder::new().build();
    install_ancestor(&mut bare, ParentSource::Facts(&FAMILY));
    assert_eq!(descendants(&mut bare), expected, "installed facts");

    let mut hosted = MachineBuilder::new().build();
    install_ancestor(&mut hosted, ParentSource::Callback);
    let vector_closed = Arc::new(AtomicUsize::new(0));
    let edges = Vec::from(FAMILY);
    register_children(
        &mut hosted,
        move |person| {
            edges
                .iter()
                .filter(|(from, _)| *from == person)
                .map(|&(_, child)| Ok(child))
                .collect()
        },
        Arc::clone(&vector_closed),
    );
    assert_eq!(descendants(&mut hosted), expected, "vector provider");
    let before_swap = vector_closed.load(Ordering::Relaxed);

    let mut indexed = BTreeMap::<_, Vec<_>>::new();
    for (from, to) in FAMILY {
        indexed.entry(from).or_default().push(to);
    }
    let indexed_closed = Arc::new(AtomicUsize::new(0));
    register_children(
        &mut hosted,
        move |person| {
            indexed
                .get(person)
                .into_iter()
                .flatten()
                .copied()
                .map(Ok)
                .collect()
        },
        Arc::clone(&indexed_closed),
    );
    assert_eq!(descendants(&mut hosted), expected, "indexed provider");
    assert!(
        indexed_closed.load(Ordering::Relaxed) > 0,
        "indexed provider ran"
    );
    assert_eq!(
        vector_closed.load(Ordering::Relaxed),
        before_swap,
        "replaced provider stayed idle"
    );
}

#[test]
fn ancestor_provider_releases_cursors_on_drop_and_error() {
    let mut machine = MachineBuilder::new().build();
    install_ancestor(&mut machine, ParentSource::Callback);
    let closed = Arc::new(AtomicUsize::new(0));
    register_children(
        &mut machine,
        |person| match person {
            "ada" => vec![Ok("bea"), Ok("cal")],
            "broken" => vec![Ok("bea"), Err("parent lookup failed")],
            _ => Vec::new(),
        },
        Arc::clone(&closed),
    );
    let expected = ["bea", "cal"].map(descendant);

    let mut query = ancestor_query(&mut machine, "ada");
    assert_eq!(query.next(), Some(Ok(descendant("bea"))), "first answer");
    assert_eq!(closed.load(Ordering::Relaxed), 0, "cursor is still live");
    drop(query);
    assert_eq!(
        closed.load(Ordering::Relaxed),
        1,
        "early drop closes the cursor once"
    );
    assert_eq!(
        descendants(&mut machine),
        expected,
        "reuse after early drop"
    );

    let before = closed.load(Ordering::Relaxed);
    let mut query = ancestor_query(&mut machine, "broken");
    assert_eq!(
        query.next(),
        Some(Ok(descendant("bea"))),
        "answer before error"
    );
    assert_eq!(
        closed.load(Ordering::Relaxed),
        before,
        "cursor is still live"
    );
    let error = Term::compound(
        "error",
        [
            Term::compound("foreign_error", [Term::atom("parent lookup failed")]),
            Term::atom("context"),
        ],
    );
    assert_eq!(
        query.next(),
        Some(Err(error)),
        "provider error reaches the host"
    );
    assert_eq!(
        closed.load(Ordering::Relaxed),
        before + 1,
        "error closes the cursor"
    );
    drop(query);
    assert_eq!(
        closed.load(Ordering::Relaxed),
        before + 1,
        "cursor closes once"
    );
    assert_eq!(
        descendants(&mut machine),
        expected,
        "reuse after provider error"
    );
}
