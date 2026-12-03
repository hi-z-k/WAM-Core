use std::collections::HashMap;

use wam_core::{
    HostCallError, HostCallHooks, LeafAnswer, MachineBuilder, SpaceHookError, SpaceHooks, Term,
};

struct TestHostHooks {
    next_id: i64,
    objects: HashMap<i64, Vec<Term>>,
}

impl TestHostHooks {
    fn new() -> Self {
        Self {
            next_id: 1,
            objects: HashMap::new(),
        }
    }
}

impl HostCallHooks for TestHostHooks {
    fn call(&mut self, space: &str, func: &Term, args: &[Term]) -> Result<Term, HostCallError> {
        match func {
            Term::Atom(name) if name == "make" => {
                let id = self.next_id;
                self.next_id += 1;
                self.objects.insert(id, args.to_vec());
                Ok(Term::compound("$gnd", [Term::integer(id)]))
            }
            Term::Atom(name) if name == "inspect" => {
                let [Term::Compound(tag, fields)] = args else {
                    return Err(HostCallError::new("inspect expects handle"));
                };
                if tag != "$gnd" {
                    return Err(HostCallError::new("inspect expects $gnd"));
                }
                let [Term::Integer(id)] = fields.as_slice() else {
                    return Err(HostCallError::new("inspect expects integer handle"));
                };
                let id = i64::try_from(id).map_err(|_| HostCallError::new("bad handle"))?;
                let stored = self
                    .objects
                    .get(&id)
                    .ok_or_else(|| HostCallError::new("unknown handle"))?;
                Ok(Term::compound(
                    "seen",
                    [Term::atom(space), Term::list(stored.clone())],
                ))
            }
            Term::Atom(name) if name == "join_chars" => Ok(Term::list(args.to_vec())),
            other => Err(HostCallError::new(format!("call failed: {other:?}"))),
        }
    }

    fn eval(&mut self, space: &str, code: &str) -> Result<Term, HostCallError> {
        if code == "bad" {
            return Err(HostCallError::new(format!("eval failed in {space}")));
        }
        if code == "unsupported" {
            return Ok(Term::string("unsupported"));
        }
        Ok(Term::compound(
            "evaled",
            [Term::atom(space), Term::atom(code)],
        ))
    }
}

struct DummySpaceHooks;

impl SpaceHooks for DummySpaceHooks {
    fn add(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Ok(())
    }

    fn remove(&mut self, _space: &str, _term: &Term) -> Result<(), SpaceHookError> {
        Ok(())
    }

    fn matches(&mut self, _space: &str, _pattern: &Term) -> Result<Vec<Term>, SpaceHookError> {
        Ok(vec![Term::atom("from_space")])
    }
}

#[test]
fn host_call_hooks_unset_fails() {
    let mut m = MachineBuilder::default().build();
    let call_ans: Vec<_> = m
        .run_query("'$host_call'('&self', make, [], Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(call_ans, vec![LeafAnswer::False]);

    let eval_ans: Vec<_> = m
        .run_query("'$host_eval'('&self', \"1+1\", Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(eval_ans, vec![LeafAnswer::False]);
}

#[test]
fn host_call_hooks_roundtrip_identity_and_space_independence() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(DummySpaceHooks);
    m.set_host_call_hooks(TestHostHooks::new());
    m.consult_module_string(
        "user",
        "wrap_call(S, F, As, R) :- '$host_call'(S, F, As, R).\n\
         wrap_eval(S, C, R) :- '$host_eval'(S, C, R).\n",
    );

    let roundtrip: Vec<_> = m
        .run_query("wrap_call('&self', make, [1, 2], H), wrap_call('&self', inspect, [H], R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        roundtrip,
        vec![LeafAnswer::from_bindings([
            ("H", Term::compound("$gnd", [Term::integer(1)])),
            (
                "R",
                Term::compound(
                    "seen",
                    [
                        Term::atom("&self"),
                        Term::list([Term::integer(1), Term::integer(2)])
                    ]
                )
            ),
        ])]
    );

    // Lists of 1-char atoms are represented as Prolog strings on heap and must still pass as args.
    let char_list_args: Vec<_> = m
        .run_query("'$host_call'('&self', join_chars, [a, b], R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        char_list_args,
        vec![LeafAnswer::from_bindings([("R", Term::string("ab"),)])]
    );

    let eval_ans: Vec<_> = m
        .run_query("wrap_eval('&self', \"math.pi\", R).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        eval_ans,
        vec![LeafAnswer::from_bindings([(
            "R",
            Term::compound("evaled", [Term::atom("&self"), Term::atom("math.pi")]),
        )])]
    );

    // SpaceHooks remains separate and unaffected.
    let space_ans: Vec<_> = m
        .run_query("'$sp_hmatch'('&self', _, Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        space_ans,
        vec![LeafAnswer::from_bindings([(
            "Out",
            Term::list([Term::atom("from_space")]),
        )])]
    );
}

#[test]
fn host_call_hooks_invalid_inputs_and_errors() {
    let mut m = MachineBuilder::default().build();
    m.set_host_call_hooks(TestHostHooks::new());

    let bad_space: Vec<_> = m
        .run_query("'$host_call'(1, make, [], Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_space, vec![LeafAnswer::False]);

    let bad_args: Vec<_> = m
        .run_query("'$host_call'('&self', make, not_a_list, Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_args, vec![LeafAnswer::False]);

    let bad_code: Vec<_> = m
        .run_query("'$host_eval'('&self', 123, Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(bad_code, vec![LeafAnswer::False]);

    let call_err: Vec<_> = m
        .run_query("'$host_call'('&self', missing_fn, [], Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        call_err,
        vec![LeafAnswer::Exception(Term::compound(
            "$host_error",
            [Term::atom("call failed: Atom(\"missing_fn\")")],
        ))]
    );

    let eval_err: Vec<_> = m
        .run_query("'$host_eval'('&self', \"bad\", Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        eval_err,
        vec![LeafAnswer::Exception(Term::compound(
            "$host_error",
            [Term::atom("eval failed in &self")],
        ))]
    );

    let bad_result: Vec<_> = m
        .run_query("'$host_eval'('&self', \"unsupported\", Out).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        bad_result,
        vec![LeafAnswer::Exception(Term::compound(
            "$host_error",
            [Term::atom("unsupported term kind")],
        ))]
    );
}
