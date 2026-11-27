use scryer_prolog::{LeafAnswer, MachineBuilder, SpaceHooks, Term};

struct Mem(Vec<String>);

impl SpaceHooks for Mem {
    fn add(&mut self, _space: &str, atom_text: &str) -> Result<(), String> {
        self.0.push(atom_text.to_string());
        Ok(())
    }

    fn matches(&mut self, _space: &str, _pattern_text: &str) -> Result<String, String> {
        Ok(format!("[{}]", self.0.join(",")))
    }
}

#[test]
fn space_hooks_add_and_match() {
    let mut m = MachineBuilder::default().build();
    m.set_space_hooks(Box::new(Mem(Vec::new())));

    let add_ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, \"foo(1)\").")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(add_ans, vec![LeafAnswer::True]);

    let match_ans: Vec<_> = m
        .run_query("'$sp_hmatch'(s, \"foo(X)\", T).")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(
        match_ans,
        vec![LeafAnswer::from_bindings([("T", Term::atom("[foo(1)]"))])]
    );
}

#[test]
fn space_hooks_unset_fails() {
    let mut m = MachineBuilder::default().build();
    let ans: Vec<_> = m
        .run_query("'$sp_hadd'(s, \"foo(1)\").")
        .collect::<Result<Vec<_>, _>>()
        .unwrap();
    assert_eq!(ans, vec![LeafAnswer::False]);
}
