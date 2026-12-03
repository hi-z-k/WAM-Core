//! Verify the library through the same public API that hosts use.

use std::sync::{Arc, Mutex};

use wam_core::{LeafAnswer, MachineBuilder, OutputStreamConfig, StreamConfig, Term};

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
