# WAM-Core

`wam-core` is an embeddable Warren Abstract Machine (WAM) library in Rust derived from [Scryer Prolog](https://github.com/mthom/scryer-prolog). It provides an in-process Prolog engine configurable via Rust builders, programmatic clause installation, query iteration over structured `Term` answers, custom stream callbacks, and host callbacks (`SpaceHooks`) for external atom-space storage and matching.

## Features and Public API

The crate builds as an `rlib` / `cdylib` library (`Cargo.toml`) exposing the embedding API from the crate root (`src/lib.rs`):

- **Machine configuration & lifecycle** ([`src/machine/config.rs`](src/machine/config.rs)):
  - `MachineBuilder::new()` / `MachineBuilder::default()` configures streams (`with_streams(StreamConfig)`) and toplevel (`with_toplevel(...)`) and constructs a `Machine` via `.build()`.
  - `StreamConfig::in_memory()`, `StreamConfig::stdio()`, and `StreamConfig::from_callbacks(...)` control `user_input`, `user_output`, and `user_error` (`OutputStreamConfig::{memory, stdout, stderr, callback}`).
- **Loading & installing clauses** ([`src/machine/lib_machine/mod.rs`](src/machine/lib_machine/mod.rs), [`src/machine/metta_install.rs`](src/machine/metta_install.rs)):
  - `Machine::consult_module_string(&mut self, module_name: &str, program: impl Into<String>)` and `Machine::load_module_string(...)` load Prolog source from strings.
  - `Machine::add_clauses(&mut self, clauses: Vec<Term>) -> Result<(), String>` compiles structured `Term` facts and `:-(Head, Body)` rules directly into module `user`.
  - `Machine::install_unit_fact(&mut self, name: &str, value: i32)` installs single-argument integer facts directly into the WAM code store.
- **Query execution & terms** ([`src/machine/lib_machine/mod.rs`](src/machine/lib_machine/mod.rs)):
  - `Machine::run_query(&mut self, query: impl Into<String>) -> QueryState<'_>` returns an iterator yielding `Result<LeafAnswer, Term>`:
    - `LeafAnswer::True` / `LeafAnswer::False`
    - `LeafAnswer::LeafAnswer { bindings, .. }` (constructible in tests via `LeafAnswer::from_bindings(...)`)
    - `LeafAnswer::Exception(Term)`
  - `Term` represents values across the host boundary (`Integer`, `Rational`, `Float`, `Atom`, `String`, `List`, `Compound`, `Var`).
- **Host space callbacks** ([`src/machine/space_hooks.rs`](src/machine/space_hooks.rs), [`src/machine/metta_install.rs`](src/machine/metta_install.rs)):
  - Implement `SpaceHooks` (`add`, `remove`, `matches`, returning `Result<_, SpaceHookError>`) and attach it with `Machine::set_space_hooks(&mut self, hooks: impl SpaceHooks + 'static)`.
  - Prolog code calls `'$sp_hadd'(Space, Term)`, `'$sp_hadd'(Space, '$host_remove'(Term))`, and `'$sp_hmatch'(Space, Pattern, OutList)`. Host errors (`SpaceHookError`) and unsupported snapshot terms raise `'$space_error'(Message)` as a Prolog exception (`LeafAnswer::Exception`), while unset hooks or invalid arguments fail (`LeafAnswer::False`).

### Optional Cargo Features

From `Cargo.toml`:
- `default = ["all-simple-cross", "tls", "http"]`
- `all-pure = ["repl", "hostname"]`
- `all-simple-cross = ["all-pure", "ffi", "crypto-full"]`
- Individual toggles: `ffi` (`libffi`), `repl` (`crossterm`, `ctrlc`, `rustyline`), `hostname`, `tls` (`native-tls`), `http` (`warp`, `reqwest`), `crypto-full` (`ring`).

For non-WASM targets, `wam_core::run_binary()` is also exposed to start the interactive `$toplevel` REPL with stdio streams.

## Minimal Embedding Example

Based on [`tests/embedding.rs`](tests/embedding.rs):

```rust
use std::sync::{Arc, Mutex};
use wam_core::{LeafAnswer, MachineBuilder, OutputStreamConfig, StreamConfig, Term};

fn main() {
    let output = Arc::new(Mutex::new(Vec::new()));
    let captured = Arc::clone(&output);
    let writer = OutputStreamConfig::callback(Box::new(move |buffer| {
        captured.lock().unwrap().append(buffer.get_mut());
        buffer.set_position(0);
    }));

    let streams = StreamConfig::in_memory().with_user_output(writer);
    let mut machine = MachineBuilder::new().with_streams(streams).build();

    let mut answers = machine.run_query("write(host), flush_output, X is 1+2.");
    assert_eq!(
        answers.next(),
        Some(Ok(LeafAnswer::from_bindings([("X", Term::integer(3))]))),
    );
    assert_eq!(answers.next(), None);
    assert_eq!(output.lock().unwrap().as_slice(), b"host");
}
```

For host-backed space storage, register a `SpaceHooks` implementation via `machine.set_space_hooks(...)` and query `'$sp_hadd'/2` / `'$sp_hmatch'/3` (see [`tests/space_hooks.rs`](tests/space_hooks.rs)).

## Building and Testing

Minimum supported Rust version (`Cargo.toml`): **1.93.1** (edition `2024`).

```bash
# Build the library
cargo build --locked --offline

# Run embedding and space-hooks integration tests
cargo test --locked --offline --test embedding --test space_hooks

# Run the full test suite
cargo test --locked --offline
```

## Upstream Attribution and License

`wam-core` is derived from [Scryer Prolog](https://github.com/mthom/scryer-prolog), authored by Mark Thom (`markjordanthom@gmail.com`) and contributors.

Licensed under the **BSD 3-Clause License** — see [`LICENSE`](LICENSE) (Copyright (c) 2016, Mark Thom).
