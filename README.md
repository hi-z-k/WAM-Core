# WAM-Core

`wam-core` embeds a Prolog engine in Rust. Load Prolog clauses, run queries in
process, and read the answers as Rust values.

Add WAM-Core to your application's `Cargo.toml`.

```toml
[dependencies]
wam-core = { git = "https://github.com/hi-z-k/WAM-Core.git", branch = "wam-core", default-features = false }
```

## Run a query

```rust
use wam_core::{LeafAnswer, MachineBuilder, Term};

fn main() {
    let mut machine = MachineBuilder::new().build();
    machine.consult_module_string(
        "user",
        "
        parent(alice, bob).
        parent(bob, carol).
        ancestor(X, Y) :- parent(X, Y).
        ancestor(X, Y) :- parent(X, Z), ancestor(Z, Y).
        ",
    );

    let mut answers = machine.run_query("ancestor(alice, Who).");
    for name in ["bob", "carol"] {
        assert_eq!(
            answers.next(),
            Some(Ok(LeafAnswer::from_bindings([(
                "Who",
                Term::Atom(name.into()),
            )]))),
        );
    }
}
```

Each answer binds the query variable `Who` to a Prolog atom, represented by
`Term::Atom`. A query yields `Result<LeafAnswer, Term>`. Prolog errors appear as
`Err(Term)`, and other thrown terms appear as `LeafAnswer::Exception`. Drop the
query iterator to release its borrow and clean up the query before using the
machine again.

Run `cargo doc --no-deps --open` from the WAM-Core checkout to browse the API
documentation for machine configuration, structured terms, and host callbacks.

## Optional Cargo features

The default feature list is empty. Add a `features` array to the dependency
entry to enable the capabilities your application uses. For example, use
`features = ["html"]` to enable `load_html/3` from Prolog's `library(sgml)`.

| Feature | Capability and dependency cost |
| --- | --- |
| `repl` | Interactive line editing and interrupt handling via `crossterm`, `ctrlc`, and `rustyline`. |
| `hostname` | Hostname lookup via the `hostname` crate. |
| `ffi` | Calls into native libraries via `libffi` and `libloading`. |
| `html` | HTML parsing via `scraper` and `ego-tree`. |
| `xml` | XML parsing via `roxmltree`. |
| `tls` | TLS streams via `native-tls`, which uses OpenSSL on Linux. |
| `http` | HTTP client and server via `reqwest` and `warp`. This also brings in platform TLS dependencies. |
| `crypto-full` | Additional cryptographic operations via `ring` and its native code. |
| `all-pure` | Enables `repl`, `hostname`, `html`, and `xml`. |
| `all-simple-cross` | Enables `all-pure`, `ffi`, and `crypto-full`. |

Restore the previous default capabilities by adding
`features = ["all-simple-cross", "tls", "http"]` to the dependency entry.

## Building and testing

WAM-Core requires Rust 1.93.1 or newer and uses the 2024 edition.

```bash
cargo build --locked
cargo test --locked --doc
cargo test --locked --test embedding
```

## Upstream Attribution and License

`wam-core` is derived from [Scryer Prolog](https://github.com/mthom/scryer-prolog), authored by Mark Thom (`markjordanthom@gmail.com`) and contributors.

Licensed under the **BSD 3-Clause License** — see [`LICENSE`](LICENSE) (Copyright (c) 2016, Mark Thom).
