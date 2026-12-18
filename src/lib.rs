//! An embeddable Warren Abstract Machine based on Scryer Prolog.
//!
//! Use [`MachineBuilder`] to create a machine, configure host I/O with
//! [`StreamConfig`], and use [`Machine::run_query`] to read answers.
#![recursion_limit = "4112"]
#![deny(missing_docs)]

#[macro_use]
extern crate static_assertions;

#[macro_use]
pub(crate) mod macros;
#[macro_use]
pub(crate) mod atom_table;
pub(crate) mod offset_table;
#[macro_use]
pub(crate) mod arena;
#[macro_use]
pub(crate) mod parser;
#[macro_use]
pub(crate) mod functor_macro;
mod allocator;
mod arithmetic;
pub(crate) mod codegen;
mod debray_allocator;
#[cfg(feature = "ffi")]
mod ffi;
mod forms;
mod heap_iter;
pub(crate) mod heap_print;
#[cfg(feature = "http")]
mod http;
mod indexing;
mod indexing_iter;
mod variable_records;

#[macro_use]
pub(crate) mod instructions;

mod iterators;
pub(crate) mod machine;
mod raw_block;
pub(crate) mod read;
#[cfg(feature = "repl")]
mod repl_helper;
mod targets;
pub(crate) mod types;

// Re-exports
pub use machine::Machine;
pub use machine::config::*;
pub use machine::host_call_hooks::{HostCallError, HostCallHooks};
pub use machine::lib_machine::*;
pub use machine::space_hooks::{SpaceHookError, SpaceHooks};

#[cfg(target_arch = "wasm32")]
pub mod wasm;

#[cfg(not(target_arch = "wasm32"))]
/// The entry point for the Scryer Prolog CLI.
pub fn run_binary() -> std::process::ExitCode {
    use crate::atom_table::Atom;

    #[cfg(feature = "repl")]
    use crate::machine::INTERRUPT;

    #[cfg(feature = "repl")]
    ctrlc::set_handler(move || {
        INTERRUPT.store(true, std::sync::atomic::Ordering::Relaxed);
    })
    .unwrap();

    #[cfg(target_arch = "wasm32")]
    let runtime = tokio::runtime::Builder::new_current_thread()
        .enable_all()
        .build()
        .unwrap();

    #[cfg(not(target_arch = "wasm32"))]
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .unwrap();

    runtime.block_on(async move {
        let mut wam = MachineBuilder::default()
            .with_streams(StreamConfig::stdio())
            .build();
        wam.run_module_predicate(atom!("$toplevel"), (atom!("$repl"), 0))
    })
}


/// Output and input-variable substitutions for one extension answer.
pub type ExtensionAnswer = (Term, Vec<(String, Term)>);

/// Error returned by a typed host extension callback.
#[derive(Clone, Debug)]
pub enum ExtensionError {
    /// Raise the traditional extension error with this message.
    Message(String),
    /// Throw this Prolog term directly.
    Exception(Term),
}

impl From<String> for ExtensionError { fn from(value: String) -> Self { Self::Message(value) } }
impl From<&str> for ExtensionError { fn from(value: &str) -> Self { Self::Message(value.to_owned()) } }

/// An owned stream of extension answers. Its destructor releases host resources.
pub type ExtensionCursor = Box<dyn Iterator<Item = Result<ExtensionAnswer, String>> + Send>;
