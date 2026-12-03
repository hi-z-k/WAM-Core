//! Host callbacks for general foreign calls from WAM-Core.

use std::{error::Error, fmt};

use crate::Term;

/// An error returned by a host call or evaluation callback.
#[derive(Debug)]
pub struct HostCallError(String);

impl HostCallError {
    /// Creates a host call error with the given diagnostic message.
    pub fn new(message: impl Into<String>) -> Self {
        Self(message.into())
    }
}

impl fmt::Display for HostCallError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for HostCallError {}

/// Host callbacks invoked by `'$host_call'/4` and `'$host_eval'/3`.
///
/// The host maintains any opaque object-identity state (such as handles
/// embedded in `Term::Compound("$gnd", ..)`) outside the WAM heap.
pub trait HostCallHooks: Send {
    /// Invokes a host function with already-converted argument terms.
    ///
    /// # Errors
    /// Returns a [`HostCallError`] if the host call fails.
    fn call(&mut self, space: &str, func: &Term, args: &[Term]) -> Result<Term, HostCallError>;

    /// Evaluates a host code snippet and returns the resulting term.
    ///
    /// # Errors
    /// Returns a [`HostCallError`] if host evaluation fails.
    fn eval(&mut self, space: &str, code: &str) -> Result<Term, HostCallError>;
}

impl fmt::Debug for dyn HostCallHooks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("HostCallHooks")
    }
}
