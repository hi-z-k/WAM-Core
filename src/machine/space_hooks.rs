//! Host callback trait for external MeTTa space storage and matching.

use std::fmt;

/// Host callbacks invoked by `'$sp_hadd'/2` and `'$sp_hmatch'/3`.
pub trait SpaceHooks: Send {
    /// Add one atom. `atom_text` is a Prolog term in canonical write form.
    fn add(&mut self, space: &str, atom_text: &str) -> Result<(), String>;
    /// Return Prolog text of a list: `[T1,T2,...]` of every stored atom that unifies-candidate with the pattern.
    fn matches(&mut self, space: &str, pattern_text: &str) -> Result<String, String>;
}

impl fmt::Debug for dyn SpaceHooks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SpaceHooks")
    }
}
