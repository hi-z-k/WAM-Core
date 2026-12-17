//! Host callbacks for space storage and matching.

use std::{error::Error, fmt};

use crate::Term;

/// An error from a host space operation.
#[derive(Debug)]
pub struct SpaceHookError(String);

impl SpaceHookError {
    /// Creates a space error with the host's diagnostic message.
    pub fn new(message: impl Into<String>) -> Self {
        Self(message.into())
    }
}

impl fmt::Display for SpaceHookError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Error for SpaceHookError {}

/// Host callbacks that the machine uses to store and match terms.
pub trait SpaceHooks: Send {
    /// Adds a term to the selected space.
    ///
    /// # Errors
    /// Returns a host error if the term cannot be stored.
    fn add(&mut self, space: &str, term: &Term) -> Result<(), SpaceHookError>;

    /// Removes a term from the selected space. An absent term is a success.
    ///
    /// # Errors
    /// Returns a host error if the term cannot be removed.
    fn remove(&mut self, space: &str, term: &Term) -> Result<(), SpaceHookError>;

    /// Takes a snapshot of matching terms in host result order.
    ///
    /// # Errors
    /// Returns a host error if the lookup cannot be performed.
    fn matches(&mut self, space: &str, pattern: &Term) -> Result<Vec<Term>, SpaceHookError>;

    /// Checks exact ground membership of `pattern` in `space`.
    ///
    /// Returning `Ok(None)` delegates to snapshot matching via [`SpaceHooks::matches`].
    ///
    /// # Errors
    /// Returns a host error if the lookup cannot be performed.
    fn contains_exact(
        &mut self,
        _space: &str,
        _pattern: &Term,
    ) -> Result<Option<bool>, SpaceHookError> {
        Ok(None)
    }
}

impl fmt::Debug for dyn SpaceHooks {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SpaceHooks")
    }
}
