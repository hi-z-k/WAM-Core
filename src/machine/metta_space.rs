//! Native MeTTa space store: atoms live in copied heap segments, indexed by a
//! caller-supplied key atom (the head symbol), so spaces scale past `assertz`.
use super::machine_state::Ball;
use crate::atom_table::Atom;
use fxhash::FxBuildHasher;
use indexmap::IndexMap;

#[derive(Debug, Default)]
pub struct SpaceStore {
    pub(super) atoms: Vec<Option<Ball>>,
    pub(super) buckets: IndexMap<Atom, Vec<usize>, FxBuildHasher>,
}

pub(crate) type SpaceDir = IndexMap<Atom, SpaceStore, FxBuildHasher>;
