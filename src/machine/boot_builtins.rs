//! Relocatable output of the source bootstrap compiler for `builtins.pl`.
//!
//! Regenerate from this checkout with:
//! `WAM_REGENERATE_BUILTINS=1 cargo test --locked --no-default-features --lib machine::boot_builtins::tests::artifact_matches_source -- --exact`
//!
//! The artifact contains a source fingerprint, an atom dictionary, module records and WAM
//! instructions. Code locations are relative to the start of this stage. Each new call slot
//! has an artifact-local ID, shared by every directory and instruction that uses it.

use std::collections::VecDeque;
use std::fmt::Debug;
use std::hash::Hash;
use std::path::PathBuf;
use std::rc::Rc;

use fxhash::{FxBuildHasher, FxHasher};
use hashbrown::HashTable;
use indexmap::IndexMap;
use ordered_float::OrderedFloat;

use super::loader::CompilationTarget;
use super::machine_indices::{CodeDir, CodeIndex, IndexPtr, IndexingSpecs};
use super::{Machine, Stream, bootstrapping_compile};
use crate::arena::alloc::Arena;
use crate::arithmetic::ArithmeticTerm;
use crate::atom_table::{Atom, AtomCell, AtomTable};
use crate::forms::*;
use crate::instructions::*;
use crate::parser::ast::{Fixity, Fixnum, OpDeclSpec, OpDesc, RegType};
use crate::parser::dashu::{Integer, Rational};
use crate::types::HeapCellValue;

#[cfg(test)]
use super::machine_indices::IndexPtrTag;
#[cfg(test)]
use crate::offset_table::{CodeIndexOffset, OffsetTable};
#[cfg(test)]
use crate::parser::ast::Literal;
#[cfg(test)]
use crate::types::HeapCellValueTag;
#[cfg(test)]
use indexmap::IndexSet;

const SOURCE: &str = include_str!("../lib/builtins.pl");
const ARTIFACT: &[u8] = include_bytes!("boot_builtins.bin");
const VERSION: u8 = 2;

const HEADER: [u8; 17] = {
    let mut header = [VERSION; 17];
    let mut index = 0;
    while index < 16 {
        header[index + 1] = BOOT_INPUT_FINGERPRINTS[index / 8].to_le_bytes()[index % 8];
        index += 1;
    }
    header
};

pub(super) fn load(wam: &mut Machine, lib_path: PathBuf) {
    if let Some(bytes) = ARTIFACT.strip_prefix(&HEADER) {
        install(wam, lib_path, bytes);
    } else {
        compile_source(wam, lib_path);
    }
}

fn compile_source(wam: &mut Machine, lib_path: PathBuf) {
    bootstrapping_compile(
        Stream::from_static_string(SOURCE, &mut wam.machine_st.arena),
        wam,
        ListingSource::from_file_and_path(atom!("builtins.pl"), lib_path),
    )
    .unwrap();
}

fn install(wam: &mut Machine, lib_path: PathBuf, bytes: &[u8]) {
    let mut reader = Reader {
        arena: &mut wam.machine_st.arena,
        prefix: &wam.indices.code_dir,
        code_base: wam.code.len(),
        bytes,
        atoms: Vec::new(),
        slots: Vec::new(),
    };
    reader.atoms = (0..usize::decode(&mut reader))
        .map(|_| AtomTable::build_with(&wam.machine_st.atom_tbl, reader.str()))
        .collect();

    for _ in 0..usize::decode(&mut reader) {
        let name = Atom::decode(&mut reader);
        let listing_src = if bool::decode(&mut reader) {
            ListingSource::from_file_and_path(atom!("builtins.pl"), lib_path.clone())
        } else {
            ListingSource::DynamicallyGenerated
        };
        let module = Module {
            module_decl: ModuleDecl {
                name,
                exports: Value::decode(&mut reader),
            },
            code_dir: Value::decode(&mut reader),
            op_dir: Value::decode(&mut reader),
            meta_predicates: Value::decode(&mut reader),
            extensible_predicates: Value::decode(&mut reader),
            local_extensible_predicates: Value::decode(&mut reader),
            listing_src,
            indexing_specs: Value::decode(&mut reader),
        };
        wam.indices.modules.insert(name, module);
    }
    let instruction_count = usize::decode(&mut reader);
    wam.code.reserve(instruction_count);
    wam.code
        .extend((0..instruction_count).map(|_| Instruction::decode(&mut reader)));
    assert!(reader.bytes.is_empty());
}

// The only input is the checked-in artifact. Decode the explicitly encoded fields using
// normal constructors so no heap values, table layouts or machine pointers are loaded raw.
pub(crate) trait Value: Sized {
    fn decode(reader: &mut Reader<'_, '_>) -> Self;

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>);
}

pub(crate) struct Reader<'data, 'machine> {
    bytes: &'data [u8],
    arena: &'machine mut Arena,
    prefix: &'machine CodeDir,
    code_base: usize,
    atoms: Vec<Atom>,
    slots: Vec<CodeIndex>,
}

impl<'data> Reader<'data, '_> {
    fn take(&mut self, len: usize) -> &'data [u8] {
        let (value, remaining) = self.bytes.split_at(len);
        self.bytes = remaining;
        value
    }

    fn str(&mut self) -> &'data str {
        let len = usize::decode(self);
        std::str::from_utf8(self.take(len)).unwrap()
    }

    fn code_location(&mut self) -> usize {
        self.code_base + usize::decode(self)
    }
}

#[cfg(test)]
pub(crate) struct Writer<'a> {
    bytes: Vec<u8>,
    arena: &'a Arena,
    code_base: usize,
    atoms: IndexSet<Atom, FxBuildHasher>,
    slots: IndexSet<usize, FxBuildHasher>,
    prefix: fxhash::FxHashMap<usize, PredicateKey>,
}

#[cfg(test)]
impl Writer<'_> {
    fn str(&mut self, value: &str) {
        value.len().encode(self);
        self.bytes.extend_from_slice(value.as_bytes());
    }

    fn code_location(&mut self, location: usize) {
        (location - self.code_base).encode(self);
    }
}

macro_rules! little_endian {
    ($($ty:ty),+ $(,)?) => {$(
        impl Value for $ty {
            fn decode(reader: &mut Reader<'_, '_>) -> Self {
                Self::from_le_bytes(reader.take(size_of::<Self>()).try_into().unwrap())
            }

            #[cfg(test)]
            fn encode(&self, writer: &mut Writer<'_>) {
                writer.bytes.extend_from_slice(&self.to_le_bytes());
            }
        }
    )+};
}

little_endian!(u8, u16, u32, i64, f64);

impl Value for usize {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        u32::decode(reader) as usize
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        u32::try_from(*self).unwrap().encode(writer);
    }
}

impl Value for bool {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => false,
            1 => true,
            _ => panic!("invalid boot boolean"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        u8::from(*self).encode(writer);
    }
}

impl<T: Value> Value for Option<T> {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        bool::decode(reader).then(|| T::decode(reader))
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.is_some().encode(writer);
        if let Some(value) = self {
            value.encode(writer);
        }
    }
}

impl<A: Value, B: Value> Value for (A, B) {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        (A::decode(reader), B::decode(reader))
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.0.encode(writer);
        self.1.encode(writer);
    }
}

macro_rules! sequence {
    ($($collection:ty),+ $(,)?) => {$(
        impl<T: Value> Value for $collection {
            fn decode(reader: &mut Reader<'_, '_>) -> Self {
                (0..usize::decode(reader)).map(|_| T::decode(reader)).collect()
            }

            #[cfg(test)]
            fn encode(&self, writer: &mut Writer<'_>) {
                self.len().encode(writer);
                for value in self {
                    value.encode(writer);
                }
            }
        }
    )+};
}

sequence!(Vec<T>, VecDeque<T>);

impl<K: Value + Eq + Hash, V: Value> Value for IndexMap<K, V, FxBuildHasher> {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        (0..usize::decode(reader))
            .map(|_| Value::decode(reader))
            .collect()
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.len().encode(writer);
        for (key, value) in self {
            key.encode(writer);
            value.encode(writer);
        }
    }
}

impl<T: Value> Value for Rc<T> {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Rc::new(T::decode(reader))
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        (**self).encode(writer);
    }
}

impl Value for String {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        reader.str().to_owned()
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        writer.str(self);
    }
}

impl Value for Atom {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        let index = usize::decode(reader);
        reader.atoms[index]
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        writer.atoms.insert_full(*self).0.encode(writer);
    }
}

impl Value for CodeIndex {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => reader.prefix[&PredicateKey::decode(reader)],
            1 => {
                let id = usize::decode(reader);
                reader.slots[id]
            }
            2 => {
                let ptr = match u8::decode(reader) {
                    0 => IndexPtr::undefined(),
                    1 => IndexPtr::dynamic_undefined(),
                    2 => IndexPtr::index(reader.code_location()),
                    3 => IndexPtr::dynamic_index(reader.code_location()),
                    _ => panic!("invalid boot code location"),
                };
                let slot = CodeIndex::new(ptr, &mut reader.arena.code_index_tbl);
                reader.slots.push(slot);
                slot
            }
            _ => panic!("invalid boot code slot"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        let offset = CodeIndexOffset::from(*self);
        if let Some(key) = writer.prefix.get(&usize::from(offset)).copied() {
            0u8.encode(writer);
            key.encode(writer);
        } else {
            let (id, first) = writer.slots.insert_full(offset.into());
            if first {
                2u8.encode(writer);
                let ptr = writer.arena.code_index_tbl.get_entry(offset);
                match ptr.tag() {
                    IndexPtrTag::Undefined => 0u8.encode(writer),
                    IndexPtrTag::DynamicUndefined => 1u8.encode(writer),
                    IndexPtrTag::Index | IndexPtrTag::DynamicIndex => {
                        let tag = if ptr.tag() == IndexPtrTag::Index {
                            2u8
                        } else {
                            3u8
                        };
                        tag.encode(writer);
                        writer.code_location(ptr.local().unwrap());
                    }
                }
            } else {
                1u8.encode(writer);
                id.encode(writer);
            }
        }
    }
}

macro_rules! tagged {
    ($ty:ty { $($tag:literal => $variant:ident $(($($field:ident),+))?),+ $(,)? }) => {
        impl Value for $ty {
            fn decode(reader: &mut Reader<'_, '_>) -> Self {
                match u8::decode(reader) {
                    $($tag => Self::$variant $(($(tagged!(@decode reader $field)),+))?,)+
                    _ => panic!("invalid boot {} tag", stringify!($ty)),
                }
            }

            #[cfg(test)]
            fn encode(&self, writer: &mut Writer<'_>) {
                match self {
                    $(Self::$variant $(($($field),+))? => {
                        ($tag as u8).encode(writer);
                        $($($field.encode(writer);)+)?
                    })+
                }
            }
        }
    };
    (@decode $reader:ident $field:ident) => { Value::decode($reader) };
}

tagged!(ArithmeticTerm { 0 => Interm(index), 1 => Reg(reg), 2 => Number(value) });
tagged!(RegType { 0 => Perm(reg), 1 => Temp(reg) });
tagged!(Level { 0 => Deep, 1 => Root, 2 => Shallow });
tagged!(Death { 0 => Infinity, 1 => Finite(clock) });
tagged!(NextOrFail { 0 => Next(offset), 1 => Fail(offset) });
tagged!(ExternalIndexingCodePtr { 0 => Static(offset), 1 => Dynamic(offset) });
tagged!(Appended { 0 => A(offset), 1 => Z(offset) });
tagged!(StaticIndexedChoiceInstructionOffset {
    0 => Try(offset), 1 => Retry(offset), 2 => DefaultRetry(offset),
    3 => Trust(offset), 4 => DefaultTrust(offset),
});
tagged!(IndexingLine { 0 => StaticIndexedChoice(table), 1 => DynamicIndexedChoice(table) });
tagged!(ModuleExport { 0 => PredicateKey(key), 1 => OpDecl(decl) });
tagged!(MetaSpec { 0 => Minus, 1 => Plus, 2 => Either, 3 => Colon, 4 => RequiresExpansionWithArgument(arity) });
tagged!(IndexingSpec { 0 => InstOnly, 1 => NoIndexing });
tagged!(Fixity { 0 => Pre, 1 => In, 2 => Post });
tagged!(CompilationTarget { 0 => User, 1 => Module(name) });

impl Value for Number {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => Self::Fixnum(Fixnum::build_with_checked(i64::decode(reader)).unwrap()),
            1 => Self::Float(OrderedFloat(f64::decode(reader))),
            2 => Self::arena_from(reader.str().parse::<Integer>().unwrap(), reader.arena),
            3 => {
                let numerator = reader.str().parse().unwrap();
                let denominator = reader.str().parse().unwrap();
                Self::arena_from(Rational::from_parts(numerator, denominator), reader.arena)
            }
            _ => panic!("invalid boot number"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        match self {
            Self::Fixnum(value) => {
                0u8.encode(writer);
                value.get_num().encode(writer);
            }
            Self::Float(value) => {
                1u8.encode(writer);
                value.0.encode(writer);
            }
            Self::Integer(value) => {
                2u8.encode(writer);
                writer.str(&value.to_string());
            }
            Self::Rational(value) => {
                3u8.encode(writer);
                writer.str(&value.numerator().to_string());
                writer.str(&value.denominator().to_string());
            }
        }
    }
}

impl Value for HeapCellValue {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => atom_as_cell!(Atom::decode(reader), usize::decode(reader)),
            1 => Self::from((Number::decode(reader), &mut *reader.arena)),
            2 => Self::from(CodeIndex::decode(reader)),
            _ => panic!("invalid boot instruction literal"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        read_heap_cell!(*self,
            (HeapCellValueTag::Atom, (name, arity)) => {
                0u8.encode(writer);
                name.encode(writer);
                arity.encode(writer);
            }
            (HeapCellValueTag::CodeIndexOffset, offset) => {
                2u8.encode(writer);
                CodeIndex::from(offset).encode(writer);
            }
            _ => {
                1u8.encode(writer);
                Number::try_from((*self, &writer.arena.f64_tbl)).unwrap().encode(writer);
            }
        );
    }
}

impl Value for IndexingSpecs {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self(Value::decode(reader))
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.0.encode(writer);
    }
}

impl Value for OpDesc {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self::build_with(
            u16::decode(reader),
            OpDeclSpec::try_from(u8::decode(reader)).unwrap(),
        )
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.get_prec().encode(writer);
        u8::from(self.get_spec()).encode(writer);
    }
}

impl Value for OpDecl {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self::new(Value::decode(reader), Value::decode(reader))
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.op_desc.encode(writer);
        self.name.encode(writer);
    }
}

impl Value for IndexingCodePtr {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        let internal = bool::decode(reader);
        let offset = usize::decode(reader);
        if internal {
            Self::internal(offset)
        } else {
            Self::external(offset)
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        (self.tag() == IndexingCodePtrTag::Internal).encode(writer);
        usize::try_from(self.offset()).unwrap().encode(writer);
    }
}

trait IndexKey: Value + Debug + Clone {
    fn hash(&self, arena: &Arena) -> u64;

    #[cfg(test)]
    fn sort_key(&self, arena: &Arena) -> String;
}

impl IndexKey for HeapCellValue {
    fn hash(&self, arena: &Arena) -> u64 {
        self.syntactic_hash(&arena.f64_tbl, FxHasher::default())
    }

    #[cfg(test)]
    fn sort_key(&self, arena: &Arena) -> String {
        match Literal::try_from((*self, &arena.f64_tbl)).unwrap() {
            Literal::Atom(name) => format!("a{}", name.as_str()),
            Literal::Fixnum(value) => format!("f{}", value.get_num()),
            Literal::Integer(value) => format!("i{value}"),
            Literal::Rational(value) => format!("r{value}"),
            Literal::F64(_, value) => format!("d{}", value.to_bits()),
            Literal::CodeIndexOffset(_) => panic!("code slot used as an indexing key"),
        }
    }
}

impl IndexKey for PredicateKey {
    fn hash(&self, arena: &Arena) -> u64 {
        atom_as_cell!(self.0, self.1).syntactic_hash(&arena.f64_tbl, FxHasher::default())
    }

    #[cfg(test)]
    fn sort_key(&self, _arena: &Arena) -> String {
        format!("{}/{}", self.0.as_str(), self.1)
    }
}

impl<K: IndexKey> Value for TermIndexingCodePtr<K> {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => Self::Fail,
            1 => Self::External(K::decode(reader), usize::decode(reader)),
            2 => Self::Internal(K::decode(reader), usize::decode(reader)),
            3 => {
                let len = usize::decode(reader);
                let mut table = HashTable::with_capacity(len);
                for _ in 0..len {
                    let key = K::decode(reader);
                    let ptr = IndexingCodePtr::decode(reader);
                    table.insert_unique(key.hash(reader.arena), (key, ptr), |(key, _)| {
                        key.hash(reader.arena)
                    });
                }
                Self::SwitchOnType(Box::new(table))
            }
            _ => panic!("invalid boot term indexing pointer"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        match self {
            Self::Fail => 0u8.encode(writer),
            Self::External(key, offset) | Self::Internal(key, offset) => {
                let tag = if matches!(self, Self::External(..)) {
                    1u8
                } else {
                    2u8
                };
                tag.encode(writer);
                key.encode(writer);
                offset.encode(writer);
            }
            Self::SwitchOnType(table) => {
                3u8.encode(writer);
                let mut entries: Vec<_> = table.iter().collect();
                entries.sort_by_cached_key(|(key, _)| key.sort_key(writer.arena));
                entries.len().encode(writer);
                for (key, ptr) in entries {
                    key.encode(writer);
                    ptr.encode(writer);
                }
            }
        }
    }
}

impl Value for IndexedChoiceInstructionTable {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        match u8::decode(reader) {
            0 => Self::SwitchOnTerm {
                arg_num: Value::decode(reader),
                constants: Value::decode(reader),
                lists: Value::decode(reader),
                structures: Value::decode(reader),
            },
            1 => Self::OnDemandTerm {
                arg_num: Value::decode(reader),
            },
            2 => Self::DeadIndices {
                arg_num: Value::decode(reader),
                indices: (0..usize::decode(reader))
                    .map(|_| usize::decode(reader))
                    .collect(),
            },
            _ => panic!("invalid boot indexing table"),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        match self {
            Self::SwitchOnTerm {
                arg_num,
                constants,
                lists,
                structures,
            } => {
                0u8.encode(writer);
                arg_num.encode(writer);
                constants.encode(writer);
                lists.encode(writer);
                structures.encode(writer);
            }
            Self::OnDemandTerm { arg_num } => {
                1u8.encode(writer);
                arg_num.encode(writer);
            }
            Self::DeadIndices { arg_num, indices } => {
                2u8.encode(writer);
                arg_num.encode(writer);
                indices.len().encode(writer);
                for offset in indices {
                    offset.encode(writer);
                }
            }
        }
    }
}

impl<I: SecondLevelIndexType> Value for SecondLevelTable<I>
where
    I::ThirdLevelIndex: Value,
{
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self {
            tables: Value::decode(reader),
            offsets: Value::decode(reader),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.tables.encode(writer);
        self.offsets.encode(writer);
    }
}

impl Value for LocalPredicateSkeleton {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self {
            is_discontiguous: Value::decode(reader),
            is_dynamic: Value::decode(reader),
            is_multifile: Value::decode(reader),
            prepend_append_margin: Value::decode(reader),
            clause_indices: (0..usize::decode(reader))
                .map(|_| reader.code_location())
                .collect(),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.is_discontiguous.encode(writer);
        self.is_dynamic.encode(writer);
        self.is_multifile.encode(writer);
        self.prepend_append_margin.encode(writer);
        self.clause_indices.len().encode(writer);
        for &location in &self.clause_indices {
            writer.code_location(location);
        }
    }
}

impl Value for ClauseIndex {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self {
            clause_start: reader.code_location(),
            index_loc: bool::decode(reader).then(|| reader.code_location()),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        writer.code_location(self.clause_start);
        self.index_loc.is_some().encode(writer);
        if let Some(location) = self.index_loc {
            writer.code_location(location);
        }
    }
}

impl Value for PredicateSkeleton {
    fn decode(reader: &mut Reader<'_, '_>) -> Self {
        Self {
            core: Value::decode(reader),
            clause_indices: Value::decode(reader),
        }
    }

    #[cfg(test)]
    fn encode(&self, writer: &mut Writer<'_>) {
        self.core.encode(writer);
        self.clause_indices.encode(writer);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::LeafAnswer;
    use crate::machine::config::{StreamConfig, before_builtins, default_toplevel, finish_boot};

    fn snapshot(wam: &Machine, code_base: usize) -> Vec<u8> {
        let mut writer = Writer {
            bytes: Vec::new(),
            arena: &wam.machine_st.arena,
            code_base,
            atoms: IndexSet::default(),
            slots: IndexSet::default(),
            prefix: wam
                .indices
                .code_dir
                .iter()
                .map(|(&key, &index)| (usize::from(CodeIndexOffset::from(index)), key))
                .collect(),
        };
        wam.indices.modules.len().encode(&mut writer);
        for (&name, module) in &wam.indices.modules {
            assert_eq!(name, module.module_decl.name);
            name.encode(&mut writer);
            let has_listing = match &module.listing_src {
                ListingSource::File(filename, _) => {
                    assert_eq!(*filename, atom!("builtins.pl"));
                    true
                }
                ListingSource::DynamicallyGenerated => false,
                ListingSource::User => panic!("unexpected boot listing source"),
            };
            has_listing.encode(&mut writer);
            module.module_decl.exports.encode(&mut writer);
            module.code_dir.encode(&mut writer);
            module.op_dir.encode(&mut writer);
            module.meta_predicates.encode(&mut writer);
            module.extensible_predicates.encode(&mut writer);
            module.local_extensible_predicates.encode(&mut writer);
            module.indexing_specs.encode(&mut writer);
        }
        let code = &wam.code[code_base..];
        code.len().encode(&mut writer);
        for instruction in code {
            instruction.encode(&mut writer);
        }

        let body = std::mem::take(&mut writer.bytes);
        let atoms = std::mem::take(&mut writer.atoms);
        writer.bytes.extend_from_slice(&HEADER);
        atoms.len().encode(&mut writer);
        for atom in atoms {
            writer.str(&atom.as_str());
        }
        writer.bytes.extend(body);
        writer.bytes
    }

    #[test]
    fn artifact_matches_source() {
        let regenerate = std::env::var_os("WAM_REGENERATE_BUILTINS").is_some();
        if cfg!(feature = "crypto-full") {
            assert!(!regenerate, "regenerate with --no-default-features");
            assert!(!ARTIFACT.starts_with(&HEADER));
            return;
        }
        let (mut wam, lib_path) = before_builtins(StreamConfig::in_memory());
        assert!(wam.indices.modules.is_empty());
        let code_base = wam.code.len();
        let global_clock = wam.machine_st.global_clock;
        let global_state = |wam: &Machine| {
            let indices = &wam.indices;
            format!(
                "{:?}{:?}{:?}{:?}{:?}{:?}{:?}{:?}",
                indices.code_dir,
                indices.extensible_predicates,
                indices.local_extensible_predicates,
                indices.op_dir,
                indices.meta_predicates,
                indices.indexing_specs,
                indices.global_variables,
                indices.goal_expansion_indices
            )
        };
        let before = global_state(&wam);
        let prefix_slots: Vec<_> = wam
            .indices
            .code_dir
            .values()
            .map(|&index| {
                let offset = CodeIndexOffset::from(index);
                (
                    offset,
                    wam.machine_st.arena.code_index_tbl.get_entry(offset),
                )
            })
            .collect();
        compile_source(&mut wam, lib_path);
        assert_eq!(global_clock, wam.machine_st.global_clock);
        assert_eq!(before, global_state(&wam));
        for (offset, value) in prefix_slots {
            assert_eq!(value, wam.machine_st.arena.code_index_tbl.get_entry(offset));
        }
        let expected = snapshot(&wam, code_base);
        if regenerate {
            let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/machine/boot_builtins.bin");
            std::fs::write(path, &expected).unwrap();
        } else {
            assert!(
                expected == ARTIFACT,
                "regenerate the built-ins boot artifact"
            );
        }
    }

    fn boot_with_artifact() -> (Machine, PathBuf, usize) {
        let (mut wam, lib_path) = before_builtins(StreamConfig::in_memory());
        wam.code.push(Instruction::Proceed);
        CodeIndex::default(&mut wam.machine_st.arena.code_index_tbl);
        wam.machine_st.arena.f64_tbl.build_with(OrderedFloat(-42.0));
        let code_base = wam.code.len();
        assert_eq!(
            ARTIFACT.starts_with(&HEADER),
            !cfg!(feature = "crypto-full")
        );
        load(&mut wam, lib_path.clone());
        (wam, lib_path, code_base)
    }

    #[test]
    fn builds_and_mutates_machines_independently() {
        let (mut source, source_path) = before_builtins(StreamConfig::in_memory());
        let source_base = source.code.len();
        compile_source(&mut source, source_path.clone());
        let (cached, cached_path, cached_base) = boot_with_artifact();
        assert!(snapshot(&source, source_base) == snapshot(&cached, cached_base));
        let module = atom!("builtins");
        let key = (atom!("true"), 0);
        let source_slot = source.indices.modules[&module].code_dir[&key];
        let cached_slot = cached.indices.modules[&module].code_dir[&key];
        assert_ne!(
            source_slot_offset(source_slot),
            source_slot_offset(cached_slot)
        );
        for (machine, path) in [(&source, &source_path), (&cached, &cached_path)] {
            assert!(matches!(&machine.indices.modules[&module].listing_src,
                ListingSource::File(name, actual) if *name == atom!("builtins.pl") && actual == path));
        }

        let toplevel = default_toplevel();
        let mut source = finish_boot(source, source_path, toplevel.into());
        let mut cached = finish_boot(cached, cached_path, toplevel.into());
        for query in [
            "true.",
            "call(=, a, a).",
            "X is 2^10 + 3.",
            "catch(throw(reason), reason, true).",
            "findall(X, (X = first ; X = second), Xs).",
            "stream_property(S, alias(user_output)), nonvar(S).",
            "catch(builtins:staggered_if_then(1, true), Error, nonvar(Error)).",
            "catch(atom_length(2, _), error(type_error(atom, 2), _), true).",
        ] {
            let expected = answers(&mut source, query);
            assert_eq!(expected, answers(&mut cached, query), "{query}");
        }

        let initial = ":- module(boot_isolation, [value/1]).\nvalue(before).";
        for machine in [&mut source, &mut cached] {
            machine.load_module_string("boot_isolation.pl", initial);
            assert_eq!(
                answers(machine, "boot_isolation:value(before)."),
                vec![LeafAnswer::True]
            );
        }
        cached.load_module_string(
            "boot_isolation.pl",
            ":- module(boot_isolation, [value/1]).\nvalue(after).",
        );
        assert_eq!(
            answers(&mut cached, "boot_isolation:value(after)."),
            vec![LeafAnswer::True]
        );
        assert_eq!(
            answers(&mut source, "boot_isolation:value(before)."),
            vec![LeafAnswer::True]
        );
        assert_eq!(
            answers(&mut source, "boot_isolation:value(after)."),
            vec![LeafAnswer::False]
        );
    }

    fn source_slot_offset(index: CodeIndex) -> usize {
        CodeIndexOffset::from(index).into()
    }

    fn answers(wam: &mut Machine, query: &str) -> Vec<LeafAnswer> {
        wam.run_query(query).map(Result::unwrap).collect()
    }
}
