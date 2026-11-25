//! Installs hand-built WAM code under a predicate key (MeTTa spike).

use crate::atom_table::{Atom, AtomTable};
use crate::forms::Level;
use crate::instructions::Instruction;
use crate::machine::Machine;
use crate::machine::machine_indices::{CodeIndex, IndexPtr};
use crate::parser::ast::{Fixnum, Literal};

impl Machine {
    /// Installs the unit fact `name(value).` as hand-built WAM code.
    ///
    /// The code is `get_constant value, A1; proceed`, appended to the
    /// machine's code area and registered in the user code directory.
    pub fn install_unit_fact(&mut self, name: &str, value: i32) {
        let atom = AtomTable::build_with(&self.machine_st.atom_tbl, name);
        let code = [
            Instruction::GetConstant(
                Level::Shallow,
                Literal::Fixnum(Fixnum::build_with(value)).into(),
                temp_v!(1),
            ),
            Instruction::Proceed,
        ];
        self.install_code(atom, 1, &code);
    }

    fn install_code(&mut self, name: Atom, arity: usize, code: &[Instruction]) {
        let offset = self.code.len();
        self.code.extend_from_slice(code);
        let tbl = &mut self.machine_st.arena.code_index_tbl;
        let idx = CodeIndex::new(IndexPtr::index(offset), tbl);
        self.indices.code_dir.insert((name, arity), idx);
    }
}
