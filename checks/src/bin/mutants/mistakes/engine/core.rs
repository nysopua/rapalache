//! Mistakes in `src/engine/mod.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: an assert that an invariant does not depend on",
        old: "        self.note(f);\n",
        new: "        let _ = f;\n",
    },
    Mutant {
        name: "a view takes values from before, without what is not specified about them",
        old: "let known = (std::mem::take(&mut self.constants), std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));",
        new: "let known = (self.constants.clone(), self.apps.clone(), self.as_fun.clone());",
    },
];
