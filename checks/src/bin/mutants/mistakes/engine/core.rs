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
        old: "let (apps, as_fun) = (std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));",
        new: "let (apps, as_fun) = (self.apps.clone(), self.as_fun.clone());",
    },
    Mutant {
        name: "a set in a variable forgets the numbers that were left out",
        old: "self.cut.extend(cut);",
        new: "let _ = cut;",
    },
];
