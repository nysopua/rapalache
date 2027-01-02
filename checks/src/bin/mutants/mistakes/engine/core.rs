//! Mistakes in `src/engine/mod.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: an assert that an invariant does not depend on",
        old: "self.note(Doubt::missing(fails.maybe()));",
        new: "let _ = fails;",
    },
    Mutant {
        name: "Quint: an assert that only may fail, and that an invariant does not depend on",
        old: "self.note(Doubt::missing(fails.maybe()));",
        new: "self.note(Doubt::missing(fails.peek().clone()));",
    },
];
