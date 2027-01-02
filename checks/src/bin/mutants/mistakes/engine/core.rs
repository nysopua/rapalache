//! Mistakes in `src/engine/mod.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: an assert that an invariant does not depend on",
        old: "self.note(Doubt::missing(f));",
        new: "let _ = f;",
    },
];
