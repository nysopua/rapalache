//! Mistakes in `src/ir.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "only the first parameter gives the type",
        old: "a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.matches(b, at)) && r.matches(s, at)",
        new: "a.len() == b.len() && a.iter().zip(b).take(1).all(|(a, b)| a.matches(b, at)) && (s.is_known() || r.matches(s, at))",
    },
    Mutant {
        name: "a field that a type names twice counts as two",
        old: "    fs.dedup_by(|a, b| a.0 == b.0);\n",
        new: "",
    },
];
