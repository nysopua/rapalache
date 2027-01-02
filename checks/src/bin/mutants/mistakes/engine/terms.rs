//! Mistakes in `src/engine/terms.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a vague part is ignored if another part is open",
        old: r#"or([if conj { b.clone() } else { not(b) }, v.clone()])"#,
        new: r#"and([if conj { b.clone() } else { not(b) }, not(v)])"#,
    },
    Mutant {
        name: "a disjunction is vague like a conjunction",
        old: r#"or([if conj { b.clone() } else { not(b) }, v.clone()])"#,
        new: r#"{ let _ = conj; or([b.clone(), v.clone()]) }"#,
    },
];
