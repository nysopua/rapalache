//! Mistakes in `src/engine/choices.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a merged set forgets its guards",
        old: "m2.push(m.clone());",
        new: "m2.push(t(true)); let _ = m;",
    },
    Mutant {
        name: "a merged set repeats its first cell",
        old: "Some((e, m)) = own.get(i)",
        new: "Some((e, m)) = own.first()",
    },
    Mutant {
        name: "a merged function forgets its guards",
        old: r#"s.3.push(and([g.clone(), m.clone()]));
                    }
                    rest"#,
        new: r#"s.3.push(g.clone());
                    }
                    rest"#,
    },
];
