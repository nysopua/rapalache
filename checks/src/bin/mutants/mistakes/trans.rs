//! Mistakes in `src/trans.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "an implication forgets one case",
        old: "alternatives(vec![not(&a[0]), and(a.clone())])",
        new: "alternatives(vec![a[1].clone()])",
    },
    Mutant {
        name: "a step is possible even if there is no next value to choose",
        old: "if nonempty(s) && !mentions(",
        new: "if !mentions(",
    },
    Mutant {
        name: "a union has an element even if all its parts are empty",
        old: "Op::Union => a.iter().any(nonempty),",
        new: "Op::Union => true,",
    },
    Mutant {
        name: "there is a function even if it has no value to take",
        old: "Op::FunSet => nonempty(&a[1]),",
        new: "Op::FunSet => true,",
    },
    Mutant {
        name: "{} has an element",
        old: "Op::Set => !a.is_empty(),",
        new: "Op::Set => true,",
    },
    Mutant {
        name: "a..b has an element even if b is less than a",
        old: "(Ok(a), Ok(b)) if a <= b)",
        new: "(Ok(a), Ok(b)) if a - 9 <= b)",
    },
    Mutant {
        name: "a step is possible whatever its conditions say",
        old: "T::Cond(e) => and(vec![name_next(e), then(&[])]),",
        new: "T::Cond(_) => then(&[]),",
    },
    Mutant {
        name: "only the first transition counts for whether a step is possible",
        old: "ts.iter().map(|t| possible_then(&[t])).collect()",
        new: "ts.iter().take(1).map(|t| possible_then(&[t])).collect()",
    },
    Mutant {
        name: "the value from a large set does not matter for whether a step is possible",
        old: "if nonempty(s) && !mentions(&body, &HashSet::from([x.clone()])) {",
        new: "if nonempty(s) {",
    },
    Mutant {
        name: "no guess for an action CASE with arms that overlap, for an observation",
        old: "and(vec![p[0].clone(), one_arm(a), p[1].clone()])",
        new: "and(p.to_vec())",
    },
];
