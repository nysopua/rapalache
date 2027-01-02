//! Mistakes in `src/engine/division.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: / and % without rounding to 0",
        old: "self.seen.other_rounding.insert(Rounding::ToZero);",
        new: "",
    },
    Mutant {
        name: "Quint: / and % without rounding down",
        old: "if possible(&b_neg) && (!quotient",
        new: "if false && (!quotient",
    },
    Mutant {
        name: "Quint, folded: a division that Apalache computes first rounds like others",
        old: r#"                self.note(Doubt::missing(differ.clone()));
"#,
        new: "",
    },
    Mutant {
        name: "Quint, folded: a violation by a rest that only Apalache has",
        old: r#"                self.note(Doubt::unreal(and([differ.clone(), b_neg.clone()])));
"#,
        new: "",
    },
    Mutant {
        name: "Quint, folded: a quotient of the same keeps its variable",
        old: "(Op::Quotient, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i != 0),",
        new: "(Op::Quotient, [x, _]) => steady(x),",
    },
    Mutant {
        name: "Quint, folded: a product with 0 keeps its variable",
        old: "(Some(i), _) => i != 0 && steady(y)",
        new: "(Some(_), _) => steady(y)",
    },
    Mutant {
        name: "Quint, folded: a product with 0 on the right keeps its variable",
        old: "(_, Some(i)) => i != 0 && steady(x)",
        new: "(_, Some(_)) => steady(x)",
    },
    Mutant {
        name: "Quint, folded: a difference of the same keeps its variable",
        old: "if i != j) || are_apart(f, g, env, consts)",
        new: "if i == j) || are_apart(f, g, env, consts)",
    },
    Mutant {
        name: "Quint, folded: a sum of numbers has a variable",
        old: "[x, y]) => steady(x) || steady(y)",
        new: "[_, _]) => true",
    },
    Mutant {
        name: "Quint, folded: a constant is a variable",
        old: "(!consts.contains_key(n)).then(|| n.clone())",
        new: "Some(n.clone())",
    },
    Mutant {
        name: "Quint, folded: the element of a quantifier is a variable",
        old: "Some(Slot::Cell(..)) => None,\n            None",
        new: "Some(Slot::Cell(..)) => Some(n.clone()),\n            None",
    },
    Mutant {
        name: "Quint, folded: one branch of IF is enough for a variable",
        old: "[_, x, y]) => steady(x) && steady(y)",
        new: "[_, x, y]) => steady(x) || steady(y)",
    },
    Mutant {
        name: "Quint: % with a negative divisor in TLC",
        old: "self.note(Doubt::missing(b_neg.clone()));",
        new: "",
    },
];
