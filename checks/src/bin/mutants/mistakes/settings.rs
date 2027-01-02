//! Mistakes in `src/settings.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "the invariants of a file of options are dropped",
        old: r#"all.extend(names(k, v)?.iter().map(|n| format!("--{k}={n}")));"#,
        new: r#"_ = names(k, v)?;"#,
    },
    Mutant {
        name: "a filter for transitions is ignored",
        old: r#""search.transitionFilter" | "search.invariantFilter" => {"#,
        new: r#""search.transitionFilter" | "search.invariantFilter" if v.is_empty() => {"#,
    },
    Mutant {
        name: "a key that is there twice in a file of options",
        old: r#"if all.iter().any(|x| x.0 == k) {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "an empty list in a file of options says nothing",
        old: "if json(v)? == J::Array(vec![]) {",
        new: "if false {",
    },
];
