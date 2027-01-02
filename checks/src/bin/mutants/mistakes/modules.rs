//! Mistakes in `src/modules.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "quint does not hear of the temporal properties",
        old: "if !opt.temporal.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "stop after a module without an error",
        old: "if stop {",
        new: "if stop || true {",
    },
    Mutant {
        name: "leave out a module that has no such invariant",
        old: r#"e.contains(&format!("[QNT404] Name '{x}' not found"))"#,
        new: r#"e.contains("[QNT404] Name") && !x.is_empty()"#,
    },
    Mutant {
        name: "check the modules of other files",
        old: "&& real(source) == real(file)",
        new: "",
    },
    Mutant {
        name: "a constant hides another mistake",
        old: "if used.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "a module of another file with the name of this one",
        old: "(None, [only]) => Some(only.clone()),",
        new: "(None, [_]) => Some(stem.into()),",
    },
    Mutant {
        name: "a module without the observation is a mistake",
        old: "if let Some(x) = no_observation(&e) {",
        new: "if let Some(x) = no_observation(&e).filter(|_| false) {",
    },
    Mutant {
        name: "the main module has only some of the observations",
        old: "if found || opt.observe.is_empty() {",
        new: "if true {",
    },
    Mutant {
        name: "an observation is not looked for where another one is missing",
        old: "if !no.is_empty() && !yes.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "the inductive invariant instead of the others",
        old: "let (mut m, other) = (ir::read_module(json)?,",
        new: "let (mut m, other) = (ir::read_module(other)?,",
    },
    Mutant {
        name: "Quint: an ASSUME that is not supported",
        old: "if unknown.is_some() =>",
        new: "if false && unknown.is_some() =>",
    },
];
