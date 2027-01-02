//! Mistakes in `src/quint.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: nondet for a parameter that is a condition",
        old: "self.has(x, names) && self.is_step(o, i, names)",
        new: "true",
    },
    Mutant {
        name: "Quint: nondet in a definition that is a value",
        old: "_ => self.value(&d[\"expr\"], &self.top),",
        new: "_ => Ok(()),",
    },
    Mutant {
        name: "Quint: nondet in a local value",
        old: "else { self.value(&d[\"expr\"], names)? };\n                self.check",
        new: ";\n                self.check",
    },
    Mutant {
        name: "Quint: an action with a nondet as a value",
        old: "Some(\"name\") => names.steps.contains(j[\"name\"].as_str().unwrap_or(\"\")),",
        new: "",
    },
    Mutant {
        name: "Quint: an action with parameters and a nondet as a value",
        old: "names.steps.contains(j[\"opcode\"].as_str().unwrap_or(\"\")) || ",
        new: "",
    },
    Mutant {
        name: "Quint: nondet in a condition of an action",
        old: "(\"app\", \"ite\" | \"matchVariant\") => {\n                self.value(&args(j)[0], names)?;",
        new: "(\"app\", \"ite\" | \"matchVariant\") => {",
    },
    Mutant {
        name: "Quint: nondet inside of another operator in an action",
        old: "else { self.value(x, names)? };\n                }",
        new: "\n                }",
    },
    Mutant {
        name: "Quint: nondet in a temporal property",
        old: "Some(\"temporal\") => self.property(&d[\"expr\"], &Names::default()),",
        new: "Some(\"temporal\") => Ok(()),",
    },
    Mutant {
        name: "Quint: nondet for a parameter of a local action that is a condition",
        old: "self.check(&d[\"expr\"][\"expr\"], &names).is_ok()",
        new: "self.defs.get(action).is_none() || self.check(&d[\"expr\"][\"expr\"], &names).is_ok()",
    },
    Mutant {
        name: "Quint: a local action of another definition",
        old: "Some(None) => return false,",
        new: "Some(None) => return true,",
    },
];
