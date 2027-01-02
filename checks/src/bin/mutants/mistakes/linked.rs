//! Mistakes in `src/linked.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "Quint: two variables with one name only in the main module",
        old: "vec![main]);",
        new: "vec![main]); self.declarations(main).iter().for_each(|d| drop(d[\"protoName\"].as_str().map(|m| seen.insert(m))));",
    },
    Mutant {
        name: "Quint: a constant in the context of its module",
        old: "(&v[1], *parent)",
        new: "(&v[1], c)",
    },
    Mutant {
        name: "Quint: a constant without a value somewhere else",
        old: "Err(Stop::Open(own)) if own == c => (),",
        new: "Err(Stop::Open(_)) => (),",
    },
    Mutant {
        name: "Quint: a variable that the instance has through another module",
        old: "todo.extend(self.declarations(m).iter()",
        new: "todo.extend(self.declarations(m).iter().filter(|_| m == module)",
    },
    Mutant {
        name: "Quint: a variable that a module passes on with export",
        old: r#"self.variables(str_of(d, "protoName"), "export")"#,
        new: r#"self.variables(str_of(d, "protoName"), "none")"#,
    },
    Mutant {
        name: "Quint: a variable that is imported by its name",
        old: r#"all.into_iter().filter(|x| x.0 == one).collect(),"#,
        new: r#"{ let _ = one; Variables::new() }"#,
    },
];
