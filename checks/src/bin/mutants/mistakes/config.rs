//! Mistakes in `src/config.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "a configuration file with a v of [][Next]_v that is too small",
        old: r#"!same.contains(*x)"#,
        new: r#"false && !same.contains(*x)"#,
    },
    Mutant {
        name: "the fairness in a configuration file is ignored",
        old: r#"fair = true;"#,
        new: r#"fair = false;"#,
    },
    Mutant {
        name: "a definition of the configuration file is ignored",
        old: r#"m.defs[i] = Rc::new(Def { body: e, recursive: false, ..(*m.defs[i]).clone() });"#,
        new: r#"let _ = (e, i);"#,
    },
    Mutant {
        name: "the constants of the configuration file are ignored",
        old: r#"values.extend(definitions);"#,
        new: r#"values = definitions;"#,
    },
    Mutant {
        name: "a configuration file replaces CInit",
        old: r#"values.insert(0, d.body.clone());"#,
        new: r#""#,
    },
    Mutant {
        name: "the deadlock of the configuration file is turned around",
        old: r#"r.deadlock.replace(w == "TRUE")"#,
        new: r#"r.deadlock.replace(w != "TRUE")"#,
    },
    Mutant {
        name: "only the first invariant of the configuration file",
        old: r#""INVARIANT" | "INVARIANTS" => r.inv.extend(p.names(&key)?),"#,
        new: r#""INVARIANT" | "INVARIANTS" => r.inv.extend(p.names(&key)?.into_iter().take(1)),"#,
    },
    Mutant {
        name: "OVERRIDE_N is a definition like any other",
        old: "Some(i) => m.defs[i] = new,",
        new: "Some(_) => (),",
    },
    Mutant {
        name: "OVERRIDE_N has a type that does not fit where N is used",
        old: "places.iter().all(|ty| d.ty.result().fits(ty.result()))",
        new: "places.is_empty() || true",
    },
    Mutant {
        name: "OVERRIDE_N needs the same type as the places that use N",
        old: "places.iter().all(|ty| d.ty.result().fits(ty.result()))",
        new: "places.iter().all(|ty| d.ty.result() == ty.result())",
    },
];
