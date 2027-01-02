//! Mistakes in `src/main.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "only the first module counts",
        old: "codes.contains(c)",
        new: "codes.first() == Some(c)",
    },
    Mutant {
        name: "an observation has to be in all modules",
        old: "&[0, 255, 75, 124, NOT_REACHED]",
        new: "&[NOT_REACHED, 255, 75, 124, 0]",
    },
    Mutant {
        name: "an observation that no module has is not reached",
        old: "if worst == NOT_REACHED && !nowhere.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "the invariants of the configuration file are ignored",
        old: r#"opt.inv = c.inv;"#,
        new: r#"let _ = c.inv;"#,
    },
    Mutant {
        name: "the properties of the configuration file are ignored",
        old: r#"opt.temporal = c.temporal;"#,
        new: r#"let _ = c.temporal;"#,
    },
    Mutant {
        name: "a file of options replaces the command line",
        old: r#"all.retain(|a| !args.iter().any(|b| key(a) == key(b)) && !(observe && ["--inv", "--temporal"].contains(&key(a))));"#,
        new: r#"let args: Vec<String> = args.into_iter().filter(|b| !all.iter().any(|a| key(a) == key(b))).collect();"#,
    },
    Mutant {
        name: "the file of options in this directory is not read",
        old: r#"file.or_else(settings::default_file)"#,
        new: r#"file"#,
    },
    Mutant {
        name: "a configuration file of TLC replaces --no-deadlock=false",
        old: "if !before.deadlock {",
        new: "if !before.deadlock || c.deadlock == Some(false) {",
    },
    Mutant {
        name: "the second file of options is dropped",
        old: r#"key(a) == "--config-file").count() > 1"#,
        new: r#"key(a) == "--config-file").count() > 2"#,
    },
];
