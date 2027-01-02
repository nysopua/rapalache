//! Mistakes in `src/prep.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "all cases of --cinit share the definitions",
        old: r#"K::Op(o, a) if &**o == "constant" => self.prime_names(&a[0], names),"#,
        new: "",
    },
    Mutant {
        name: "an orKeep or mustChange inside of another one is not known",
        old: "without_brackets(&self.go(&a[0], env)?)",
        new: "self.go(&a[0], env)?",
    },
    Mutant {
        name: "orKeep is the same as mustChange",
        old: "let e = if &**o == KEEP_OR {",
        new: "let e = if false {",
    },
    Mutant {
        name: "ENABLED is only refused where its value is needed",
        old: "\"ENABLED\" => unsupported",
        new: "\"ENABLED!\" => unsupported",
    },
    Mutant {
        name: "Quint: orKeep of any value",
        old: "} else if self.module.quint {",
        new: "} else if false {",
    },
    Mutant {
        name: "Quint: orKeep of a set of variables",
        old: "&**o == \"SET_ENUM\" && a.len() == 1",
        new: "&**o == \"SET_ENUM\" && !a.is_empty()",
    },
    Mutant {
        name: "Quint: an assert in an argument",
        old: "let first = self.may_assert(&a);",
        new: "let first = false && self.may_assert(&a);",
    },
    Mutant {
        name: "Quint: an assert in the value of a match",
        old: "let first = d.name.starts_with(MATCHED) && self.may_assert(&v);",
        new: "let first = false;",
    },
    Mutant {
        name: "an operator keeps its type variables",
        old: "d.instance(ty).unwrap_or_else(|| d.clone())",
        new: "{ let _ = ty; d.clone() }",
    },
    Mutant {
        name: "a constant is the same for all types",
        old: "self.constant.insert((d.name.clone(), d.ty.clone()), e.clone())",
        new: "self.constant.insert((d.name.clone(), d.ty.clone()), e.clone()); self.constant.insert((d.name.clone(), Ty::Oper(vec![], Rc::new(Ty::Str))), e.clone())",
    },
    Mutant {
        name: "Gen can be inside of any expression",
        old: r#"self.named_gen(&e)?;"#,
        new: r#""#,
    },
    Mutant {
        name: "an argument with Gen has one value",
        old: r#"if has_gen(&a) {"#,
        new: r#"if false {"#,
    },
    Mutant {
        name: "a Boolean LET with Gen has one value",
        old: r#"v.ty == Ty::Bool && has_gen(&v)"#,
        new: r#"false"#,
    },
    Mutant {
        name: "Gen can be in the condition of IF",
        old: r#"[c, x, y]) if !has_gen(c)"#,
        new: r#"[_, x, y])"#,
    },
    Mutant {
        name: "Gen can be inside of a LET definition",
        old: r#"!has_gen(&d.body) || is_gen(&d.body)"#,
        new: r#"true"#,
    },
    Mutant {
        name: "a trace invariant reads the variables of the last state",
        old: r#"has_prime(&body) || self.mentions_state(&body)"#,
        new: r#"has_prime(&body)"#,
    },
    Mutant {
        name: "a definition can be used with any type",
        old: "if !unreadable && !d.ty.result().fits(ty.result()) {",
        new: "if false {",
    },
    Mutant {
        name: "a definition can only be used with the same type",
        old: "if !unreadable && !d.ty.result().fits(ty.result()) {",
        new: "if !unreadable && d.ty.result() != ty.result() {",
    },
];
