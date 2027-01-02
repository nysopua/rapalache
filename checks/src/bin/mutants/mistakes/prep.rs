//! Mistakes in `src/prep.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "all cases of --cinit share the definitions",
        old: r#"K::Constant(x) => self.prime_names(x, names),"#,
        new: "K::Constant(_) => e.clone(),",
    },
    Mutant {
        name: "an orKeep or mustChange inside of another one is not known",
        old: "without_brackets(&self.go(act, env)?)",
        new: "self.go(act, env)?",
    },
    Mutant {
        name: "orKeep is the same as mustChange",
        old: "Bracket::KeepOr => op(Ty::Bool, Op::Or, vec![act, same]),",
        new: "Bracket::KeepOr => op(Ty::Bool, Op::And, vec![act, op(Ty::Bool, Op::Not, vec![same])]),",
    },
    Mutant {
        name: "ENABLED is only refused where its value is needed",
        old: "(Form::Enabled, _) => return unsupported(",
        new: "(Form::Enabled, _) => return Ok(op(Ty::Bool, Op::Unknown, vec![mk(Ty::Str, K::Str(\"ENABLED\".into()))])),\n            (Form::Unreadable, _) => return unsupported(",
    },
    Mutant {
        name: "Quint: orKeep of any value",
        old: "} else if self.module.quint {",
        new: "} else if false {",
    },
    Mutant {
        name: "Quint: orKeep of a set of variables",
        old: "K::Op(Op::Set, a) if a.len() == 1",
        new: "K::Op(Op::Set, a) if !a.is_empty()",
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
        old: "if d.unreadable().is_none() && !d.ty.result().fits(ty.result()) {",
        new: "if false {",
    },
    Mutant {
        name: "a definition can only be used with the same type",
        old: "if d.unreadable().is_none() && !d.ty.result().fits(ty.result()) {",
        new: "if d.unreadable().is_none() && d.ty.result() != ty.result() {",
    },
];
