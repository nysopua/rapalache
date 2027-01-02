//! Mistakes in `src/temporal.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "an assert in the other part of a temporal if",
        old: "N::Fixed(_) | N::Copy(_) => vec![b(false); last + 1],",
        new: "N::Fixed(_) => vec![b(false); last + 1], N::Copy(n) => n.fails(last),",
    },
    Mutant {
        name: "an assert after a forall, which only one element decides",
        old: "if asserts { e.watch(|e| e.holds(body, env, !neg, true))?.maybe() }",
        new: "if asserts { not(&holds.surely()) }",
    },
    Mutant {
        name: "an assert after a part of a temporal property that decides the result",
        old: "before[i] = and([before[i].clone(), go_on]);",
        new: "let _ = go_on;",
    },
    Mutant {
        name: "the state where a loop starts does not come again",
        old: r#"            inside = or([inside.clone(), l.clone()]);
            inside.clone()"#,
        new: r#"            let before = inside.clone();
            inside = or([inside.clone(), l.clone()]);
            before"#,
    },
    Mutant {
        name: "a loop only counts its last state",
        old: "let again = or(x.iter().map(|x| and([inside.next().unwrap(), x.clone()])).collect::<Vec<_>>());",
        new: "let _ = &mut inside; let again = Bool::from_bool(false);",
    },
    Mutant {
        name: "always is true if it was so far",
        old: "N::Always(_) => vec![Bool::from_bool(false); last + 1],",
        new: "N::Always(n) => until_end(n.before(last, w), Bool::from_bool(true), |a, b| and([a, b])),",
    },
    Mutant {
        name: "a step after the last state violates the property",
        old: "chain(step.then(|| Bool::from_bool(false))).collect(),",
        new: "chain(step.then(|| Bool::from_bool(true))).collect(),",
    },
    Mutant {
        name: "a missing step after the last state counts as decided without a loop",
        old: "chain(step.then(|| b(later))).collect(),",
        new: "chain(step.then(|| b(false))).collect(),",
    },
    Mutant {
        name: "a missing step after the last state leaves each always open",
        old: "chain(step.then(|| b(later))).collect(),",
        new: "chain(step.then(|| b(true))).collect(),",
    },
    Mutant {
        name: "a condition about a step is allowed everywhere",
        old: "if has_prime(&body) {",
        new: "if false {",
    },
    Mutant {
        name: "mustChange is allowed inside of always",
        old: "always(part(x, Bracket::KeepOr)?)",
        new: "always(part(x, if bracket(x, Bracket::MustChange).is_some() { Bracket::MustChange } else { Bracket::KeepOr })?)",
    },
    Mutant {
        name: "orKeep is allowed inside of eventually",
        old: "eventually(part(x, Bracket::MustChange)?)",
        new: "eventually(part(x, if bracket(x, Bracket::KeepOr).is_some() { Bracket::KeepOr } else { Bracket::MustChange })?)",
    },
    Mutant {
        name: "a loop is not used if eventually is inside of eventually",
        old: "self.needs_loop() || self.negation.has(false, &|n, inside| inside && matches!(n, N::Eventually(_)))",
        new: "self.needs_loop()",
    },
    Mutant {
        name: "leads to is about the first state only",
        old: "always(one(go(x, true)?, eventually(go(y, false)?)))",
        new: "one(go(x, true)?, eventually(go(y, false)?))",
    },
    Mutant {
        name: "a temporal quantifier ignores which elements are in the set",
        old: "N::And(vec![N::Fixed(g), body])",
        new: "{ let _ = g; body }",
    },
    Mutant {
        name: "a violation of a temporal property counts even if a range is cut off",
        old: "sure: holds.really()",
        new: "sure: holds.peek().clone()",
    },
    Mutant {
        name: "a temporal property is never vague",
        old: "or([holds.maybe(), fails.clone()])",
        new: "or([holds.peek().clone(), fails.clone()])",
    },
    Mutant {
        name: "a temporal quantifier goes over a set that is not specified",
        old: "if !doubt.is_none() {",
        new: "let _ = doubt; if false {",
    },
    Mutant {
        name: "different temporal formulas are equal",
        old: "let differ = (o == Op::Ne) != neg;\n            let pair",
        new: "let differ = neg;\n            let pair",
    },
    Mutant {
        name: "an IF with temporal branches needs its condition",
        old: "F::Copy(Box::new(F::And(vec![go(x, false)?, go(y, false)?]))),",
        new: "",
    },
    Mutant {
        name: "an eventually is taken as decided without a loop",
        old: "N::Always(n) => until_end(n.pending(last, true), b(true), |a, b| and([a, b])),",
        new: "N::Always(n) => until_end(n.pending(last, true), b(false), |a, b| and([a, b])),",
    },
    Mutant {
        name: "an always inside of an eventually counts as shown",
        old: "N::Eventually(n) if later && !n.constant() => vec![b(true); last + 1],",
        new: "N::Eventually(n) if later && false => { let _ = n; vec![b(true); last + 1] }",
    },
    Mutant {
        name: "a condition without variables is not known to stay false",
        old: "N::Always(n) if n.constant() => n.before(last, w),",
        new: "N::Always(n) if n.constant() && false => n.before(last, w),",
    },
    Mutant {
        name: "Quint: an assert that a temporal property does not depend on",
        old: "e.fails(body, env)?.maybe()",
        new: "Bool::from_bool(false)",
    },
];
