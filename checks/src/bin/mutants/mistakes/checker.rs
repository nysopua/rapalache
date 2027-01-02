//! Mistakes in `src/checker.rs`

use crate::mistakes::Mutant;

#[rustfmt::skip]
pub const ALL: &[Mutant] = &[
    Mutant {
        name: "invariants are checked only at the start",
        old: "cur.get(v) == next.get(v)",
        new: "{ let _ = (v, next); true }",
    },
    Mutant {
        name: "the next state forgets the condition",
        old: "and([o.clone(), x.cond.clone()])",
        new: "o.clone()",
    },
    Mutant {
        name: "a violation counts even if a range is cut off",
        old: "bad.really(), self.real()]), Some(next))",
        new: "bad.peek().clone(), self.real()]), Some(next))",
    },
    Mutant {
        name: "a deadlock is certain even if the states are vague",
        old: r#"Ok(Outcome::Deadlock(_)) | Err(_) => self.vague_states.take(),"#,
        new: r#"Ok(Outcome::Deadlock(_)) | Err(_) => None,"#,
    },
    Mutant {
        name: "a next value from a vague set is certain",
        old: "&bind_vague(env, x, Vague::new(c, doubt))",
        new: "&{ let _ = doubt; bind(env, x, c) }",
    },
    Mutant {
        name: "vague states are forgotten",
        old: r#"self.vague_states.take().or(self.vague_inv.take())"#,
        new: r#"self.vague_inv.take()"#,
    },
    Mutant {
        name: "a loop between different states",
        old: "same.push(or([not(l), q]));",
        new: "let _ = (l, q);",
    },
    Mutant {
        name: "only the last temporal property counts",
        old: "for p in &mut props {",
        new: "for p in props.iter_mut().rev().take(1) {",
    },
    Mutant {
        name: "a violation of a temporal property counts even if a step needs a range that is cut off",
        old: "let whole = self.real();",
        new: "let whole = Bool::from_bool(true);",
    },
    Mutant {
        name: "a loop that needs a value that TLA+ does not specify",
        old: "Query::Yes(_) if self.e.settings.strict || !self.e.seen.guessed => (),",
        new: "Query::Yes(_) => (),",
    },
    Mutant {
        name: "an assert in a transition that only may fail, next to a part that decides the result",
        old: "m.vague.push(f.doubt().is_missing().clone());",
        new: "",
    },
    Mutant {
        name: "a loop that needs one arm of a CASE is not there",
        old: "r.e.settings.first_arm = !props.is_empty();",
        new: "",
    },
    Mutant {
        name: "no word about a missing loop",
        old: "Query::No => return Ok(self.find_open(&props)?.unwrap_or(Outcome::NoError)),",
        new: "Query::No => (),",
    },
    Mutant {
        name: "no word about a missing loop if all executions end",
        old: "return Ok(self.find_open(&props)?.unwrap_or(Outcome::TooShort(step - 1)));",
        new: "return Ok(Outcome::TooShort(step - 1));",
    },
    Mutant {
        name: "an execution that ends before the others is forgotten",
        old: "if !ends && !r.way_back {",
        new: "if false {",
    },
    Mutant {
        name: "an execution that ends before the others is forgotten if a step has an assert",
        old: "let possible = self.ends.then(",
        new: "let possible = (self.ends && !next.iter().any(T::has_assert)).then(",
    },
    Mutant {
        name: "an execution counts as ended although it may go on",
        old: "self.ask(&and([open, end]), None)",
        new: "{ let _ = end; self.ask(&open, None) }",
    },
    Mutant {
        name: "only the first property counts without a loop",
        old: "for p in props.iter().filter(|p| p.needs_loop()) {",
        new: "for p in props.iter().filter(|p| p.needs_loop()).take(1) {",
    },
    Mutant {
        name: "an observation is an invariant",
        old: r#"e = op(Ty::Bool, Op::Not, vec![e]);"#,
        new: "",
    },
    Mutant {
        name: "a deadlock in the search for an observation",
        old: "if !self.opt.deadlock || observe {",
        new: "if !self.opt.deadlock {",
    },
    Mutant {
        name: "an observation without a first state",
        old: "return if self.opt.deadlock || observe {",
        new: "return if self.opt.deadlock && !observe {",
    },
    Mutant {
        name: "the name of another observation",
        old: "Outcome::Observed(*t, i)",
        new: "Outcome::Observed(*t, i * 0)",
    },
    Mutant {
        name: "an observation with a value that is not specified",
        old: "check_once(m, opt, false, true, false)",
        new: "check_once(m, opt, false, false, false)",
    },
    Mutant {
        name: "an observation after a step that is not specified",
        old: "if self.e.settings.strict { Vague::new(b.surely(), Doubt::none()) } else { b }",
        new: "if self.e.settings.strict { Vague::new(b.peek().clone(), Doubt::none()) } else { b }",
    },
    Mutant {
        name: "an inductive invariant need not hold at the start",
        old: r#"Outcome::Violation(t, _) => return Ok(Outcome::Violation(t, "the inductive invariant does not hold at the start".into())),"#,
        new: "Outcome::Violation(..) => (),",
    },
    Mutant {
        name: "an inductive invariant without a first state",
        old: "length: 0, deadlock: true,",
        new: "length: 0,",
    },
    Mutant {
        name: "only the first step has to keep the inductive invariant",
        old: "Options { init: name.to_string(), ..base }",
        new: "base",
    },
    Mutant {
        name: "no step has to keep the inductive invariant",
        old: "length: 1, ..start.clone()",
        new: "length: 0, ..start.clone()",
    },
    Mutant {
        name: "an inductive invariant with primes",
        old: r#"if has_prime(&body) {
        return input"#,
        new: r#"if false {
        return input"#,
    },
    Mutant {
        name: "the inductive invariant need not imply the others",
        old: "if !opt.inv.is_empty() {",
        new: "if false {",
    },
    Mutant {
        name: "action invariants do not follow from the inductive one",
        old: "length: action as usize",
        new: "length: { let _ = action; 0 }",
    },
    Mutant {
        name: "Quint: an assert is only a condition",
        old: ".failed.push(f.really());",
        new: ".failed.push(Bool::from_bool(false)); let _ = f;",
    },
    Mutant {
        name: "Quint: an assert after a condition that is false",
        old: "m.only_if(before, &r, &real);",
        new: "let _ = (m, before);",
    },
    Mutant {
        name: "Quint: an assert for an element that is not in the set",
        old: "m.only_if(before, &[g.clone()], &[real]);",
        new: "let _ = (m, before, real);",
    },
    Mutant {
        name: "Quint: an assert that fails during the search for an observation",
        old: r#"self.vague_states.get_or_insert(format!("step {step}, where {ASSERT_FAILS}"));"#,
        new: "",
    },
    Mutant {
        name: "Quint: / and % only as in Apalache",
        old: "others.contains(&x.0)",
        new: "others.contains(&x.0) && false",
    },
    Mutant {
        name: "Quint: an observation for one way to round",
        old: "(Ok(Outcome::Observed(_, i)), Outcome::Observed(_, j)) if i == *j => (),",
        new: "(Ok(_), Outcome::Observed(..)) => (),",
    },
    Mutant {
        name: "Quint: a deadlock for one way to round",
        old: "(Ok(r @ (Outcome::Deadlock(_) | Outcome::Unknown(_))), _) => {",
        new: "(Ok(Outcome::Deadlock(_)), _) => (), (Ok(r @ (Outcome::Deadlock(_) | Outcome::Unknown(_))), _) => {",
    },
    Mutant {
        name: "Quint: an ASSUME for one way to round",
        old: "(Err(Error::Input(e)), _) => return input(format!(\"{e}\\nThis",
        new: "(Err(Error::Input(_)), _) => (), (Err(Error::Input(e)), _) => return input(format!(\"{e}\\nThis",
    },
    Mutant {
        name: "Quint: another observation for each way to round",
        old: "if i == *j => (),",
        new: "if i == *j || true => (),",
    },
    Mutant {
        name: "Quint: an assert in a value before a condition that is false",
        old: "self.note_states(Doubt::missing(or(m.vague)),",
        new: "self.note_states(Doubt::none(),",
    },
    Mutant {
        name: "Quint: an assert in an inductive invariant at the start",
        old: "self.e.settings.trust = step == 0 && self.opt.inductive.as_ref() == Some(&self.opt.init);",
        new: "self.e.settings.trust = false;",
    },
    Mutant {
        name: "Quint: an assert that only fails for elements that are missing",
        old: ".failed.push(f.really());",
        new: ".failed.push(f.peek().clone());",
    },
    Mutant {
        name: "Quint: a constant with an assert in an inductive invariant",
        old: "self.e.forget_constants();",
        new: "",
    },
    Mutant {
        name: "Quint: an assert in a next value",
        old: r#"self.mistake(|e| e.fails(x, env))?;
                let (c, doubt) = self.part(|e| e.eval(x"#,
        new: r#"let (c, doubt) = self.part(|e| e.eval(x"#,
    },
    Mutant {
        name: "Quint: an assert in the set of a next value",
        old: r#"self.mistake(|e| e.fails(s, env))?;
                let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                self.e.at.next"#,
        new: r#"let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                self.e.at.next"#,
    },
    Mutant {
        name: "Quint: an assert in the set of a nondet",
        old: r#"self.mistake(|e| e.fails(s, env))?;
                let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                if"#,
        new: r#"let (c, doubt) = self.part(|e| e.pick(s, env))?;
                let Some((c, g)) = c else { return Ok(Bool::from_bool(false)) };
                if"#,
    },
    Mutant {
        name: "Quint: an assert in the value of a match of actions",
        old: "self.mistake(|e| e.fails_first(ds, &env))?;",
        new: "",
    },
    Mutant {
        name: "Quint: an observation after an assert that fails",
        old: "Vague::new(and([c, not(&failed)]), doubt)",
        new: "Vague::new(c, doubt)",
    },
    Mutant {
        name: "a history without the last state",
        old: r#"let states: Vec<&State> = self.path.iter().chain([next]).collect();"#,
        new: r#"let states: Vec<&State> = self.path.iter().chain((step == 0).then_some(next)).collect();"#,
    },
    Mutant {
        name: "a history from the end to the start",
        old: r#"let states: Vec<&State> = self.path.iter().chain([next]).collect();"#,
        new: r#"let states: Vec<&State> = [next].into_iter().chain(self.path.iter().rev()).collect();"#,
    },
    Mutant {
        name: "a trace invariant is only checked at the start",
        old: r#"inv.trace.is_none() && inv.vars"#,
        new: r#"inv.vars"#,
    },
    Mutant {
        name: "a trace invariant can have records of other types",
        old: r#"types.get(*v).is_none_or(|u| u == t)"#,
        new: r#"{ let _ = (types, t); true }"#,
    },
    Mutant {
        name: "several violations, then no error",
        old: "if found.is_empty() {",
        new: "if found.is_empty() || matches!(rest, Ok((Outcome::NoError | Outcome::TooShort(_), _))) {",
    },
    Mutant {
        name: "no word about errors after those that are found, which a value that is not specified can hide",
        old: "Err(e) => Some(e.to_string()),\n        // A deadlock",
        new: "Err(_) => None,\n        // A deadlock",
    },
    Mutant {
        name: "no word about errors after one that is not about an invariant",
        old: "(found.len() < opt.max_error).then(",
        new: "false.then(",
    },
    Mutant {
        name: "an assert that an assume does not depend on",
        old: "let b = self.e.watch(|e| e.judge(a, &None, false))?;",
        new: "let b = self.e.watch(|e| e.holds(a, &None, false, true))?;",
    },
    Mutant {
        name: "an observation after an assert that only may fail",
        old: "m.vague.iter().filter(|_| self.e.settings.strict)",
        new: "m.vague.iter().filter(|_| false)",
    },
    Mutant {
        name: "an assert in a part of a temporal property that another part decides",
        old: "Ok(self.note(&p.fails(last), false,",
        new: "Ok(self.note(&Bool::from_bool(false), false,",
    },
    Mutant {
        name: "the same violation is found again",
        old: r#"Ok(and(seen.into_iter().map(|x| not(&and(x)))))"#,
        new: r#"let _ = seen; Ok(and([]))"#,
    },
    Mutant {
        name: "two violations differ only if all states differ",
        old: r#"Ok(and(seen.into_iter().map(|x| not(&and(x)))))"#,
        new: r#"Ok(and(seen.into_iter().map(|x| not(&or(x)))))"#,
    },
    Mutant {
        name: "one violation too many",
        old: r#"self.found.len() + 1 < self.opt.max_error"#,
        new: r#"self.found.len() < self.opt.max_error"#,
    },
    Mutant {
        name: "several violations: the view can have any value",
        old: "doubt.is_missing().clone()]), None)",
        new: "{ let _ = doubt; Bool::from_bool(false) }]), None)",
    },
    Mutant {
        name: "simulate always takes the first transition",
        old: r#"r.shuffle(&mut ts);"#,
        new: r#"let _ = r;"#,
    },
    Mutant {
        name: "each run of a simulation is the same",
        old: r#"Random(seeds.next())"#,
        new: r#"Random({ let _ = seeds.next(); s.seed })"#,
    },
    Mutant {
        name: "simulate looks at all transitions",
        old: r#"            if one {
                break;
            }
"#,
        new: r#""#,
    },
    Mutant {
        name: "a simulation that cannot be checked says no error",
        old: r#"(Err(Error::Unsupported(e)), _) => worst = unsupported(e),"#,
        new: r#"(Err(Error::Unsupported(_)), _) => (),"#,
    },
    Mutant {
        name: "simulate misses a deadlock after a transition that was left out",
        old: r#"if on.is_empty() && self.skipped {"#,
        new: r#"if on.is_empty() && self.left_out {"#,
    },
    Mutant {
        name: "a simulation in which Z3 gives up at once says no error",
        old: r#"nothing == s.runs && skipped > 0"#,
        new: r#"nothing == s.runs && skipped > s.runs"#,
    },
    Mutant {
        name: "an assert that fails only after a known violation ends the search",
        old: "self.ask(&and([failed.clone(), new, self.real()]), None)",
        new: "self.ask(&and([failed.clone(), or([new, Bool::from_bool(true)]), self.real()]), None)",
    },
    Mutant {
        name: "a known violation in a first state hides an assert that fails in another",
        old: r#".filter(|x| x.len() <= views.len())"#,
        new: r#""#,
    },
];
