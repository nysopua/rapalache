//! `/` and `%`, and how the checkers round them.

use super::*;

/// The integer that an expression is by itself
pub(super) fn number(e: &E, env: &Env) -> Option<i128> {
    match &e.k {
        K::Int(i) => i.parse().ok(),
        K::Name(n) => definition(env, n).and_then(|(e, env)| number(&e, &env)),
        K::Op(o, a) if *o == Op::Negate => number(&a[0], env)?.checked_neg(),
        _ => None,
    }
}

/// Are these two parts of variables that Apalache never takes for the same expression, such as `x` and `y`, or `m["a"]` and `m["b"]`?
pub(super) fn are_apart(x: &E, y: &E, env: &Env, consts: &State) -> bool {
    match (variable(x, env, consts), variable(y, env, consts)) {
        (Some(v), Some(w)) if v != w => true,
        (Some(_), Some(_)) => match (x.as_op(), y.as_op()) {
            (Some((Op::Apply, [f, i])), Some((Op::Apply, [g, j]))) => {
                matches!((&i.k, &j.k), (K::Str(i), K::Str(j)) if i != j) || are_apart(f, g, env, consts)
            }
            _ => false,
        },
        _ => false,
    }
}

/// The variable of which the expression is a part, as `x` for `x`, `x.a`, and `x[i]`
pub(super) fn variable(e: &E, env: &Env, consts: &State) -> Option<Rc<str>> {
    match &e.k {
        K::Name(n) => match slot(env, n) {
            Some(Slot::Lazy(e, env, ..)) => variable(e, env, consts),
            // Apalache can put an expression in the place of the element of a quantifier.
            Some(Slot::Cell(..)) => None,
            None => (!consts.contains_key(n)).then(|| n.clone()),
        },
        K::Next(n) => Some(n.clone()),
        K::Op(Op::Apply, a) => variable(&a[0], env, consts),
        _ => None,
    }
}

/// Does this stay an expression with a variable, however Apalache simplifies it before its search? It makes -7 of `x * 0 - 7`
/// and of `x - x - 7`, and more with quantifiers and sets. So this only knows simple cases, where nothing can go away.
pub(super) fn is_steady(e: &E, env: &Env, consts: &State) -> bool {
    let steady = |x: &E| is_steady(x, env, consts);
    if let K::Name(n) = &e.k {
        if let Some(Slot::Lazy(e, env, .., known)) = slot(env, n) {
            return *known.get_or_init(|| is_steady(e, env, consts));
        }
    }
    if variable(e, env, consts).is_some() {
        return true;
    }
    match &e.k {
        K::Let(ds, b) => is_steady(b, &bind_defs(env, ds), consts),
        K::Op(o, a) => match (*o, &a[..]) {
            (Op::Negate, [x]) => steady(x),
            (Op::Arith(Arith::Plus), [x, y]) => steady(x) || steady(y),
            (Op::Arith(Arith::Minus), [x, y]) => {
                are_apart(x, y, env, consts) || (number(y, env).is_some() && steady(x)) || (number(x, env).is_some() && steady(y))
            }
            (Op::Arith(Arith::Mult), [x, y]) => match (number(x, env), number(y, env)) {
                (Some(i), _) => i != 0 && steady(y),
                (_, Some(i)) => i != 0 && steady(x),
                _ => steady(x) && steady(y),
            },
            (Op::Quotient, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i != 0),
            // x % 1 is 0.
            (Op::Remainder, [x, y]) => steady(x) && number(y, env).is_some_and(|i| i.abs() > 1),
            (Op::If, [_, x, y]) => steady(x) && steady(y),
            (Op::Cardinality | Op::Len, [x]) => variable(x, env, consts).is_some(),
            _ => false,
        },
        _ => false,
    }
}

/// How `/` and `%` of Quint round if a number is negative. Its checkers do not agree on it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Rounding {
    /// So that the rest is not negative.
    #[default]
    Apalache,
    /// As in `quint run`
    ToZero,
    /// As in TLC, where `%` with a negative divisor is an error
    Down,
}

impl Engine {
    /// `/` or `%` of Quint. `steady` says that Apalache has a variable in a or b when it comes to its search.
    pub(super) fn divide(&mut self, quotient: bool, a: &Int, b: &Int, steady: impl Fn(&Self) -> bool) -> Res<Int> {
        let rest = self.arith(Arith::Mod, a, b)?;
        let r = if quotient { self.arith(Arith::Div, a, b)? } else { rest.clone() };
        let mut negative = |x: &Int| match self.limits(x) {
            Some((Some(low), _)) if low >= 0 && !self.is_unlimited(x) => t(false),
            _ => self.compare(Compare::Lt, x, &Int::from_i64(0)),
        };
        let (a_neg, b_neg) = (negative(a), negative(b));
        if !quotient && self.settings.rounding == Rounding::Down {
            // TLC stops.
            self.note(Doubt::missing(b_neg.clone()));
        }
        let inexact = not(&eq_int(&rest, &Int::from_i64(0)));
        let possible = |x: &Bool| x.as_bool() != Some(false);
        let differ = and([inexact.clone(), a_neg.clone()]);
        if possible(&differ) {
            self.seen.other_rounding.insert(Rounding::ToZero);
            // Apalache computes some of these before its search, and then it rounds to 0. A guess which ones would miss mistakes.
            // It can also compute one copy of a definition and not the other. So the value is vague instead of one of the two.
            if self.settings.rounding == Rounding::Apalache && !steady(self) {
                self.seen.folds = true;
                self.note(Doubt::missing(differ.clone()));
                // -7 / -2 is 4 only for Apalache, and only if it does not compute it before. So this is no reason for a violation.
                self.note(Doubt::unreal(and([differ.clone(), b_neg.clone()])));
            }
        }
        if possible(&b_neg) && (!quotient || possible(&inexact)) {
            self.seen.other_rounding.insert(Rounding::Down);
        }
        let other = match self.settings.rounding {
            Rounding::ToZero => differ,
            Rounding::Down => and([inexact, b_neg.clone()]),
            Rounding::Apalache => return Ok(r),
        };
        let one = Int::from_i64(1);
        let (plus, minus) = if quotient {
            (self.arith(Arith::Plus, &r, &one)?, self.arith(Arith::Minus, &r, &one)?)
        } else {
            (self.arith(Arith::Minus, &r, b)?, self.arith(Arith::Plus, &r, b)?)
        };
        Ok(ite_int(&other, &ite_int(&b_neg, &minus, &plus), &r))
    }
}
