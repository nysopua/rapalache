//! Arithmetic, the limits of an integer, and `a..b`.

use super::*;

/// Why an integer constant of the solver has its value.
#[derive(Clone)]
pub(super) enum Known {
    /// It is a name for this term.
    Equal(Int),
    /// It comes from `a..b`.
    Between(Int, Int),
    Natural,
    /// TLA+ does not specify it.
    Any,
}

/// The least and the greatest value of an integer, where there is one.
pub(super) type Bounds = (Option<i128>, Option<i128>);

/// `None` if the integer can only be a value that TLA+ does not specify.
pub(super) type Limits = Option<Bounds>;

/// What is known about the integers of the solver
#[derive(Default)]
pub(super) struct Numbers {
    /// About the constants, from the place where they were made
    known: HashMap<Int, Known>,
    spans: HashMap<Int, (Limits, bool)>,
}

const MAX_EXPONENT: i128 = 4096;
/// How many values the exponent can have
const MAX_EXPONENTS: i128 = 300;

impl Engine {
    pub(super) fn compare(&self, o: Compare, a: &Int, b: &Int) -> Bool {
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            return t(match o {
                Compare::Lt => x < y,
                Compare::Le => x <= y,
                Compare::Gt => x > y,
                Compare::Ge => x >= y,
            });
        }
        let r = match o {
            Compare::Lt => a.lt(b),
            Compare::Le => a.le(b),
            Compare::Gt => a.gt(b),
            Compare::Ge => a.ge(b),
        };
        if a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral { r.simplify() } else { r }
    }

    /// `a^b`, with one case for each value that b can have
    fn power(&mut self, a: &Int, b: &Int) -> Res<Int> {
        let unlimited = self.is_unlimited(b);
        let (from, to) = match self.limits(b) {
            Some((Some(from), Some(to))) => (from, to),
            None => (0, -1),
            _ => return unsupported("a power if nothing limits the values of its exponent"),
        };
        let first = from.max(0);
        if to > MAX_EXPONENT || to - first >= MAX_EXPONENTS {
            return unsupported(format!("a power with an exponent above {MAX_EXPONENT}, or with more than {MAX_EXPONENTS} possible values of it"));
        }
        // TLA+ does not specify it for a negative exponent, and 0^0. But it is the same value each time.
        let zero = Int::from_i64(0);
        let not_zero = literal(a).is_some_and(|a| a != 0) || (!self.is_unlimited(a) && matches!(self.limits(a), Some((Some(low), _)) if low > 0));
        let none = if not_zero { t(false) } else { and([eq_int(a, &zero), eq_int(b, &zero)]) };
        let unspecified = or([self.compare(Compare::Lt, b, &zero), none]);
        self.guess(unspecified.clone());
        let any = FuncDecl::new("power", &[&Sort::int(), &Sort::int()], &Sort::int()).apply(&[a, b]).as_int().expect("an integer");
        let mut cases = vec![];
        let mut power = Int::from_i64(1);
        for k in 0..=to {
            if k > 0 {
                power = self.arith(Arith::Mult, &power, a)?;
            }
            if k >= first {
                cases.push((eq_int(b, &Int::from_i128(k)), power.clone()));
            }
        }
        if unlimited || cases.is_empty() {
            // The limits leave out some exponents, such as f[x] for an x outside of the domain.
            let other = not(&or(cases.iter().map(|c| c.0.clone()).chain([unspecified.clone()])));
            self.note(Doubt::unreal(other));
        }
        let last = cases.pop().map_or(zero, |c| c.1);
        let r = cases.iter().rev().fold(last, |r, (is, power)| ite_int(is, power, &r));
        if unspecified.as_bool() == Some(false) {
            return Ok(r);
        }
        self.numbers.known.insert(any.clone(), Known::Any);
        Ok(ite_int(&unspecified, &any, &r))
    }

    pub(super) fn arith(&mut self, o: Arith, a: &Int, b: &Int) -> Res<Int> {
        if let (Some(x), Some(y)) = (literal(a), literal(b)) {
            // `div_euclid` is the division of SMT-LIB, which Apalache uses as well.
            let r = match o {
                Arith::Plus => x.checked_add(y),
                Arith::Minus => x.checked_sub(y),
                Arith::Mult => x.checked_mul(y),
                // Z3 takes any result, but always the same one.
                Arith::Div | Arith::Mod if y == 0 => None,
                Arith::Div => x.checked_div_euclid(y),
                Arith::Mod => x.checked_rem_euclid(y),
                Arith::Pow if x == 0 && y == 0 => None,
                Arith::Pow => u32::try_from(y).ok().and_then(|y| x.checked_pow(y)),
            };
            if let Some(r) = r {
                return Ok(Int::from_i128(r));
            }
        }
        if matches!(o, Arith::Div | Arith::Mod) {
            self.guess(eq_int(b, &Int::from_i64(0)));
        }
        let big = a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral;
        let r = match o {
            Arith::Plus => Int::add(&[a, b]),
            Arith::Minus => Int::sub(&[a, b]),
            Arith::Mult => Int::mul(&[a, b]),
            Arith::Div => a.div(b),
            Arith::Mod => a.modulo(b),
            Arith::Pow => return self.power(a, b),
        };
        // Z3 computes with literals of any size.
        Ok(if big { r.simplify() } else { r })
    }

    pub(super) fn fresh_int(&mut self, prefix: &str, known: Known) -> Int {
        let c = Int::fresh_const(prefix);
        self.numbers.known.insert(c.clone(), known);
        c
    }

    /// Limits for the value of a term, which need not be tight. They hold in all states where the value matters:
    /// a value from `a..b` comes with the condition that it is in there, and without it, nothing depends on the value.
    /// Values that TLA+ does not specify are left out, since they have no limits.
    pub(super) fn limits(&mut self, i: &Int) -> Limits {
        self.span(i).0
    }

    /// Does the value depend on one that TLA+ does not specify, so that `limits` may leave it out?
    pub(super) fn is_unlimited(&mut self, i: &Int) -> bool {
        self.span(i).1
    }

    /// The results of `limits` and `is_unlimited`. A term can have the same part in many places, so each is only computed once.
    fn span(&mut self, i: &Int) -> (Limits, bool) {
        if let Some(n) = literal(i) {
            return (Some((Some(n), Some(n))), false);
        }
        if let Some(r) = self.numbers.spans.get(i) {
            return *r;
        }
        let r = match self.numbers.known.get(i).cloned() {
            Some(Known::Equal(x)) => self.span(&x),
            Some(Known::Between(a, b)) => {
                let ((a, unlimited), (b, too)) = (self.span(&a), self.span(&b));
                (a.zip(b).map(|(a, b)| (a.0, b.1)), unlimited || too)
            }
            Some(Known::Natural) => (Some((Some(0), None)), false),
            Some(Known::Any) => (None, true),
            None => {
                let xs: Vec<Int> = i.children().iter().filter_map(|x| x.as_int()).collect();
                let unlimited = xs.iter().any(|x| self.is_unlimited(x));
                (self.limits_of_term(i, &xs), unlimited)
            }
        };
        self.numbers.spans.insert(i.clone(), r);
        r
    }

    /// `xs` are the integers directly inside of it.
    fn limits_of_term(&mut self, i: &Int, xs: &[Int]) -> Limits {
        const FREE: Limits = Some((None, None));
        if xs.is_empty() {
            return FREE;
        }
        let kind = i.decl().kind();
        let ls: Vec<Limits> = xs.iter().map(|x| self.limits(x)).collect();
        if kind == DeclKind::Ite {
            // The condition is not an integer, so these are the two cases.
            return ls.into_iter().flatten().reduce(|a, b| {
                (a.0.zip(b.0).map(|(x, y)| x.min(y)), a.1.zip(b.1).map(|(x, y)| x.max(y)))
            });
        }
        let ls = ls.into_iter().collect::<Option<Vec<Bounds>>>()?;
        let minus = |a: Bounds| (a.1.and_then(i128::checked_neg), a.0.and_then(i128::checked_neg));
        let plus = |a: Bounds, b: Bounds| {
            let sum = |x: Option<i128>, y: Option<i128>| x.zip(y).and_then(|(x, y)| x.checked_add(y));
            (sum(a.0, b.0), sum(a.1, b.1))
        };
        // The least and the greatest result for the ends of the intervals
        let ends = |a: Bounds, b: Bounds, f: fn(i128, i128) -> Option<i128>| -> Bounds {
            let ((Some(a), Some(c)), (Some(b), Some(d))) = (a, b) else { return (None, None) };
            match [f(a, b), f(a, d), f(c, b), f(c, d)].into_iter().collect::<Option<Vec<_>>>() {
                Some(r) => (r.iter().min().copied(), r.iter().max().copied()),
                None => (None, None),
            }
        };
        match kind {
            DeclKind::Add => ls.into_iter().reduce(plus),
            DeclKind::Sub => ls.into_iter().reduce(|a, b| plus(a, minus(b))),
            DeclKind::Uminus => Some(minus(ls[0])),
            DeclKind::Mul => ls.into_iter().reduce(|a, b| ends(a, b, i128::checked_mul)),
            DeclKind::Idiv => match literal(&xs[1]) {
                Some(n) if n != 0 => Some(ends(ls[0], ls[1], i128::checked_div_euclid)),
                _ => FREE,
            },
            DeclKind::Mod => match literal(&xs[1]) {
                Some(n) if n != 0 => Some((Some(0), n.checked_abs().map(|n| n - 1))),
                _ => FREE,
            },
            _ => FREE,
        }
    }

    /// The numbers from `a` to `b`, each with the condition that it is one of them.
    pub(super) fn interval(&mut self, a: &Int, b: &Int) -> Res<Vec<(Id, Bool)>> {
        let some = self.compare(Compare::Le, a, b);
        let unlimited = self.is_unlimited(a) || self.is_unlimited(b);
        let (Some(from), Some(to)) = (self.limits(a), self.limits(b)) else {
            self.note(Doubt::unreal(some));
            return Ok(vec![]);
        };
        let (Some(from), Some(to)) = (from.0, to.1) else {
            return unsupported("the elements of a..b, if nothing limits the values of a and b");
        };
        if unlimited {
            let less = self.compare(Compare::Lt, a, &Int::from_i128(from));
            let more = self.compare(Compare::Gt, b, &Int::from_i128(to));
            self.note(Doubt::unreal(and([some, or([less, more])])));
        }
        if from > to {
            return Ok(vec![]);
        }
        small(to.checked_sub(from).and_then(|n| usize::try_from(n).ok()).unwrap_or(usize::MAX))?;
        let mut r = vec![];
        for i in from..=to {
            let i = Int::from_i128(i);
            let g = and([self.compare(Compare::Le, a, &i), self.compare(Compare::Le, &i, b)]);
            if g.as_bool() != Some(false) {
                r.push((self.add(V::I(i)), g));
            }
        }
        Ok(r)
    }

    pub(super) fn integer(&mut self, e: &E, env: &Env) -> Res<Int> {
        let c = self.eval(e, env)?;
        match self.cell(c) {
            V::I(i) => Ok(i.clone()),
            _ => input(format!("{} is used as an integer", self.kind(c))),
        }
    }
}
