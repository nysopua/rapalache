//! Terms of the solver, simplified as they are built.

use super::*;

pub(super) fn t_any() -> Bool {
    Bool::fresh_const("any")
}

pub(super) fn t(b: bool) -> Bool {
    Bool::from_bool(b)
}

pub fn not(a: &Bool) -> Bool {
    match a.as_bool() {
        Some(b) => t(!b),
        None => a.not(),
    }
}

pub fn and(xs: impl IntoIterator<Item = Bool>) -> Bool {
    junction(xs, true)
}

pub fn or(xs: impl IntoIterator<Item = Bool>) -> Bool {
    junction(xs, false)
}

pub(super) fn junction(xs: impl IntoIterator<Item = Bool>, unit: bool) -> Bool {
    let mut v: Vec<Bool> = vec![];
    for x in xs {
        match x.as_bool() {
            Some(b) if b == unit => (),
            Some(_) => return t(!unit),
            None if v.last() == Some(&x) => (),
            None => v.push(x),
        }
    }
    match v.len() {
        0 => t(unit),
        1 => v.pop().unwrap(),
        _ if unit => Bool::and(&v),
        _ => Bool::or(&v),
    }
}

pub(super) fn iff(a: &Bool, b: &Bool) -> Bool {
    if a == b {
        return t(true);
    }
    match (a.as_bool(), b.as_bool()) {
        (Some(x), _) => if x { b.clone() } else { not(b) },
        (_, Some(y)) => if y { a.clone() } else { not(a) },
        _ => a.iff(b),
    }
}

pub(super) fn ite_bool(c: &Bool, a: &Bool, b: &Bool) -> Bool {
    if a == b {
        return a.clone();
    }
    match (c.as_bool(), a.as_bool(), b.as_bool()) {
        (Some(x), _, _) => if x { a.clone() } else { b.clone() },
        (_, Some(true), _) => or([c.clone(), b.clone()]),
        (_, Some(false), _) => and([not(c), b.clone()]),
        (_, _, Some(true)) => or([not(c), a.clone()]),
        (_, _, Some(false)) => and([c.clone(), a.clone()]),
        _ => c.ite(a, b),
    }
}

pub(super) fn ite_int(c: &Bool, a: &Int, b: &Int) -> Int {
    if a == b {
        return a.clone();
    }
    match c.as_bool() {
        Some(x) => if x { a.clone() } else { b.clone() },
        None => c.ite(a, b),
    }
}

/// The value of a literal. Literals of more than 128 bits stay with Z3.
pub(super) fn literal(a: &Int) -> Option<i128> {
    if a.kind() != AstKind::Numeral {
        return None;
    }
    a.as_i64().map(i128::from).or_else(|| a.to_string().parse().ok())
}

pub(super) fn eq_int(a: &Int, b: &Int) -> Bool {
    if a == b {
        return t(true);
    }
    // Z3 keeps one copy of each term, so different literals are different numbers.
    if a.kind() == AstKind::Numeral && b.kind() == AstKind::Numeral {
        return t(false);
    }
    a.eq(b)
}

/// When is a conjunction (or a disjunction) vague? The parts come with their own conditions for that.
/// A part that is certainly false (or true) decides the result, whatever the vague ones are.
pub fn vague_junction(conj: bool, parts: &[(Bool, Bool)]) -> Bool {
    if parts.iter().all(|p| p.1.as_bool() == Some(false)) {
        return t(false);
    }
    let open = parts.iter().map(|(b, v)| or([if conj { b.clone() } else { not(b) }, v.clone()]));
    and([or(parts.iter().map(|p| p.1.clone()))].into_iter().chain(open))
}

/// Rules out the evaluation of a big product before it starts.
pub(super) fn small(n: usize) -> Res<()> {
    if n > MAX_PRODUCT {
        return unsupported(format!("a set with more than {MAX_PRODUCT} possible elements"));
    }
    Ok(())
}
