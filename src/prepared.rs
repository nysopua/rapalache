//! An expression after the preprocessing (see `prep`), which the rest of rapalache works with.
//!
//! What `prep` takes care of does not exist in these types: an operator that is applied, a prime on something else than a variable,
//! a pattern such as `<<x, y>>` in a quantifier, or a type variable in a definition. So no code after it has to think about them.

pub use crate::ir::{input, unsupported, Error, Res, Ty};
pub use crate::operator::*;
use std::collections::HashSet;
use std::rc::Rc;

pub type E = Rc<Ex>;

#[derive(Debug)]
pub struct Ex {
    pub ty: Ty,
    pub k: K,
}

#[derive(Debug, Clone)]
pub enum K {
    /// A variable, a constant, or a name that is bound around it. No two places bind the same name.
    Name(Rc<str>),
    /// The value of a variable in the next state
    Next(Rc<str>),
    Int(String),
    Bool(bool),
    Str(String),
    IntSet,
    NatSet,
    BoolSet,
    StrSet,
    Op(Op, Vec<E>),
    Each(Each, Rc<str>, E, E),
    /// The value for each element, and the names with their sets
    Build(Build, E, Vec<(Rc<str>, E)>),
    Fold(Box<Folded>),
    /// `[x \in 1..n |-> e]` as a sequence
    MkSeq { x: Rc<str>, body: E, n: E },
    Select { x: Rc<str>, body: E, seq: E },
    /// The same value in all states, so that it is computed only once
    Constant(E),
    /// `[A]_v` or `<A>_v`, as what it means. Only in a temporal property, where it matters that it has this form.
    Bracket(Bracket, E),
    Let(Vec<Rc<Def>>, E),
}

/// Goes from `start` through the elements `over`, with `body` for the next value of `acc`.
#[derive(Debug, Clone)]
pub struct Folded {
    pub kind: Fold,
    pub acc: Rc<str>,
    pub x: Rc<str>,
    pub body: E,
    pub start: E,
    /// A set, a sequence, or the number of times for `Repeat`
    pub over: E,
}

/// A name for a value
#[derive(Debug, Clone)]
pub struct Def {
    pub name: Rc<str>,
    pub body: E,
}

impl Def {
    pub fn value(name: Rc<str>, body: E) -> Rc<Def> {
        Rc::new(Def { name, body })
    }
}

pub fn mk(ty: Ty, k: K) -> E {
    Rc::new(Ex { ty, k })
}
pub fn op(ty: Ty, o: Op, args: Vec<E>) -> E {
    mk(ty, K::Op(o, args))
}
pub fn name(ty: Ty, n: &str) -> E {
    mk(ty, K::Name(n.into()))
}
pub fn boolean(b: bool) -> E {
    mk(Ty::Bool, K::Bool(b))
}

impl Ex {
    pub fn as_op(&self) -> Option<(Op, &[E])> {
        match &self.k {
            K::Op(o, a) => Some((*o, a)),
            _ => None,
        }
    }

    /// Goes through the expressions directly inside of this one, and stops at the first one for which `f` holds. Is there one?
    pub fn any_part<'a>(&'a self, f: &mut dyn FnMut(&'a E) -> bool) -> bool {
        match &self.k {
            K::Name(_) | K::Next(_) | K::Int(_) | K::Bool(_) | K::Str(_) | K::IntSet | K::NatSet | K::BoolSet | K::StrSet => false,
            K::Op(_, a) => a.iter().any(f),
            K::Each(_, _, s, b) => f(s) || f(b),
            K::Build(_, b, sets) => f(b) || sets.iter().any(|s| f(&s.1)),
            K::Fold(x) => f(&x.body) || f(&x.start) || f(&x.over),
            K::MkSeq { body, n: x, .. } | K::Select { body, seq: x, .. } => f(body) || f(x),
            K::Constant(x) | K::Bracket(_, x) => f(x),
            K::Let(ds, b) => ds.iter().any(|d| f(&d.body)) || f(b),
        }
    }

    /// The same with `f(x)` for each x directly inside of it
    pub fn try_map<X>(&self, f: &mut impl FnMut(&E) -> Result<E, X>) -> Result<E, X> {
        let k = match &self.k {
            k @ (K::Name(_) | K::Next(_) | K::Int(_) | K::Bool(_) | K::Str(_) | K::IntSet | K::NatSet | K::BoolSet | K::StrSet) => k.clone(),
            K::Op(o, a) => K::Op(*o, a.iter().map(f).collect::<Result<_, _>>()?),
            K::Each(o, x, s, b) => K::Each(*o, x.clone(), f(s)?, f(b)?),
            K::Build(o, b, sets) => K::Build(*o, f(b)?, sets.iter().map(|(x, s)| Ok((x.clone(), f(s)?))).collect::<Result<_, _>>()?),
            K::Fold(x) => K::Fold(Box::new(Folded { body: f(&x.body)?, start: f(&x.start)?, over: f(&x.over)?, ..(**x).clone() })),
            K::MkSeq { x, body, n } => K::MkSeq { x: x.clone(), body: f(body)?, n: f(n)? },
            K::Select { x, body, seq } => K::Select { x: x.clone(), body: f(body)?, seq: f(seq)? },
            K::Constant(x) => K::Constant(f(x)?),
            K::Bracket(o, x) => K::Bracket(*o, f(x)?),
            K::Let(ds, b) => K::Let(ds.iter().map(|d| Ok(Def::value(d.name.clone(), f(&d.body)?))).collect::<Result<_, _>>()?, f(b)?),
        };
        Ok(mk(self.ty.clone(), k))
    }

    pub fn map(&self, f: &mut impl FnMut(&E) -> E) -> E {
        let r: Result<E, std::convert::Infallible> = self.try_map(&mut |x| Ok(f(x)));
        r.unwrap_or_else(|never| match never {})
    }

    /// `f` for this expression and all inside of it
    pub fn visit(&self, f: &mut impl FnMut(&Ex)) {
        f(self);
        self.any_part(&mut |x| {
            x.visit(f);
            false
        });
    }

    /// Is this, or an expression inside of it, one that `found` accepts?
    pub fn any(&self, found: &impl Fn(&Ex) -> bool) -> bool {
        found(self) || self.any_part(&mut |x| x.any(found))
    }
}

/// Can two evaluations of an expression give different results in the same state?
pub fn has_choice(e: &Ex) -> bool {
    e.any(&|e| matches!(e.k, K::Each(Each::Choose, ..) | K::Op(Op::Guess | Op::Gen, _)))
}

pub fn has_gen(e: &Ex) -> bool {
    e.any(&|e| matches!(e.k, K::Op(Op::Gen, _)))
}

pub fn has_assert(e: &Ex) -> bool {
    e.any(&|e| matches!(e.k, K::Op(Op::Assert, _)))
}

/// Does an expression mention the next state?
pub fn has_prime(e: &Ex) -> bool {
    e.any(&|e| matches!(e.k, K::Next(_) | K::Bracket(..)))
}

pub fn mentions(e: &Ex, names: &HashSet<Rc<str>>) -> bool {
    e.any(&|e| matches!(&e.k, K::Name(n) | K::Next(n) if names.contains(n)))
}
