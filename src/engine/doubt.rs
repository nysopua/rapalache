//! What the translation does not say about a value.
//!
//! If TLA+ does not specify a set, a function or a sequence, it can have any number of elements, but here only a few. So a condition can
//! be false here and true for a value that is missing. Each result in this module carries that doubt with it, as a `Vague<T>`: there
//! is no way to get the value without saying what happens to the doubt.
//!
//! While an expression is translated, `Engine::notes` collects the doubts about its parts. `Engine::take` adds those of a `Vague<T>`
//! to them and returns the value, and `Engine::watch` turns what was noted in between into a `Vague<T>` again.

use super::*;

/// When does the translation of a value say less than TLA+?
#[derive(Clone, PartialEq, Eq, Hash)]
#[must_use]
pub struct Doubt {
    /// There are possible values that the translation does not have. A violation is still a violation then, unless it is `unreal`,
    /// but its absence says nothing.
    missing: Bool,
    /// The translation has a value that is not one of the possible ones, such as a range without elements that it must have, since
    /// nothing limits its length. So a violation does not count either. This is only so if `missing` holds as well.
    unreal: Bool,
}

impl Doubt {
    pub fn none() -> Doubt {
        Doubt { missing: t(false), unreal: t(false) }
    }

    pub fn missing(when: Bool) -> Doubt {
        Doubt { missing: when, unreal: t(false) }
    }

    pub fn unreal(when: Bool) -> Doubt {
        Doubt { missing: when.clone(), unreal: when }
    }

    pub fn is_none(&self) -> bool {
        self.missing.as_bool() == Some(false)
    }

    pub fn is_missing(&self) -> &Bool {
        &self.missing
    }

    pub fn is_unreal(&self) -> &Bool {
        &self.unreal
    }

    /// For a value that is only used if `c` holds
    pub fn only_if(&self, c: &Bool) -> Doubt {
        Doubt { missing: and([c.clone(), self.missing.clone()]), unreal: and([c.clone(), self.unreal.clone()]) }
    }

    pub fn or(self, other: Doubt) -> Doubt {
        Doubt { missing: or([self.missing, other.missing]), unreal: or([self.unreal, other.unreal]) }
    }

    /// The doubt about a conjunction or a disjunction of these parts. A part that decides the result without a doubt is enough.
    pub fn of_parts(conj: bool, parts: &[(Bool, Doubt)]) -> Doubt {
        let join = |doubt: fn(&Doubt) -> &Bool| {
            if parts.iter().all(|p| doubt(&p.1).as_bool() == Some(false)) {
                return t(false);
            }
            let open = parts.iter().map(|(b, d)| or([if conj { b.clone() } else { not(b) }, doubt(d).clone()]));
            and([or(parts.iter().map(|p| doubt(&p.1).clone()))].into_iter().chain(open))
        };
        Doubt { missing: join(Doubt::is_missing), unreal: join(Doubt::is_unreal) }
    }

    pub(super) fn map(self, mut f: impl FnMut(Bool) -> Bool) -> Doubt {
        Doubt { missing: f(self.missing), unreal: f(self.unreal) }
    }
}

/// A value, and the doubt about it
#[derive(Clone, PartialEq, Eq, Hash)]
#[must_use]
pub struct Vague<T> {
    value: T,
    doubt: Doubt,
}

impl<T> Vague<T> {
    pub fn new(value: T, doubt: Doubt) -> Vague<T> {
        Vague { value, doubt }
    }

    pub fn doubt(&self) -> &Doubt {
        &self.doubt
    }

    /// Both, for a caller that has its own use for the doubt. `Engine::take` is the usual way.
    pub fn apart(self) -> (T, Doubt) {
        (self.value, self.doubt)
    }

    /// The value, for a question that the doubt does not change, such as how large the translation is.
    pub fn peek(&self) -> &T {
        &self.value
    }
}

impl Vague<Bool> {
    pub fn sure(value: Bool) -> Vague<Bool> {
        Vague::new(value, Doubt::none())
    }

    pub fn and(parts: Vec<Vague<Bool>>) -> Vague<Bool> {
        Vague::join(true, parts)
    }

    pub fn or(parts: Vec<Vague<Bool>>) -> Vague<Bool> {
        Vague::join(false, parts)
    }

    pub fn not(&self) -> Vague<Bool> {
        Vague::new(not(&self.value), self.doubt.clone())
    }

    fn join(conj: bool, parts: Vec<Vague<Bool>>) -> Vague<Bool> {
        let parts: Vec<_> = parts.into_iter().map(Vague::apart).collect();
        let doubt = Doubt::of_parts(conj, &parts);
        let values = parts.into_iter().map(|p| p.0);
        Vague::new(if conj { and(values) } else { or(values) }, doubt)
    }

    /// Does it hold for a value that is possible?
    pub fn really(&self) -> Bool {
        and([self.value.clone(), not(&self.doubt.unreal)])
    }

    /// Does it hold for all values that are possible?
    pub fn surely(&self) -> Bool {
        and([self.value.clone(), not(&self.doubt.missing)])
    }

    /// Does it hold, or could it for a value that is missing?
    pub fn maybe(&self) -> Bool {
        or([self.value.clone(), self.doubt.missing.clone()])
    }
}

/// The doubts since the last `start_watch`
#[derive(Default)]
#[must_use]
pub struct Notes {
    missing: Vec<Bool>,
    unreal: Vec<Bool>,
}

impl Engine {
    /// Says that there is a doubt about what is being translated.
    pub fn note(&mut self, doubt: Doubt) {
        let add = |all: &mut Vec<Bool>, c: Bool| {
            if c.as_bool() != Some(false) && all.last() != Some(&c) {
                all.push(c);
            }
        };
        self.guessed |= !doubt.is_none();
        add(&mut self.notes.missing, doubt.missing);
        add(&mut self.notes.unreal, doubt.unreal);
    }

    /// The value, for a use in what is being translated
    pub(super) fn take<T>(&mut self, v: Vague<T>) -> T {
        self.note(v.doubt);
        v.value
    }

    /// The result of `f`, with the doubts about it
    pub fn watch<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<Vague<T>> {
        let before = self.start_watch();
        let r = f(self);
        let doubt = self.end_watch(before);
        Ok(Vague::new(r?, doubt))
    }

    /// Runs `f`, whose result is only used if `c` holds.
    pub(super) fn under<T>(&mut self, c: &Bool, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let Vague { value, doubt } = self.watch(f)?;
        self.note(doubt.only_if(c));
        Ok(value)
    }

    /// `watch` with `strict`, so that it also notes numbers that TLA+ does not specify. It computes everything again, because what
    /// is known from before does not say this.
    pub fn watch_strictly<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<Vague<T>> {
        let (constants, listed) = (std::mem::take(&mut self.constants), std::mem::take(&mut self.listed));
        let (apps, as_fun) = (std::mem::take(&mut self.apps), std::mem::take(&mut self.as_fun));
        let eqs = std::mem::take(&mut self.eqs);
        let (strict, guessed) = (std::mem::replace(&mut self.strict, true), self.guessed);
        let r = self.watch(f);
        (self.strict, self.guessed) = (strict, guessed);
        (self.constants, self.listed, self.apps, self.as_fun, self.eqs) = (constants, listed, apps, as_fun, eqs);
        r
    }

    /// For what cannot be an argument of `watch`
    pub fn start_watch(&mut self) -> Notes {
        std::mem::take(&mut self.notes)
    }

    pub fn end_watch(&mut self, before: Notes) -> Doubt {
        let Notes { missing, unreal } = std::mem::replace(&mut self.notes, before);
        Doubt { missing: or(missing), unreal: or(unreal) }
    }

    /// A value is used that TLA+ does not specify if `when` holds, but that can be any of its type here.
    pub(super) fn guess(&mut self, when: Bool) {
        if when.as_bool() != Some(false) {
            self.guessed = true;
            if self.strict {
                self.note(Doubt::missing(when));
            }
        }
    }
}
