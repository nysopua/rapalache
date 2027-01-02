//! Makes random specs. The same seed gives the same spec.

use crate::ir::*;

/// SplitMix64.
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Self {
        Random(seed)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn unit(&mut self) -> f64 {
        (self.next() >> 11) as f64 / (1u64 << 53) as f64
    }
    pub fn chance(&mut self, p: f64) -> bool {
        self.unit() < p
    }
    /// From `a` to `b`, both included.
    pub fn range(&mut self, a: i64, b: i64) -> i64 {
        a + (self.next() % (b - a + 1) as u64) as i64
    }
    pub fn pick<T: Clone>(&mut self, xs: &[T]) -> T {
        xs[self.range(0, xs.len() as i64 - 1) as usize].clone()
    }
}

type Env = Vec<(String, Ty)>;

fn with(env: &Env, more: &[(&str, &Ty)]) -> Env {
    let mut r = env.clone();
    r.extend(more.iter().map(|(n, t)| (n.to_string(), (*t).clone())));
    r
}

/// `e` with `new` for each `x`. All bound names differ.
fn replace(e: &Ex, x: &str, new: &Ex) -> Ex {
    let go = |e: &Ex| replace(e, x, new);
    let k = match &e.k {
        K::Name(n) if **n == *x => return new.clone(),
        K::Op(o, a) => K::Op(o, a.iter().map(go).collect()),
        K::Let(n, v, b) => K::Let(n.clone(), Box::new(go(v)), Box::new(go(b))),
        K::Lambda(ps, b) => K::Lambda(ps.clone(), Box::new(go(b))),
        k => k.clone(),
    };
    Ex { ty: e.ty.clone(), k }
}

fn prime(v: &(String, Ty)) -> Ex {
    op(&v.1, "PRIME", vec![name(&v.1, &v.0)])
}

pub struct Gen {
    r: Random,
    names: usize,
    /// Also use operators that Apalache does not have, and those with a known mistake of Apalache (see README.md).
    own: bool,
    /// Also use `f[x]` outside of the domain, and the like.
    outside: Option<u64>,
    /// Make a temporal property.
    temporal: bool,
    /// Also use `assert` in steps.
    asserts: bool,
}

const BOOL: &Ty = &Ty::Bool;
const INT: &Ty = &Ty::Int;

impl Gen {
    pub fn new(seed: u64, own: bool) -> Self {
        // What Apalache does with such values is not a reference.
        Gen { r: Random(seed), names: 0, own, outside: (own && seed % 5 == 0).then_some(seed), temporal: seed % 3 == 0, asserts: own && seed % 6 != 0 }
    }

    fn fresh(&mut self) -> String {
        self.names += 1;
        format!("b{}", self.names)
    }

    fn ty(&mut self, d: usize) -> Ty {
        let k = self.r.unit();
        if d == 0 || k < 0.45 {
            return self.r.pick(&[Ty::Int, Ty::Int, Ty::Bool, Ty::Str]);
        }
        let key = self.r.pick(&[0, 0, d - 1]);
        match k {
            _ if k < 0.65 => set(&self.ty(d - 1)),
            _ if k < 0.76 => fun(&self.ty(key), &self.ty(d - 1)),
            _ if k < 0.86 => seq(&self.ty(d - 1)),
            _ if k < 0.91 => Ty::Var(vec![("A", self.ty(d - 1)), ("B", self.ty(d - 1))]),
            _ if k < 0.95 => Ty::Tup(vec![self.ty(d - 1), self.ty(d - 1)]),
            _ => Ty::Rec(vec![("a", self.ty(d - 1)), ("b", self.ty(d - 1))]),
        }
    }

    /// A small expression.
    fn leaf(&mut self, t: &Ty, env: &Env) -> Ex {
        let names: Vec<&str> = env.iter().filter(|x| x.1 == *t).map(|x| &*x.0).collect();
        if !names.is_empty() && self.r.chance(0.75) {
            return name(t, self.r.pick(&names));
        }
        match t {
            Ty::Int => int(self.r.range(-2, 4)),
            Ty::Bool => Ex { ty: Ty::Bool, k: K::Bool(self.r.chance(0.5)) },
            Ty::Str => string(self.r.pick(&["u", "v", "w"])),
            Ty::Set(u) | Ty::Seq(u) => {
                let n = self.r.pick(&[0, 1, 1, 2, 3]);
                let o = if matches!(t, Ty::Set(_)) { "SET_ENUM" } else { "TUPLE" };
                op(t, o, (0..n).map(|_| self.leaf(u, env)).collect())
            }
            Ty::Fun(k, v) => {
                let x = self.fresh();
                let body = self.leaf(v, &with(env, &[(&x, k)]));
                op(t, "FUN_CTOR", vec![body, name(k, &x), self.leaf(&set(k), env)])
            }
            Ty::Var(os) => {
                let (n, u) = self.r.pick(os);
                op(t, "Variants!Variant", vec![string(n), self.leaf(&u, env)])
            }
            Ty::Tup(ts) => op(t, "TUPLE", ts.iter().map(|u| self.leaf(u, env)).collect()),
            Ty::Rec(fs) => op(t, "RECORD", fs.iter().flat_map(|(n, u)| [string(n), self.leaf(u, env)]).collect()),
        }
    }

    /// Several expressions of the same depth.
    fn all(&mut self, ts: &[&Ty], env: &Env, d: i32) -> Vec<Ex> {
        ts.iter().map(|t| self.ex(t, env, d)).collect()
    }

    fn ex(&mut self, t: &Ty, env: &Env, d: i32) -> Ex {
        if d <= 0 || self.r.chance(0.12) {
            return self.leaf(t, env);
        }
        let e = d - 1;
        if self.r.chance(0.08) {
            return op(t, "IF_THEN_ELSE", self.all(&[BOOL, t, t], env, e));
        }
        if self.r.chance(0.05) && t != BOOL {
            return op(t, "CASE_OTHER", self.all(&[t, BOOL, t, BOOL, t], env, e));
        }
        if self.r.chance(0.04) && t != BOOL {
            return op(t, "CASE", self.all(&[BOOL, t, BOOL, t], env, e));
        }
        if self.r.chance(0.05) {
            return op(t, "IF_THEN_ELSE", vec![self.quantifier(env, e), self.ex(t, env, e), self.ex(t, env, e)]);
        }
        if self.r.chance(0.05) {
            let (u, x) = (self.ty(1), self.fresh());
            let (v, b) = (self.ex(&u, env, e), self.ex(t, &with(env, &[(&x, &u)]), e));
            return Ex { ty: t.clone(), k: K::Let(x, Box::new(v), Box::new(b)) };
        }
        if self.r.chance(0.08) {
            let (f, i) = if self.r.chance(0.5) {
                (Ty::Tup(vec![t.clone(), self.ty(0)]), int(1))
            } else {
                (Ty::Rec(vec![("a", self.ty(0)), ("b", t.clone())]), string("b"))
            };
            let mut x = self.ex(&f, env, e);
            if self.r.chance(0.3) {
                let at = op(&Ty::Tup(vec![i.ty.clone()]), "TUPLE", vec![i.clone()]);
                x = op(&f, "EXCEPT", vec![x, at, self.ex(t, env, e)]);
            }
            return op(t, "FUN_APP", vec![x, i]);
        }
        if self.r.chance(0.15) {
            return self.element(t, env, e);
        }
        match t {
            Ty::Int => self.integer(env, d),
            Ty::Bool => self.boolean(env, d),
            Ty::Str => self.leaf(t, env),
            Ty::Set(u) => self.set(t, u, env, d),
            Ty::Fun(k, v) => self.function(t, k, v, env, e),
            Ty::Seq(u) => self.sequence(t, u, env, e),
            Ty::Var(os) => {
                let (n, u) = self.r.pick(os);
                op(t, "Variants!Variant", vec![string(n), self.ex(&u, env, e)])
            }
            Ty::Tup(ts) => op(t, "TUPLE", ts.iter().map(|u| self.ex(u, env, e)).collect()),
            Ty::Rec(fs) => op(t, "RECORD", fs.iter().flat_map(|(n, u)| [string(n), self.ex(u, env, e)]).collect()),
        }
    }

    fn integer(&mut self, env: &Env, d: i32) -> Ex {
        let e = d - 1;
        if self.r.chance(0.15) {
            let u = self.ty(1);
            if self.r.chance(0.5) {
                return op(INT, "Sequences!Len", vec![self.ex(&seq(&u), env, e)]);
            }
            // A sum over a set. The order of the elements must not matter.
            let (acc, x) = (self.fresh(), self.fresh());
            let body = op(INT, "PLUS", vec![name(INT, &acc), self.ex(INT, &with(env, &[(&x, &u)]), d - 2)]);
            let f = lambda(vec![(acc, Ty::Int), (x, u.clone())], body);
            return op(INT, "Apalache!ApaFoldSet", vec![f, self.leaf(INT, env), self.ex(&set(&u), env, e)]);
        }
        let card = "FiniteSets!Cardinality";
        let mut os = vec!["PLUS", "MINUS", "MULT", "DIV", "MOD", "POW", "UNARY_MINUS", card, card];
        if self.outside.is_some() {
            os.extend(["rapalache!Quotient", "rapalache!Remainder"]);
        }
        let o = self.r.pick(&os);
        let a = match o {
            "UNARY_MINUS" => self.all(&[INT], env, e),
            "DIV" | "MOD" | "rapalache!Quotient" | "rapalache!Remainder" => vec![self.dividend(env, e), int(self.r.pick(&[-3, -2, 1, 2, 3]))],
            "MULT" => vec![self.ex(INT, env, e), int(self.r.range(-2, 3))],
            // An exponent of at most 3, which can depend on the state
            "POW" => vec![self.leaf(INT, env), op(INT, "MOD", vec![self.dividend(env, e), int(self.r.range(2, 4))])],
            "PLUS" | "MINUS" => self.all(&[INT, INT], env, e),
            _ => {
                let u = set(&self.ty(1));
                self.all(&[&u], env, e)
            }
        };
        op(INT, o, a)
    }

    fn dividend(&mut self, env: &Env, d: i32) -> Ex {
        if self.own {
            return self.ex(INT, env, d);
        }
        // Not negative: Apalache rounds such a number in another way if it computes the result before its search.
        let u = set(&self.ty(1));
        let size = op(INT, "FiniteSets!Cardinality", vec![self.ex(&u, env, d - 1)]);
        op(INT, "PLUS", vec![size, int(self.r.range(0, 4))])
    }

    fn boolean(&mut self, env: &Env, d: i32) -> Ex {
        let e = d - 1;
        let k = self.r.pick(&[
            "AND", "OR", "NOT", "IMPLIES", "EQUIV", "EQ", "NE", "EQ", "compare", "compare", "in", "in",
            "SET_SUBSET_EQ", "quantifier", "quantifier", "quantifier", "CASE",
        ]);
        let (o, a) = match k {
            "NOT" => (k, self.all(&[BOOL], env, e)),
            "EQ" | "NE" => {
                let u = self.ty(2);
                (k, self.all(&[&u, &u], env, e))
            }
            "compare" => (self.r.pick(&["LT", "GT", "LE", "GE"]), self.all(&[INT, INT], env, e)),
            "in" => {
                let u = self.ty(1);
                (self.r.pick(&["SET_IN", "SET_NOT_IN"]), vec![self.ex(&u, env, e), self.choices(&u, env, e)])
            }
            "SET_SUBSET_EQ" => {
                let u = set(&self.ty(1));
                (k, self.all(&[&u, &u], env, e))
            }
            "CASE" => (k, self.all(&[BOOL; 4], env, e)),
            "quantifier" => return self.quantifier(env, d),
            _ => (k, self.all(&[BOOL, BOOL], env, e)),
        };
        op(BOOL, o, a)
    }

    /// A set to take an element from. Apalache can take `[S -> T]` and `SUBSET S` for empty inside of an `IF`, a `CASE` or a fold,
    /// and `[S -> {}]` for an empty S.
    fn choices(&mut self, u: &Ty, env: &Env, d: i32) -> Ex {
        if !self.own && self.r.chance(0.3) {
            match u {
                Ty::Fun(k, v) => return op(&set(u), "FUN_SET", vec![self.leaf(&set(k), env), op(&set(v), "SET_ENUM", vec![self.leaf(v, env), self.leaf(v, env)])]),
                Ty::Set(_) => return op(&set(u), "SET_POWERSET", vec![self.leaf(u, env)]),
                _ => (),
            }
        }
        self.ex(&set(u), env, d)
    }

    fn set(&mut self, t: &Ty, u: &Ty, env: &Env, d: i32) -> Ex {
        let e = d - 1;
        let mut os = vec!["SET_UNION2", "SET_INTERSECT", "SET_MINUS", "SET_FILTER", "SET_MAP", "SET_ENUM"];
        if d > 1 {
            os.push("SET_UNARY_UNION");
        }
        os.push("DOMAIN");
        if self.own {
            os.push("Variants!VariantFilter");
        }
        match u {
            // For Apalache, they only come from `choices`.
            Ty::Fun(..) if self.own => os.extend(["FUN_SET"; 3]),
            Ty::Int => os.extend(["INT_RANGE"; 3]),
            Ty::Set(_) if self.own => os.push("SET_POWERSET"),
            Ty::Tup(_) => os.push("SET_TIMES"),
            Ty::Rec(_) => os.push("RECORD_SET"),
            _ => (),
        }
        let o = self.r.pick(&os);
        let a = match (o, u) {
            ("SET_ENUM", _) => (0..self.r.range(1, 3)).map(|_| self.ex(u, env, d - 2)).collect(),
            // Apalache refuses these, or gives a wrong result (apalache#3503).
            ("INT_RANGE", _) if self.own && self.r.chance(0.5) => {
                vec![self.ex(INT, env, d - 2), self.ex(INT, env, d - 2)]
            }
            ("INT_RANGE", _) => {
                let a = self.r.range(-2, 3);
                vec![int(a), int(a + self.r.range(-1, 3))]
            }
            ("DOMAIN", _) => {
                let v = self.ty(1);
                let f = if u == INT && self.r.chance(0.5) { seq(&v) } else { fun(u, &v) };
                vec![self.ex(&f, env, e)]
            }
            ("Variants!VariantFilter", _) => {
                let v = Ty::Var(vec![("A", u.clone()), ("B", self.ty(0))]);
                vec![string("A"), self.ex(&set(&v), env, e)]
            }
            ("SET_UNARY_UNION", _) => vec![self.ex(&set(t), env, d - 2)],
            // The sets below multiply, so they come from small sets.
            ("FUN_SET", Ty::Fun(k, v)) => vec![self.leaf(&set(k), env), self.leaf(&set(v), env)],
            ("SET_POWERSET", _) => vec![self.leaf(u, env)],
            ("SET_TIMES", Ty::Tup(ts)) => ts.iter().map(|x| self.leaf(&set(x), env)).collect(),
            ("RECORD_SET", Ty::Rec(fs)) => {
                fs.iter().flat_map(|(n, x)| [string(n), self.leaf(&set(x), env)]).collect()
            }
            ("SET_FILTER", _) => {
                let x = self.fresh();
                let s = self.ex(t, env, e);
                vec![name(u, &x), s, self.ex(BOOL, &with(env, &[(&x, u)]), e)]
            }
            ("SET_MAP", _) => {
                let (x, w) = (self.fresh(), self.ty(1));
                let s = self.ex(&set(&w), env, e);
                vec![self.ex(u, &with(env, &[(&x, &w)]), d - 2), name(&w, &x), s]
            }
            _ => self.all(&[t, t], env, e),
        };
        op(t, o, a)
    }

    fn function(&mut self, t: &Ty, k: &Ty, v: &Ty, env: &Env, e: i32) -> Ex {
        let mut os = vec!["FUN_CTOR", "FUN_CTOR", "EXCEPT", "EXCEPT", "Apalache!SetAsFun"];
        if self.own {
            os.extend(["rapalache!Put"; 2]);
        }
        if self.outside.is_some() {
            os.extend(["rapalache!Replace"; 2]);
        }
        let o = self.r.pick(&os);
        let a = match o {
            "FUN_CTOR" => {
                let x = self.fresh();
                vec![self.ex(v, &with(env, &[(&x, k)]), e), name(k, &x), self.ex(&set(k), env, e)]
            }
            "Apalache!SetAsFun" => {
                let p = Ty::Tup(vec![k.clone(), v.clone()]);
                // If a map gives the same pair twice, Apalache can lose the executions.
                if self.own && self.r.chance(0.5) {
                    vec![self.ex(&set(&p), env, e)]
                } else {
                    let x = self.fresh();
                    let pair = op(&p, "TUPLE", vec![name(k, &x), self.ex(v, &with(env, &[(&x, k)]), e)]);
                    vec![op(&set(&p), "SET_MAP", vec![pair, name(k, &x), self.ex(&set(k), env, e)])]
                }
            }
            "EXCEPT" | "rapalache!Replace" => {
                let at = op(&Ty::Tup(vec![k.clone()]), "TUPLE", self.all(&[k], env, e));
                vec![self.ex(t, env, e), at, self.ex(v, env, e)]
            }
            _ => self.all(&[t, k, v], env, e),
        };
        op(t, o, a)
    }

    fn sequence(&mut self, t: &Ty, u: &Ty, env: &Env, e: i32) -> Ex {
        let append = "Sequences!Append";
        let mut os = vec![
            "TUPLE", append, append, "Sequences!Concat", "Sequences!Tail", "Sequences!SubSeq", "EXCEPT",
            "Apalache!MkSeq", "Apalache!ApaFoldSeqLeft",
        ];
        if self.outside.is_some() {
            os.extend(["rapalache!Tail", "rapalache!Slice", "rapalache!Replace"]);
        }
        let o = self.r.pick(&os);
        let a = match o {
            "TUPLE" => (0..self.r.range(1, 3)).map(|_| self.ex(u, env, e)).collect(),
            "Sequences!Append" => self.all(&[t, u], env, e),
            "Sequences!Concat" => self.all(&[t, t], env, e),
            "Sequences!Tail" | "rapalache!Tail" => self.all(&[t], env, e),
            "Sequences!SubSeq" | "rapalache!Slice" => vec![self.ex(t, env, e), self.ex(INT, env, e - 1), self.ex(INT, env, e - 1)],
            "EXCEPT" | "rapalache!Replace" => {
                let at = op(&Ty::Tup(vec![Ty::Int]), "TUPLE", self.all(&[INT], env, e));
                vec![self.ex(t, env, e), at, self.ex(u, env, e)]
            }
            "Apalache!MkSeq" => {
                let x = self.fresh();
                let body = self.ex(u, &with(env, &[(&x, INT)]), e);
                let n = if self.own && self.r.chance(0.5) { self.ex(INT, env, e - 1) } else { int(self.r.range(0, 3)) };
                vec![n, lambda(vec![(x, Ty::Int)], body)]
            }
            _ => {
                // The elements with a property, as Quint's `select` does it
                let (acc, x) = (self.fresh(), self.fresh());
                let more = op(t, append, vec![name(t, &acc), name(u, &x)]);
                let p = self.ex(BOOL, &with(env, &[(&x, u)]), e);
                let body = op(t, "IF_THEN_ELSE", vec![p, more, name(t, &acc)]);
                let f = lambda(vec![(acc, t.clone()), (x, u.clone())], body);
                vec![f, op(t, "TUPLE", vec![]), self.ex(t, env, e)]
            }
        };
        op(t, o, a)
    }

    /// A value of type t out of a function, a sequence or a variant.
    fn element(&mut self, t: &Ty, env: &Env, e: i32) -> Ex {
        let mut ks = vec!["function", "function", "sequence", "head", "variant", "unsafe", "fold", "fold"];
        if self.own {
            ks.push("fold right");
        }
        if self.outside.is_some() {
            ks.extend(["choose"; 2]);
        }
        let k = self.r.pick(&ks);
        if k.starts_with("fold") {
            let (u, acc, x) = (self.ty(1), self.fresh(), self.fresh());
            let body = self.ex(t, &with(env, &[(&acc, t), (&x, &u)]), e);
            let (acc, x) = ((acc, t.clone()), (x, u.clone()));
            let (o, f) = if k == "fold" {
                ("Apalache!ApaFoldSeqLeft", lambda(vec![acc, x], body))
            } else {
                ("rapalache!FoldRight", lambda(vec![x, acc], body))
            };
            return op(t, o, vec![f, self.ex(t, env, e), self.ex(&seq(&u), env, e)]);
        }
        if k == "choose" {
            let x = self.fresh();
            let (s, p) = (self.ex(&set(t), env, e), self.ex(BOOL, &with(env, &[(&x, t)]), e));
            return op(t, "CHOOSE3", vec![name(t, &x), s, p]);
        }
        let v = Ty::Var(vec![("A", self.ty(0)), ("B", t.clone())]);
        if k == "variant" {
            return op(t, "Variants!VariantGetOrElse", vec![string("B"), self.ex(&v, env, e), self.ex(t, env, e)]);
        }
        // The rest has a result only for some arguments, so it comes with a condition.
        let x = self.fresh();
        let (u, ok, get) = match k {
            "unsafe" => {
                let ok = op(BOOL, "EQ", vec![op(&Ty::Str, "Variants!VariantTag", vec![name(&v, &x)]), string("B")]);
                let get = op(t, "Variants!VariantGetUnsafe", vec![string("B"), name(&v, &x)]);
                (v, ok, get)
            }
            "head" => {
                let u = seq(t);
                let ok = op(BOOL, "GT", vec![op(INT, "Sequences!Len", vec![name(&u, &x)]), int(0)]);
                let get = op(t, "Sequences!Head", vec![name(&u, &x)]);
                (u, ok, get)
            }
            _ => {
                let key = if k == "sequence" { Ty::Int } else { self.ty(0) };
                let u = if k == "sequence" { seq(t) } else { fun(&key, t) };
                let i = self.ex(&key, env, e);
                let ok = op(BOOL, "SET_IN", vec![i.clone(), op(&set(&key), "DOMAIN", vec![name(&u, &x)])]);
                let get = op(t, "FUN_APP", vec![name(&u, &x), i]);
                (u, ok, get)
            }
        };
        let from = Box::new(self.ex(&u, env, e));
        let body = if self.outside.is_some() && self.r.chance(0.7) {
            get
        } else {
            op(t, "IF_THEN_ELSE", vec![ok, get, self.ex(t, env, e)])
        };
        Ex { ty: t.clone(), k: K::Let(x, from, Box::new(body)) }
    }

    fn quantifier(&mut self, env: &Env, d: i32) -> Ex {
        let (u, x) = (self.ty(1), self.fresh());
        let (s, p) = (self.choices(&u, env, d - 1), self.ex(BOOL, &with(env, &[(&x, &u)]), d - 1));
        op(BOOL, self.r.pick(&["EXISTS3", "FORALL3"]), vec![name(&u, &x), s, p])
    }

    // ---- the spec

    /// Gives a value to a variable: `x = e` or `x \in S`, or the same with `x'`.
    fn assign(&mut self, target: Ex, env: &Env) -> Ex {
        let t = target.ty.clone();
        if self.r.chance(0.7) {
            return op(BOOL, "SET_IN", vec![target, self.choices(&t, env, 2)]);
        }
        op(BOOL, "EQ", vec![target, self.ex(&t, env, 2)])
    }

    fn action(&mut self, vars: &Env) -> Ex {
        let mut env = vars.clone();
        let mut wrap = None;
        if self.r.chance(0.6) {
            let (u, x) = (self.ty(1), self.fresh());
            wrap = Some((name(&u, &x), self.choices(&u, &env, 2)));
            env.push((x, u));
        }
        let mut c = vec![];
        if self.r.chance(0.6) {
            c.push(self.ex(BOOL, &env, 2));
        }
        for v in vars {
            let k = self.r.unit();
            if k < 0.35 {
                c.push(op(BOOL, "UNCHANGED", vec![name(&v.1, &v.0)]));
            } else if k < 0.45 {
                c.push(op(BOOL, "OR", vec![self.assign(prime(v), &env), self.assign(prime(v), &env)]));
            } else if k < 0.55 {
                c.push(op(BOOL, "IMPLIES", vec![self.ex(BOOL, &env, 2), self.assign(prime(v), &env)]));
                c.push(self.assign(prime(v), &env));
            } else if k < 0.65 {
                let q = self.quantifier(&env, 2);
                c.push(op(BOOL, "IF_THEN_ELSE", vec![q, self.assign(prime(v), &env), self.assign(prime(v), &env)]));
            } else {
                c.push(self.assign(prime(v), &env));
            }
        }
        if self.asserts && self.r.chance(0.15) {
            let i = self.r.range(0, c.len() as i64) as usize;
            c.insert(i, self.assert(&env));
            // Also where a next value, or the set of the \E, comes from
            if let Some(K::Op("EQ" | "SET_IN", a)) = c.last_mut().map(|e| &mut e.k).filter(|_| self.r.chance(0.3)) {
                a[1] = self.value_with_assert(&a[1], &env);
            }
            if let Some((_, s)) = wrap.as_mut().filter(|_| self.r.chance(0.3)) {
                *s = self.value_with_assert(s, vars);
            }
        }
        let b = op(BOOL, "AND", c);
        match wrap {
            Some((x, s)) => op(BOOL, "EXISTS3", vec![x, s, b]),
            None => b,
        }
    }

    /// The same type as `e`, and often the same value
    fn value_with_assert(&mut self, e: &Ex, env: &Env) -> Ex {
        let (c, other) = (self.assert(env), self.ex(&e.ty, env, 1));
        op(&e.ty, "IF_THEN_ELSE", vec![c, e.clone(), other])
    }

    /// A condition with an `assert`, sometimes inside of a value, where other parts can decide the result
    fn assert(&mut self, env: &Env) -> Ex {
        if self.r.chance(0.6) {
            return self.plain_assert(env);
        }
        let (u, x) = (self.ty(1), self.fresh());
        let v = match self.r.range(0, 3) {
            0 => {
                let b = self.plain_assert(env);
                op(BOOL, "EQ", vec![b, self.ex(BOOL, env, 1)])
            }
            o => {
                let body = self.plain_assert(&with(env, &[(&x, &u)]));
                let (x, s) = (name(&u, &x), self.ex(&set(&u), env, 1));
                let s = if o == 1 { op(&set(&u), "SET_FILTER", vec![x, s, body]) } else { op(&set(BOOL), "SET_MAP", vec![body, x, s]) };
                let Ty::Set(t) = s.ty.clone() else { unreachable!() };
                if self.r.chance(0.5) { op(BOOL, "SET_IN", vec![self.ex(&t, env, 1), s]) } else { op(BOOL, "EQ", vec![s, self.ex(&set(&t), env, 1)]) }
            }
        };
        let (o, mut a) = (self.r.pick(&["OR", "OR", "AND", "IMPLIES"]), vec![self.ex(BOOL, env, 1)]);
        a.insert(self.r.range(0, 1) as usize, v);
        op(BOOL, o, a)
    }

    fn plain_assert(&mut self, env: &Env) -> Ex {
        let assert = |g: &mut Self, env: &Env| {
            let p = op(BOOL, "OR", g.all(&[BOOL, BOOL], env, 2));
            op(BOOL, "rapalache!Assert", vec![p])
        };
        let o = self.r.pick(&["", "", "NOT", "AND", "OR", "OR", "rapalache!Any", "EQ", "IMPLIES", "IF_THEN_ELSE", "EXISTS3", "FORALL3"]);
        if let "EXISTS3" | "FORALL3" = o {
            let (u, x) = (self.ty(1), self.fresh());
            let s = self.ex(&set(&u), env, 1);
            return op(BOOL, o, vec![name(&u, &x), s, assert(self, &with(env, &[(&x, &u)]))]);
        }
        let x = assert(self, env);
        match o {
            "" => x,
            "NOT" => op(BOOL, o, vec![x]),
            _ => {
                let mut a = self.all(if o == "IF_THEN_ELSE" { &[BOOL, BOOL] } else { &[BOOL] }, env, 2);
                a.insert(self.r.range(0, a.len() as i64) as usize, x);
                op(BOOL, o, a)
            }
        }
    }

    /// A condition about a step
    fn step(&mut self, vars: &Env, env: &Env) -> Ex {
        let v = self.r.pick(vars);
        let step = match self.r.range(0, 9) {
            // Any condition, with the next value of a variable somewhere in it
            7.. => {
                let x = self.fresh();
                let p = self.ex(BOOL, &with(env, &[(&x, &v.1)]), 3);
                replace(&p, &x, &prime(&v))
            }
            // The next state inside of a value, a set or a guard, where it is harder to see what the state before decides
            3 => {
                let (c, y) = (self.ex(BOOL, env, 1), self.ex(&v.1, env, 1));
                let x = op(&v.1, "IF_THEN_ELSE", vec![c, prime(&v), y]);
                op(BOOL, self.r.pick(&["EQ", "NE"]), vec![x, self.ex(&v.1, env, 1)])
            }
            4 => {
                let x = self.fresh();
                let s = op(&set(&v.1), "SET_ENUM", vec![prime(&v), self.ex(&v.1, env, 1)]);
                let p = self.ex(BOOL, &with(env, &[(&x, &v.1)]), 2);
                op(BOOL, self.r.pick(&["EXISTS3", "FORALL3"]), vec![name(&v.1, &x), s, p])
            }
            5 => {
                let c = op(BOOL, "EQ", vec![prime(&v), self.ex(&v.1, env, 1)]);
                let (x, y) = (self.ex(BOOL, env, 1), self.ex(BOOL, env, 1));
                if self.r.chance(0.5) { op(BOOL, "CASE_OTHER", vec![y, c, x]) } else { op(BOOL, "IF_THEN_ELSE", vec![c, x, y]) }
            }
            6 => {
                let one = |g: &mut Self| op(BOOL, "EQ", vec![prime(&v), g.ex(&v.1, env, 1)]);
                let (x, y) = (one(self), one(self));
                op(BOOL, self.r.pick(&["AND", "OR"]), vec![x, y])
            }
            0 => op(BOOL, "UNCHANGED", vec![name(&v.1, &v.0)]),
            1 => op(BOOL, "EQ", vec![prime(&v), self.ex(&v.1, env, 1)]),
            _ => op(BOOL, "SET_IN", vec![prime(&v), self.choices(&v.1, env, 2)]),
        };
        // Together with a condition about the state, which can decide it before there is a next one
        let o = self.r.pick(&["", "", "OR", "OR", "AND", "AND", "IMPLIES", "EQUIV", "IF_THEN_ELSE", "NOT", "EXISTS3", "FORALL3", "CASE", "CASE_OTHER"]);
        match o {
            "" => step,
            "NOT" => op(BOOL, "NOT", vec![op(BOOL, "OR", vec![self.ex(BOOL, env, 2), step])]),
            "IF_THEN_ELSE" => op(BOOL, o, vec![self.ex(BOOL, env, 2), step, self.ex(BOOL, env, 2)]),
            "CASE" => op(BOOL, o, vec![self.ex(BOOL, env, 2), step, self.ex(BOOL, env, 2), self.ex(BOOL, env, 2)]),
            "CASE_OTHER" => op(BOOL, o, vec![self.ex(BOOL, env, 2), self.ex(BOOL, env, 2), step]),
            "EXISTS3" | "FORALL3" => {
                let (u, x) = (self.ty(0), self.fresh());
                let s = self.ex(&set(&u), env, 1);
                let p = self.ex(BOOL, &with(env, &[(&x, &u)]), 2);
                op(BOOL, o, vec![name(&u, &x), s, op(BOOL, self.r.pick(&["AND", "OR"]), vec![p, step])])
            }
            _ => op(BOOL, o, vec![self.ex(BOOL, env, 2), step]),
        }
    }

    /// `[act]_v` or `<act>_v`, for one of the variables or all of them
    fn bracket(&mut self, form: &'static str, act: Ex, vars: &Env) -> Ex {
        let some = if self.r.chance(0.5) { vec![self.r.pick(vars)] } else { vars.clone() };
        let t = Ty::Tup(some.iter().map(|v| v.1.clone()).collect());
        op(BOOL, form, vec![act, op(&t, "TUPLE", some.iter().map(|v| name(&v.1, &v.0)).collect())])
    }

    /// A temporal property. It has conditions about a step only in `[][A]_v` and `<><<A>>_v`, since TLA+ allows no others.
    fn property(&mut self, vars: &Env, env: &Env, d: i32) -> Ex {
        if d <= 0 {
            return self.ex(BOOL, env, 2);
        }
        let e = d - 1;
        let (always, eventually) = ("GLOBALLY", "EVENTUALLY");
        let o = self.r.pick(&[
            always, always, always, eventually, eventually, eventually, "LEADS_TO", "AND", "OR", "NOT", "IMPLIES", "EQUIV",
            "IF_THEN_ELSE", "EXISTS3", "FORALL3", "LET",
        ]);
        let n = match o {
            "GLOBALLY" | "EVENTUALLY" if self.r.chance(if d == 1 { 0.5 } else { 0.25 }) => {
                let mut act = self.step(vars, env);
                // Another one inside, where it stands or with a name
                if self.r.chance(0.3) {
                    let form = self.r.pick(&["STUTTER", "NO_STUTTER"]);
                    let (inner, x) = (self.bracket(form, act, vars), self.fresh());
                    let (named, rest) = (self.r.chance(0.5), self.ex(BOOL, env, 1));
                    let b = if named { name(BOOL, &x) } else { inner.clone() };
                    act = op(BOOL, self.r.pick(&["AND", "OR", "IMPLIES"]), vec![rest, b]);
                    if named {
                        act = Ex { ty: Ty::Bool, k: K::Let(x, Box::new(inner), Box::new(act)) };
                    }
                }
                return op(BOOL, o, vec![self.bracket(if o == always { "STUTTER" } else { "NO_STUTTER" }, act, vars)]);
            }
            "GLOBALLY" | "EVENTUALLY" | "NOT" => 1,
            "IF_THEN_ELSE" => 3,
            "EXISTS3" | "FORALL3" => {
                // The set is the same in all states.
                let (u, x) = (self.ty(0), self.fresh());
                let s = self.leaf(&set(&u), &vec![]);
                return op(BOOL, o, vec![name(&u, &x), s, self.property(vars, &with(env, &[(&x, &u)]), e)]);
            }
            "LET" => {
                let (u, x) = (self.ty(1), self.fresh());
                let v = self.ex(&u, env, 2);
                let b = self.property(vars, &with(env, &[(&x, &u)]), e);
                return Ex { ty: Ty::Bool, k: K::Let(x, Box::new(v), Box::new(b)) };
            }
            _ => 2,
        };
        op(BOOL, o, (0..n).map(|_| self.property(vars, env, e)).collect())
    }

    pub fn spec(&mut self) -> Spec {
        // With fewer values, more executions come back to an earlier state.
        let (most, deep) = if self.temporal { (2, 1) } else { (3, 2) };
        let vars: Env = (0..self.r.range(1, most)).map(|i| (format!("v{i}"), self.ty(deep))).collect();
        let init = vars.iter().map(|(n, t)| self.assign(name(t, n), &vec![])).collect();
        let next: Vec<Ex> = (0..self.r.range(1, 3)).map(|_| self.action(&vars)).collect();
        let depth = self.r.range(2, 4) as i32;
        let mut inv = self.ex(BOOL, &vars, depth);
        if self.r.chance(0.6) {
            inv = op(BOOL, "OR", vec![inv, self.ex(BOOL, &vars, 3)]);
        }
        let prop = self.temporal.then(|| {
            let d = self.r.range(1, 3) as i32;
            self.property(&vars, &vars, d)
        });
        let mut s = Spec { vars, init: op(BOOL, "AND", init), next: op(BOOL, "OR", next), inv, prop, ind: None, outside: self.outside, deadlock: true };
        if self.temporal && self.r.chance(0.2) {
            self.count(&mut s);
        }
        s
    }

    /// Adds a counter, so that no execution comes back to an earlier state. It starts with several values, and some of them can rule
    /// out the first step or a later one. So some executions end before the others.
    fn count(&mut self, s: &mut Spec) {
        let c = (format!("v{}", s.vars.len()), Ty::Int);
        let (now, next) = (name(&c.1, &c.0), prime(&c));
        let start = op(&set(&Ty::Int), "SET_ENUM", vec![int(0), int(3)]);
        let more = op(&Ty::Int, "PLUS", vec![now.clone(), int(1)]);
        let end = op(BOOL, "NE", vec![now.clone(), int(self.r.range(0, 3) as i64)]);
        s.init = op(BOOL, "AND", vec![s.init.clone(), op(BOOL, "SET_IN", vec![now.clone(), start])]);
        s.next = op(BOOL, "AND", vec![end, s.next.clone(), op(BOOL, "EQ", vec![next, more])]);
        let late = op(BOOL, "GE", vec![now, int(self.r.range(1, 2) as i64)]);
        let happens = op(BOOL, "EVENTUALLY", vec![op(BOOL, "OR", vec![late, self.ex(BOOL, &s.vars, 1)])]);
        s.vars.push(c);
        let old = s.prop.take().expect("there is a property");
        s.prop = Some(if self.r.chance(0.5) { happens } else { op(BOOL, "OR", vec![happens, old]) });
    }

    /// Like `spec`, with an inductive invariant. An arbitrary one is almost never kept by the steps, so most of
    /// these specs have conditions that make some parts of it true.
    pub fn inductive(&mut self) -> Spec {
        self.temporal = false;
        self.asserts = false;
        let mut s = self.spec();
        // Small sets, but not empty. Otherwise most of these specs have no first state.
        let sets: Vec<Ex> = s.vars.clone().iter().map(|(_, t)| {
            let more = if self.r.chance(0.3) { vec![self.ex(&set(t), &vec![], 2)] } else { vec![] };
            let some = op(&set(t), "SET_ENUM", (0..3).map(|_| self.leaf(t, &vec![])).collect());
            more.into_iter().fold(some, |a, b| op(&set(t), "SET_UNION2", vec![a, b]))
        }).collect();
        let within = |primed: bool| -> Vec<Ex> {
            let target = |v| if primed { prime(v) } else { name(&v.1, &v.0) };
            s.vars.iter().zip(&sets).map(|(v, x)| op(BOOL, "SET_IN", vec![target(v), x.clone()])).collect()
        };
        let and = |x: Ex, more: Vec<Ex>| op(BOOL, "AND", [vec![x], more].concat());
        let (mut ind, step) = (within(false), within(true));
        if self.r.chance(0.8) {
            s.init = op(BOOL, "AND", within(false));
        }
        if self.r.chance(0.8) {
            s.next = and(s.next, step.clone());
        }
        // A step that is often possible
        let some = s.vars.iter().zip(step).map(|(v, x)| {
            if self.r.chance(0.5) { op(BOOL, "UNCHANGED", vec![name(&v.1, &v.0)]) } else { x }
        });
        let some = some.collect();
        let some = and(self.ex(BOOL, &s.vars, 2), some);
        s.next = op(BOOL, "OR", vec![s.next, some]);
        if self.r.chance(0.7) {
            let p = self.ex(BOOL, &s.vars, 3);
            if self.r.chance(0.8) {
                s.init = and(s.init, vec![p.clone()]);
            }
            // As a condition for the step, so that only a step that changes it can break it
            if self.r.chance(0.4) {
                s.next = and(p.clone(), vec![s.next]);
            }
            // Then the invariant needs the help of p.
            if self.r.chance(0.6) {
                s.inv = op(BOOL, "OR", vec![s.inv, p.clone()]);
            }
            ind.push(p);
        }
        s.ind = Some(op(BOOL, "AND", ind));
        s
    }
}
