#!/usr/bin/env python3
"""Compares rapalache with two references on random specs.

 1. An explicit-state search in this file, which knows nothing about SMT. It also replays each counterexample.
 2. With --apalache=path/to/apalache-mc: the original Apalache.

    fuzz.py --bin=target/release/rapalache --count=1000 --seed=1 [--apalache=...] [--jobs=4] [--keep=dir]
"""
import argparse, json, os, random, subprocess, sys, tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product

# ---- types: "Int", "Bool", "Str", ("Set", t), ("Tup", t, ...), ("Rec", (name, t), ...)
def show(t):
    if isinstance(t, str): return t
    if t[0] == "Set": return f"Set({show(t[1])})"
    if t[0] == "Tup": return "<<" + ", ".join(map(show, t[1:])) + ">>"
    return "{ " + ", ".join(f"{n}: {show(x)}" for n, x in t[1:]) + " }"

# ---- expressions: (type, operator, args...); names are (type, "name", n), literals (type, "lit", value)
def op(t, o, *a): return (t, o, *a)
def name(t, n): return (t, "name", n)
def lit(t, v): return (t, "lit", v)

class Gen:
    def __init__(self, r): self.r, self.n = r, 0
    def fresh(self):
        self.n += 1
        return f"b{self.n}"
    def type(self, d=2):
        r = self.r
        k = r.random()
        if d == 0 or k < .45: return r.choice(["Int", "Int", "Bool", "Str"])
        if k < .8: return ("Set", self.type(d - 1))
        if k < .9: return ("Tup", self.type(d - 1), self.type(d - 1))
        return ("Rec", ("a", self.type(d - 1)), ("b", self.type(d - 1)))

    def leaf(self, t, env):
        r = self.r
        names = [n for n, x in env if x == t]
        if names and r.random() < .75: return name(t, r.choice(names))
        if t == "Int": return lit(t, r.randint(-2, 4))
        if t == "Bool": return lit(t, r.random() < .5)
        if t == "Str": return lit(t, r.choice("uvw"))
        if t[0] == "Set":
            return op(t, "SET_ENUM", *[self.leaf(t[1], env) for _ in range(r.choice([0, 1, 1, 2, 3]))])
        if t[0] == "Tup": return op(t, "TUPLE", *[self.leaf(x, env) for x in t[1:]])
        return op(t, "RECORD", *[y for n, x in t[1:] for y in (lit("Str", n), self.leaf(x, env))])

    def ex(self, t, env, d):
        r = self.r
        if d <= 0 or r.random() < .12: return self.leaf(t, env)
        e = lambda x, k=1: self.ex(x, env, d - k)
        if r.random() < .08: return op(t, "IF_THEN_ELSE", e("Bool"), e(t), e(t))
        if r.random() < .05 and t != "Bool": return op(t, "CASE_OTHER", e(t), e("Bool"), e(t), e("Bool"), e(t))
        if r.random() < .04 and t != "Bool": return op(t, "CASE", e("Bool"), e(t), e("Bool"), e(t))
        if r.random() < .05: return op(t, "IF_THEN_ELSE", self.quantifier(env, d - 1), e(t), e(t))
        if r.random() < .05:
            u = self.type(1)
            x = self.fresh()
            return op(t, "LET", x, e(u), self.ex(t, env + [(x, u)], d - 1))
        if r.random() < .08:
            f = self.r.choice([("Tup", t, self.type(0)), ("Rec", ("a", self.type(0)), ("b", t))])
            i = lit("Int", 1) if f[0] == "Tup" else lit("Str", "b")
            x = e(f)
            if r.random() < .3: x = op(f, "EXCEPT", x, op(("Tup", i[0]), "TUPLE", i), e(t))
            return op(t, "FUN_APP", x, i)
        if t == "Int":
            k = r.choice(["PLUS", "MINUS", "MULT", "DIV", "MOD", "UNARY_MINUS", "CARD", "CARD"])
            if k == "CARD": return op(t, "FiniteSets!Cardinality", e(("Set", self.type(1))))
            if k == "UNARY_MINUS": return op(t, k, e(t))
            if k in ("DIV", "MOD"): return op(t, k, e(t), lit(t, r.choice([-3, -2, 1, 2, 3])))
            if k == "MULT": return op(t, k, e(t), lit(t, r.randint(-2, 3)))
            return op(t, k, e(t), e(t))
        if t == "Bool":
            k = r.choice(["AND", "OR", "NOT", "IMPLIES", "EQUIV", "EQ", "NE", "EQ", "CMP", "CMP", "IN", "IN", "SUB", "Q", "Q", "Q", "CASE"])
            if k == "NOT": return op(t, k, e(t))
            if k in ("AND", "OR", "IMPLIES", "EQUIV"): return op(t, k, e(t), e(t))
            if k in ("EQ", "NE"):
                u = self.type()
                return op(t, k, e(u), e(u))
            if k == "CMP": return op(t, r.choice(["LT", "GT", "LE", "GE"]), e("Int"), e("Int"))
            if k == "IN":
                u = self.type(1)
                return op(t, r.choice(["SET_IN", "SET_NOT_IN"]), e(u), e(("Set", u)))
            if k == "SUB":
                u = ("Set", self.type(1))
                return op(t, "SET_SUBSET_EQ", e(u), e(u))
            if k == "CASE": return op(t, "CASE", e(t), e(t), e(t), e(t))
            return self.quantifier(env, d)
        if t == "Str": return self.leaf(t, env)
        if t[0] == "Set":
            u = t[1]
            ks = ["SET_UNION2", "SET_INTERSECT", "SET_MINUS", "SET_FILTER", "SET_MAP", "SET_ENUM"]
            if d > 1: ks += ["SET_UNARY_UNION"]
            if u == "Int": ks += ["INT_RANGE"] * 3
            if u[0] == "Set": ks += ["SET_POWERSET"]
            if u[0] == "Tup": ks += ["SET_TIMES"]
            if u[0] == "Rec": ks += ["RECORD_SET"]
            k = r.choice(ks)
            if k == "SET_ENUM": return op(t, k, *[e(u, 2) for _ in range(r.randint(1, 3))])
            if k == "INT_RANGE":
                a = r.randint(-2, 3)
                return op(t, k, lit("Int", a), lit("Int", a + r.randint(-1, 3)))
            if k == "SET_UNARY_UNION": return op(t, k, e(("Set", t), 2))
            # The sets below multiply, so they come from small sets.
            if k == "SET_POWERSET": return op(t, k, self.leaf(u, env))
            if k == "SET_TIMES": return op(t, k, *[self.leaf(("Set", x), env) for x in u[1:]])
            if k == "RECORD_SET":
                return op(t, k, *[y for n, x in u[1:] for y in (lit("Str", n), self.leaf(("Set", x), env))])
            if k in ("SET_FILTER", "SET_MAP"):
                x = self.fresh()
                w = u if k == "SET_FILTER" else self.type(1)
                s = e(("Set", w))
                if k == "SET_FILTER": return op(t, k, name(u, x), s, self.ex("Bool", env + [(x, u)], d - 1))
                return op(t, k, self.ex(u, env + [(x, w)], d - 2), name(w, x), s)
            return op(t, k, e(t), e(t))
        if t[0] == "Tup": return op(t, "TUPLE", *[e(x) for x in t[1:]])
        return op(t, "RECORD", *[y for n, x in t[1:] for y in (lit("Str", n), e(x))])

    def quantifier(self, env, d):
        u, x = self.type(1), self.fresh()
        s, p = self.ex(("Set", u), env, d - 1), self.ex("Bool", env + [(x, u)], d - 1)
        return op("Bool", self.r.choice(["EXISTS3", "FORALL3"]), name(u, x), s, p)

    def spec(self):
        r = self.r
        vs = [(f"v{i}", self.type()) for i in range(r.randint(1, 3))]
        prime = lambda n, t: op(t, "PRIME", name(t, n))
        def assign(n, t, target, env):
            if r.random() < .7: return op("Bool", "SET_IN", target, self.ex(("Set", t), env, 2))
            return op("Bool", "EQ", target, self.ex(t, env, 2))
        init = op("Bool", "AND", *[assign(n, t, name(t, n), []) for n, t in vs])
        def action():
            env, wrap = list(vs), None
            if r.random() < .6:
                u, x = self.type(1), self.fresh()
                wrap = (name(u, x), self.ex(("Set", u), env, 2))
                env.append((x, u))
            c = [self.ex("Bool", env, 2)] if r.random() < .6 else []
            for n, t in vs:
                k = r.random()
                if k < .35: c.append(op("Bool", "UNCHANGED", name(t, n)))
                elif k < .45: c.append(op("Bool", "OR", assign(n, t, prime(n, t), env), assign(n, t, prime(n, t), env)))
                elif k < .55:
                    c.append(op("Bool", "IMPLIES", self.ex("Bool", env, 2), assign(n, t, prime(n, t), env)))
                    c.append(assign(n, t, prime(n, t), env))
                elif k < .65:
                    a, b = assign(n, t, prime(n, t), env), assign(n, t, prime(n, t), env)
                    c.append(op("Bool", "IF_THEN_ELSE", self.quantifier(env, 2), a, b))
                else: c.append(assign(n, t, prime(n, t), env))
            b = op("Bool", "AND", *c)
            return op("Bool", "EXISTS3", *wrap, b) if wrap else b
        nxt = op("Bool", "OR", *[action() for _ in range(r.randint(1, 3))])
        inv = self.ex("Bool", vs, r.randint(2, 4))
        if r.random() < .6: inv = op("Bool", "OR", inv, self.ex("Bool", vs, 3))
        return vs, init, nxt, inv

# ---- explicit evaluation. Sets are frozensets, tuples are ("T", ...), records are ("R", (name, value), ...)
class Big(Exception): pass

def ev(e, env, nxt=None):
    t, o, *a = e
    v = lambda x: ev(x, env, nxt)
    if o == "lit": return a[0]
    if o == "name": return env[a[0]]
    if o == "PRIME": return nxt[a[0][2]]
    if o == "UNCHANGED": return nxt[a[0][2]] == env[a[0][2]]
    if o == "LET": return ev(a[2], {**env, a[0]: v(a[1])}, nxt)
    if o == "IF_THEN_ELSE": return v(a[1]) if v(a[0]) else v(a[2])
    if o == "CASE" and t != "Bool":  # as in Apalache, the last arm needs no guard
        for i in range(0, len(a) - 2, 2):
            if v(a[i]): return v(a[i + 1])
        return v(a[-1])
    if o == "CASE": return any(v(a[i]) and v(a[i + 1]) for i in range(0, len(a), 2))
    if o == "CASE_OTHER":
        for i in range(1, len(a), 2):
            if v(a[i]): return v(a[i + 1])
        return v(a[0])
    if o == "AND": return all(v(x) for x in a)
    if o == "OR": return any(v(x) for x in a)
    if o == "NOT": return not v(a[0])
    if o == "IMPLIES": return not v(a[0]) or v(a[1])
    if o in ("EQ", "EQUIV"): return v(a[0]) == v(a[1])
    if o == "NE": return v(a[0]) != v(a[1])
    if o == "LT": return v(a[0]) < v(a[1])
    if o == "LE": return v(a[0]) <= v(a[1])
    if o == "GT": return v(a[0]) > v(a[1])
    if o == "GE": return v(a[0]) >= v(a[1])
    if o == "PLUS": return v(a[0]) + v(a[1])
    if o == "MINUS": return v(a[0]) - v(a[1])
    if o == "MULT": return v(a[0]) * v(a[1])
    if o == "UNARY_MINUS": return -v(a[0])
    if o in ("DIV", "MOD"):  # Euclidean, as in SMT-LIB and Apalache
        x, y = v(a[0]), v(a[1])
        m = x % abs(y)
        return m if o == "MOD" else (x - m) // y
    if o == "SET_IN": return v(a[0]) in v(a[1])
    if o == "SET_NOT_IN": return v(a[0]) not in v(a[1])
    if o == "SET_SUBSET_EQ": return v(a[0]) <= v(a[1])
    if o == "FiniteSets!Cardinality": return len(v(a[0]))
    if o in ("EXISTS3", "FORALL3"):
        q = any if o == "EXISTS3" else all
        return q(ev(a[2], {**env, a[0][2]: x}, nxt) for x in v(a[1]))
    if o == "SET_ENUM": return frozenset(v(x) for x in a)
    if o == "INT_RANGE": return frozenset(range(v(a[0]), v(a[1]) + 1))
    if o == "SET_UNION2": return v(a[0]) | v(a[1])
    if o == "SET_INTERSECT": return v(a[0]) & v(a[1])
    if o == "SET_MINUS": return v(a[0]) - v(a[1])
    if o == "SET_UNARY_UNION": return frozenset(y for x in v(a[0]) for y in x)
    if o == "SET_FILTER": return frozenset(x for x in v(a[1]) if ev(a[2], {**env, a[0][2]: x}, nxt))
    if o == "SET_MAP": return frozenset(ev(a[0], {**env, a[1][2]: x}, nxt) for x in v(a[2]))
    if o == "SET_POWERSET":
        s = list(v(a[0]))
        if len(s) > 8: raise Big
        return frozenset(frozenset(x for i, x in enumerate(s) if b >> i & 1) for b in range(1 << len(s)))
    if o == "SET_TIMES": return frozenset(("T", *x) for x in product(*map(v, a)))
    if o == "RECORD_SET":
        ns = [x[2] for x in a[::2]]
        return frozenset(("R", *zip(ns, x)) for x in product(*map(v, a[1::2])))
    if o == "TUPLE": return ("T", *map(v, a))
    if o == "RECORD": return ("R", *sorted((a[i][2], v(a[i + 1])) for i in range(0, len(a), 2)))
    if o == "FUN_APP":
        f = v(a[0])
        return f[a[1][2]] if f[0] == "T" else dict(f[1:])[a[1][2]]
    if o == "EXCEPT":
        f, i, x = v(a[0]), a[1][2][2], v(a[2])
        if f[0] == "T": return f[:i] + (x,) + f[i + 1:]
        return ("R", *sorted({**dict(f[1:]), i: x}.items()))
    raise ValueError(o)

def successors(e, env, nxt, unprimed):
    """All ways to extend `nxt` so that e holds. e must have the form that Gen.spec makes."""
    t, o, *a = e
    if o == "AND":
        r = [nxt]
        for x in a: r = [n2 for n in r for n2 in successors(x, env, n, unprimed)]
        return r
    if o == "OR" and has_assign(e, unprimed):
        return [n for x in a for n in successors(x, env, nxt, unprimed)]
    if o == "IMPLIES" and has_assign(e, unprimed):
        return ([] if ev(a[0], env, nxt) else [nxt]) + successors(a[1], env, nxt, unprimed)
    if o == "IF_THEN_ELSE" and has_assign(e, unprimed):
        return successors(a[1] if ev(a[0], env, nxt) else a[2], env, nxt, unprimed)
    if o == "EXISTS3" and has_assign(e, unprimed):
        return [n for x in ev(a[1], env, nxt) for n in successors(a[2], {**env, a[0][2]: x}, nxt, unprimed)]
    if o == "UNCHANGED": return [{**nxt, a[0][2]: env[a[0][2]]}]
    if is_assign(e, unprimed):
        n = a[0][2] if unprimed else a[0][2][2]
        v = ev(a[1], env, nxt)
        if n in nxt: return [nxt] if (nxt[n] in v if o == "SET_IN" else nxt[n] == v) else []
        return [{**nxt, n: x} for x in (v if o == "SET_IN" else [v])]
    return [nxt] if ev(e, env, nxt) else []

def is_assign(e, unprimed):
    return e[1] in ("EQ", "SET_IN") and (e[2][1] == "name" and str(e[2][2]).startswith("v") if unprimed else e[2][1] == "PRIME")
def has_assign(e, unprimed):
    return is_assign(e, unprimed) or e[1] == "UNCHANGED" or any(isinstance(x, tuple) and len(x) > 1 and has_assign(x, unprimed) for x in e[2:] if isinstance(x, tuple))

def explicit(spec, length, limit=3000):
    vs, init, nxt, inv = spec
    key = lambda s: tuple(sorted(s.items(), key=lambda x: x[0]))
    def uniq(ss):
        r = list({key(s): s for s in ss}.values())
        if len(r) > limit: raise Big
        return r
    layer = uniq(successors(init, {}, {}, True))
    if not layer: return "empty"
    for step in range(length + 1):
        if not all(ev(inv, s) for s in layer): return ("violation", step)
        if step == length: return "ok"
        layer = uniq(n for s in layer for n in successors(nxt, s, {}, False))
        if not layer: return ("deadlock", step)

# ---- JSON of Apalache's intermediate representation
def js(e):
    t, o, *a = e
    n = lambda ty, k, **kw: {"type": ty if isinstance(ty, str) and "(" in ty else show(ty), "kind": k, **kw}
    if o == "name": return n(t, "NameEx", name=a[0])
    if o == "lit": return n(t, "ValEx", value={"kind": {"Int": "TlaInt", "Bool": "TlaBool", "Str": "TlaStr"}[t], "value": a[0]})
    if o == "LET":
        x, v, b = a
        d = {**decl(x, v), "source": "UNKNOWN"}
        def sub(e):  # a LET name is applied: x()
            if e[1] == "name" and e[2] == x: return (e[0], "OPER_APP", x)
            return tuple(sub(y) if isinstance(y, tuple) and len(y) > 1 and isinstance(y[1], str) and y[1] in OPS else y for y in e)
        return n(t, "LetInEx", decls=[d], body=js(sub(b)))
    if o == "OPER_APP": return n(t, "OperEx", oper=o, args=[{"type": f"(() => {show(t)})", "kind": "NameEx", "name": a[0]}])
    return n(t, "OperEx", oper=o, args=[js(x) for x in a])
OPS = set("""name lit LET OPER_APP PRIME UNCHANGED IF_THEN_ELSE CASE CASE_OTHER AND OR NOT IMPLIES EQ EQUIV NE LT LE GT GE PLUS
MINUS MULT UNARY_MINUS DIV MOD SET_IN SET_NOT_IN SET_SUBSET_EQ FiniteSets!Cardinality EXISTS3 FORALL3 SET_ENUM INT_RANGE SET_UNION2
SET_INTERSECT SET_MINUS SET_UNARY_UNION SET_FILTER SET_MAP SET_POWERSET SET_TIMES RECORD_SET TUPLE RECORD FUN_APP EXCEPT""".split())

def decl(x, body):
    return {"type": f"(() => {show(body[0])})", "kind": "TlaOperDecl", "name": x, "formalParams": [], "isRecursive": False, "body": js(body)}
def module(spec):
    vs, init, nxt, inv = spec
    ds = [{"type": show(t), "kind": "TlaVarDecl", "name": n} for n, t in vs]
    ds += [decl("Init", init), decl("Next", nxt), decl("Inv", inv)]
    def src(j):
        if isinstance(j, dict):
            if "kind" in j and "type" in j: j.setdefault("source", "UNKNOWN")
            for x in j.values(): src(x)
        elif isinstance(j, list):
            for x in j: src(x)
        return j
    return src({"name": "ApalacheIR", "version": "1.0", "description": "https://apalache-mc.org/docs/adr/005adr-json.html",
                "modules": [{"kind": "TlaModule", "name": "Fuzz", "declarations": ds}]})

def from_itf(j):
    if isinstance(j, dict):
        if "#bigint" in j: return int(j["#bigint"])
        if "#set" in j: return frozenset(map(from_itf, j["#set"]))
        if "#tup" in j: return ("T", *map(from_itf, j["#tup"]))
        return ("R", *sorted((k, from_itf(x)) for k, x in j.items()))
    return j

def replay(spec, path, want):
    """Is the trace an execution of the spec that ends in the expected error?"""
    vs, init, nxt, inv = spec
    ss = [{n: from_itf(s[n]) for n, _ in vs} for s in json.load(open(path))["states"]]
    if ss[0] not in successors(init, {}, {}, True): return "the first state is not initial"
    for i, (a, b) in enumerate(zip(ss, ss[1:])):
        if b not in successors(nxt, a, {}, False): return f"step {i + 1} is not possible"
    if want == "violation" and ev(inv, ss[-1]): return "the last state satisfies the invariant"
    return None

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--bin", default="target/release/rapalache")
    p.add_argument("--apalache")
    p.add_argument("--count", type=int, default=500)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--length", type=int, default=3)
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--keep", help="a directory for the specs with a difference")
    a = p.parse_args()
    tmp = tempfile.mkdtemp()
    def one(seed):
        spec = Gen(random.Random(seed)).spec()
        try: want = explicit(spec, a.length)
        except Big: return seed, "too large", None
        f, trace = f"{tmp}/{seed}.json", f"{tmp}/{seed}.itf.json"
        json.dump(module(spec), open(f, "w"))
        opts = ["--inv=Inv", f"--length={a.length}", f]
        try: q = subprocess.run([a.bin, "check", "--timeout=20", f"--out-itf={trace}", *opts], capture_output=True, text=True, timeout=60)
        except subprocess.TimeoutExpired: return seed, "timeout", None
        out = q.stdout.strip().split("\n")[-1]
        kind = want if isinstance(want, str) else want[0]
        got = {0: "ok", 12: "deadlock" if "deadlock" in out else "violation", 75: "unsupported", 124: "unknown"}.get(q.returncode, "failed")
        if got == "failed" and "allows no state" in q.stderr: got = "empty"
        bad = None
        if got in ("unsupported", "unknown"): kind = got
        elif got != kind: bad = f"explicit search says {want}, rapalache {got}: {q.stderr.strip()[-300:]}"
        elif q.returncode == 12:
            n = len(json.load(open(trace))["states"]) - 1
            bad = replay(spec, trace, kind)
            if not bad and n != want[1]: bad = f"the shortest error is after {want[1]} steps, the trace has {n}"
        if a.apalache and not bad and got in ("ok", "violation", "deadlock"):
            d = f"{tmp}/{seed}.out"
            env = {**os.environ, "JVM_ARGS": "-Xmx1g"}
            z = subprocess.run([a.apalache, "check", f"--out-dir={d}", *opts], capture_output=True, text=True, env=env)
            # 255 is a mistake in the input for Apalache. Here, it means one of its limits, such as SUBSET S = {...}.
            if z.returncode == 255: kind += ", refused by Apalache"
            elif z.returncode != q.returncode: bad = f"Apalache exits with {z.returncode}, rapalache with {q.returncode}: " + "".join(l for l in z.stdout.splitlines(True) if " E@" in l)[-300:]
        if bad and a.keep:
            os.makedirs(a.keep, exist_ok=True)
            json.dump(module(spec), open(f"{a.keep}/{seed}.json", "w"))
        if not bad:
            for x in (f, trace):
                if os.path.exists(x): os.remove(x)
        return seed, kind, bad
    n, fails = Counter(), 0
    with ThreadPoolExecutor(a.jobs) as ex:
        for seed, kind, bad in ex.map(one, range(a.seed, a.seed + a.count)):
            n[kind] += 1
            if bad:
                fails += 1
                print(f"seed {seed}: {bad}", flush=True)
    print(dict(n), f"{fails} differences")
    sys.exit(fails > 0)

if __name__ == "__main__":
    main()
