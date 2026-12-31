#!/usr/bin/env python3
"""Puts mistakes into a copy of the code, one at a time, and checks that the tests or the random specs notice each.

Add a mutant here for each new kind of rule. --only=WORD tries only the mutants with this word
in their name. Other arguments are passed on to cargo, such as --features gh-release."""
import os, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

MUTANTS = [  # name, file, old text (its first occurrence), new text
    ("set equality in one direction", "engine", "and([x, self.subset(b, a)?])", "x"),
    ("absent cells hide equal ones", "engine", "for (y, h) in &r {\n                let q = self.equal(x, *y)?;\n                c.push(not(&and([h.clone(), q])));",
     "for (y, _) in &r {\n                let q = self.equal(x, *y)?;\n                c.push(not(&q));"),
    ("a merged set forgets its guards", "engine", "m2.push(m.clone());", "m2.push(t(true)); let _ = m;"),
    ("a merged set repeats its first cell", "engine", "Some((e, m)) = own.get(i)", "Some((e, m)) = own.first()"),
    ("a witness for FORALL", "engine", 'if (o == "EXISTS3") != neg && witness {', "if witness {"),
    ("a witness in the condition of IF", "engine",
     "let c = self.holds(c, env, false, false)?;\n                match c.as_bool() {\n                    Some(true) => return self.holds",
     "let c = self.holds(c, env, false, true)?;\n                match c.as_bool() {\n                    Some(true) => return self.holds"),
    ("CASE ignores the order of its arms", "engine", "before = and([before, not(&g)]);", ""),
    ("a wrong remainder", "engine", '"MOD" => a.modulo(b)', '"MOD" => a.rem(b)'),
    ("invariants are checked only at the start", "checker", "old.get(v) == next.get(v)", "{ let _ = (v, next); true }"),
    ("the next state forgets the condition", "checker", "and([o.clone(), x.cond.clone()])", "o.clone()"),
    ("function equality in one direction", "engine", "c.push(or([not(h)].into_iter().chain(b)));", "let _ = (h, b);"),
    ("function equality ignores the values", "engine", "d.push(and([h.clone(), q.clone(), r]));", "{ let _ = r; d.push(and([h.clone(), q.clone()])); }"),
    ("put keeps the old value", "engine", "let g = and([g, not(&q)]);", "let _ = q;"),
    ("put replaces nothing", "engine", "let mut out = vec![(k, v, t(true))];", "let mut out = vec![];\n                let _ = v;"),
    ("EXCEPT changes all values", "engine", "*w = self.either(&q, new, *w)?;", "{ let _ = q; *w = new; }"),
    ("EXCEPT of a sequence counts from 0", "engine", "let q = eq_int(&k, &Int::from_u64(j as u64 + 1));", "let q = eq_int(&k, &Int::from_u64(j as u64));"),
    ("a merged function forgets its guards", "engine", "s.3.push(and([g.clone(), m.clone()]));\n                    }\n                    rest", "s.3.push(g.clone());\n                    }\n                    rest"),
    ("sequences are equal without the same length", "engine", "let mut c = vec![eq_int(&m, &n)];", "let mut c = vec![t(true)];"),
    ("append always writes at the end", "engine", "*y = self.either(&end, x, *y)?;", "let _ = (end, y);"),
    ("concatenation is off by one", "engine", "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64)));", "gs.push(eq_int(&m, &Int::from_u64((p - j) as u64 + 1)));"),
    ("a slice can have a negative length", "engine", "let len = ite_int(&self.compare(\"LT\", &len, &zero), &zero, &len);", ""),
    ("a fold goes on after the end", "engine", "(x, self.below(i, &n))).collect();", "{ let _ = (i, &n); (x, t(true)) }).collect();"),
    ("a fold over a set counts equal elements twice", "engine", "steps = self.once(es)?;", "steps = es;"),
    ("variants are equal without the same value", "engine", "c.push(or([not(&is), q]));", "let _ = q;"),
    ("VariantFilter takes all", "engine", "es.push((x.1, and([g, self.has_tag(&i, n)])));", "{ let _ = i; es.push((x.1, g)); }"),
    ("a chosen function has values of absent elements", "engine", "gs.push(or([not(&g), h]));\n                            ps.push((k, v, g));\n                        }\n                        None => gs.push(not(&g)),\n                    }\n                }\n                Ok(Some", "let _ = h;\n                            ps.push((k, v, g));\n                        }\n                        None => gs.push(not(&g)),\n                    }\n                }\n                Ok(Some"),
    ("a CHOOSE from nothing has a fixed value", "engine", "return self.anything(&e.ty);", "return self.default(&e.ty);"),
    ("an unknown variant has only the tags of its example", "engine", "for (tag, t) in ts.iter() {", "for (tag, t) in ts.iter().filter(|t| xs.iter().any(|x| *x.0 == *t.0)) {"),
    ("the wrong tag gives the value of another cell", "engine", "self.choose_known(vec![is], vec![x.1], &e.ty)?", "{ let _ = is; x.1 }"),
    ("an empty range removes the state", "engine", "Ok(Some((self.add(V::I(i)), g)))", "{ self.side.push(g.clone()); Ok(Some((self.add(V::I(i)), g))) }"),
    ("an implication forgets one case", "trans", "alternatives(vec![not(&a[0]), a[1].clone()])", "alternatives(vec![a[1].clone()])"),
]

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tmp = tempfile.mkdtemp()
fast = ["--release", "--config", "profile.release.debug=0", "--config", "profile.release.opt-level=1", *(a for a in sys.argv[1:] if not a.startswith("--only="))]
for a in sys.argv[1:]:
    if a.startswith("--only="): MUTANTS = [m for m in MUTANTS if a[7:] in m[0]]

def work(jobs):
    """Tries mutants one after the other in a copy of its own."""
    d = tempfile.mkdtemp(dir=tmp)
    for x in ("Cargo.toml", "Cargo.lock", "src", "tests"):
        (shutil.copytree if os.path.isdir(f"{root}/{x}") else shutil.copy)(f"{root}/{x}", f"{d}/{x}")
    run = lambda *a: subprocess.run(a, cwd=d, capture_output=True, text=True)
    missed = 0
    for name, file, old, new in jobs:
        path = f"{d}/src/{file}.rs"
        src = open(path).read()
        if old not in src: result = "OUTDATED, no such code"
        else:
            open(path, "w").write(src.replace(old, new, 1))
            b = run("cargo", "build", *fast)
            if b.returncode: result = "OUTDATED, does not compile"
            elif run("cargo", "test", *fast).returncode: result = "noticed by the tests"
            elif run("python3", "tests/fuzz/fuzz.py", "--count=1500", "--seed=50000", "--jobs=2").returncode: result = "noticed by random specs"
            else: result = "MISSED"
            open(path, "w").write(src)
        print(f"{result:28}{name}", flush=True)
        missed += not result.startswith("noticed")
    return missed

n = max(1, (os.cpu_count() or 2) // 2)
with ThreadPoolExecutor(n) as p: missed = sum(p.map(work, [MUTANTS[i::n] for i in range(n)]))
shutil.rmtree(tmp)
sys.exit(missed > 0)
