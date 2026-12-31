#!/usr/bin/env python3
"""Puts mistakes into a copy of the code, one at a time, and checks that the tests or the random specs notice each.

Add a mutant here for each new kind of rule. Arguments are passed on to cargo, such as --features gh-release."""
import os, shutil, subprocess, sys, tempfile

MUTANTS = [  # name, file, old text (its first occurrence), new text
    ("set equality in one direction", "engine", "and([x, self.subset(b, a)?])", "x"),
    ("Cardinality counts absent cells", "engine", "c.push(not(&and([h.clone(), q])));", "c.push(not(&q));"),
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
    ("an implication forgets one case", "trans", "alternatives(vec![not(&a[0]), a[1].clone()])", "alternatives(vec![a[1].clone()])"),
]

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
tmp = tempfile.mkdtemp()
for x in ("Cargo.toml", "Cargo.lock", "src", "tests"):
    (shutil.copytree if os.path.isdir(f"{root}/{x}") else shutil.copy)(f"{root}/{x}", f"{tmp}/{x}")
fast = ["--release", "--config", "profile.release.debug=0", "--config", "profile.release.opt-level=1", *sys.argv[1:]]
run = lambda *a: subprocess.run(a, cwd=tmp, capture_output=True, text=True)
missed = 0
for name, file, old, new in MUTANTS:
    path = f"{tmp}/src/{file}.rs"
    src = open(path).read()
    if old not in src: sys.exit(f"{name}: src/{file}.rs has changed, so update this mutant")
    open(path, "w").write(src.replace(old, new, 1))
    b = run("cargo", "build", *fast)
    if b.returncode: sys.exit(f"{name}: does not compile\n{b.stderr[-2000:]}")
    by = None
    if run("cargo", "test", *fast).returncode: by = "the tests"
    elif run("python3", "tests/fuzz/fuzz.py", "--count=1000", "--seed=50000").returncode: by = "random specs"
    print(f"{'noticed by ' + by if by else 'MISSED':28}{name}", flush=True)
    missed += by is None
    open(path, "w").write(src)
shutil.rmtree(tmp)
sys.exit(missed > 0)
