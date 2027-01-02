//! Random ways to put Quint modules together: imports, exports, instances inside of each other, and an `assume` in some of them.
//! What is right follows from how they are made: each instance has variables and constants of its own.

use crate::gen::Random;
use crate::{run, tail};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

/// How a module calls the three things that `counter` has: to start with a number, to keep it, and its value.
type Names = [String; 3];

struct Made {
    text: String,
    r: Random,
    modules: usize,
    /// Is each `assume` true?
    fine: bool,
}

fn prefix(p: &str, names: &Names) -> Names {
    names.clone().map(|n| format!("{p}::{n}"))
}

impl Made {
    fn fresh(&mut self, what: &str) -> String {
        self.modules += 1;
        format!("{what}{}", self.modules)
    }

    /// The line that takes the names from a module, and the names afterwards
    fn import(&mut self, module: &str, names: &Names) -> (String, Names) {
        let way = self.r.range(0, 3);
        self.import_as(module, names, way)
    }
    /// The same inside of a module with constants. There, `quint compile` mostly fails for an `import` with a name.
    fn import_inside(&mut self, module: &str, names: &Names) -> (String, Names) {
        let way = self.r.pick(&[0, 2, 2, 2, 2, 2, 0, 2, 2, 1]);
        self.import_as(module, names, way)
    }
    fn import_as(&mut self, module: &str, names: &Names, way: i64) -> (String, Names) {
        match way {
            0 if names.iter().all(|n| !n.contains("::")) => {
                (names.iter().map(|n| format!("import {module}.{n}\n  ")).collect(), names.clone())
            }
            1 => {
                let p = self.fresh("i");
                (format!("import {module} as {p}"), prefix(&p, names))
            }
            _ => (format!("import {module}.*"), names.clone()),
        }
    }

    fn wrap(&mut self, names: &Names, start: &str) -> (String, Names) {
        let new = ["first", "again", "now"].map(|n| self.fresh(n));
        let [s, k, v] = names;
        let params = if start == "n" { "(n)" } else { "" };
        let text = format!("  action {}{params} = {s}({start})\n  action {} = {k}\n  val {} = {v}\n", new[0], new[1], new[2]);
        (text, new)
    }

    /// Passes on what a module has through up to two others.
    fn pass(&mut self, mut module: String, mut names: Names) -> (String, Names) {
        for _ in 0..self.r.pick(&[0, 0, 1, 1, 2]) {
            let m = self.fresh("pass");
            let (import, inside) = self.import(&module, &names);
            let (rest, outside) = match import.split_once(" as ") {
                // `quint compile` often fails for an `export` with a name.
                Some(_) if self.r.chance(0.7) => self.wrap(&inside, "n"),
                None if self.r.chance(0.5) => self.wrap(&inside, "n"),
                Some((_, p)) => (format!("  export {module} as {p}\n"), inside),
                None => (format!("  export {module}.*\n"), names.clone()),
            };
            let assume = self.assume(None);
            self.text += &format!("module {m} {{\n  {import}\n{rest}{assume}}}\n");
            (module, names) = (m, outside);
        }
        (module, names)
    }

    /// Sometimes an `assume`, for a constant with a value
    fn assume(&mut self, constant: Option<(&str, i64)>) -> String {
        if !self.r.chance(0.5) {
            return String::new();
        }
        let (n, value) = constant.unwrap_or(("3", 3));
        let by = self.r.pick(&[0, 1, 2, 2, 2, 2, 2, 2, 2, 2]);
        let (e, holds) = match self.r.range(0, 9) {
            0..=3 => (format!("{n} > {}", value + 1 - by), by > 1),
            4..=6 => (format!("Set({n}, 1).contains({})", value + by / 2 - 1), by == 2),
            // With -3 or -4 for the result, depending on how to round
            7 | 8 if self.r.chance(0.3) => (format!("({n} - {}) / 2 > -4", value + 7), false),
            7 | 8 => (format!("({n} - {}) / 2 > {}", value + 7, -3 - by), by > 1),
            // rapalache does not support it.
            _ => (format!("Int.{}(i => i > {n})", if by > 0 { "exists" } else { "forall" }), by > 0),
        };
        self.fine &= holds;
        format!("  assume {} = {e}\n", self.fresh("a"))
    }
}

/// `one`, with other modules in place of those that Quint itself refuses. That is a third of them, and it says nothing about rapalache.
pub fn check(quint: &str, bin: &str, dir: &Path, seed: u64) -> (String, Option<String>) {
    let (_, r) = (0..4).map(|n| (n, one(quint, bin, dir, seed + (n << 40)))).find(|(n, r)| *n == 3 || r.0 != QUINT_REFUSES).unwrap();
    r
}

pub const QUINT_REFUSES: &str = "a mistake to Quint";
pub const ADDED_VARIABLE: &str = "a variable that Quint adds";

fn one(quint: &str, bin: &str, dir: &Path, seed: u64) -> (String, Option<String>) {
    let mut g = Made { text: String::new(), r: Random::new(seed), modules: 0, fine: true };
    g.text += "module counter {\n  var x: int\n  action startAt(n) = x' = n\n  action keep = x' = x\n  val cur = x\n}\n";
    let counter = ["startAt", "keep", if g.r.chance(0.5) { "x" } else { "cur" }].map(String::from);
    let (base, names) = g.pass("counter".into(), counter.clone());
    let (proto_base, inside) = if g.r.chance(0.5) { (base.clone(), names.clone()) } else { g.pass("counter".into(), counter) };

    // Each instance: how `main` imports it, and what has to be the value of its variable
    let (mut imports, mut parts) = (vec![], vec![]);
    let (import, seen) = g.import_inside(&proto_base, &inside);
    let (wrapped, mut proto) = g.wrap(&seen, "N");
    // An `assume` of a module that nothing uses would not count.
    let plain = g.r.chance(0.8) || proto_base != base;
    let n = g.r.range(4, 6);
    let more = if g.r.chance(0.5) { 1 } else { 0 };
    let inner = n + more;
    let held = g.r.chance(0.5);
    let names_of_base = names.clone();
    let assume = g.assume(Some(("N", if held { inner } else { n })));
    g.text += &format!("module proto {{\n  const N: int\n  {import}\n{wrapped}{assume}}}\n");
    if held {
        let named = g.r.chance(0.5);
        let names = if named { prefix("p", &proto) } else { proto.clone() };
        // The names are without an argument here.
        let new = ["hfirst", "hagain", "hnow"].map(String::from);
        let assume = g.assume(Some(("Q", n)));
        // The holder can also have the variable of the counter itself, and not only that of its instance.
        let (own, start, keep, seen) = if g.r.chance(0.6) {
            let direct = ["startAt", "keep", "x"].map(String::from);
            let (import, own) = if g.r.chance(0.6) { g.import_inside("counter", &direct) } else { g.import_inside(&base, &names_of_base) };
            let all = |a: &str, b: String| format!("all {{ {a}, {b} }}");
            (format!("  {import}\n"), all(&names[0], format!("{}(0)", own[0])), all(&names[1], own[1].clone()), format!("if ({} == 0) {} else -1", own[2], names[2]))
        } else {
            (String::new(), names[0].clone(), names[1].clone(), names[2].clone())
        };
        g.text += &format!(
            "module holder {{\n  const Q: int\n{own}  import proto(N = Q + {more}){}\n  action {} = {}\n  action {} = {}\n  val {} = {}\n{assume}}}\n",
            if named { " as p" } else { ".*" },
            new[0],
            start,
            new[1],
            keep,
            new[2],
            seen
        );
        proto = new;
    }
    let value = if held { inner } else { n };
    let module = if held { format!("holder(Q = {n})") } else { format!("proto(N = {n})") };
    if g.r.chance(0.6) {
        imports.push(format!("import {module}.*"));
        parts.push((proto.clone(), String::new(), value));
    } else {
        imports.push(format!("import {module} as one"));
        parts.push((prefix("one", &proto), String::new(), value));
    }
    if g.r.chance(0.3) {
        // The same value, so that what holds for the constants of the first one holds here, too
        imports.push(format!("import {module} as two"));
        parts.push((prefix("two", &proto), String::new(), value));
    }
    if plain {
        let (import, own) = g.import(&base, &names);
        imports.push(import);
        parts.push((own, "(0)".into(), 0));
    }
    // An `assume` about a constant of another module that has no value. So nothing says if it holds.
    let open = g.r.chance(0.15);
    if open {
        g.text += "module free {\n  const M: int\n  pure val m = M\n}\nmodule between {\n  import free.*\n  assume low = 1 < m\n  pure val one = 1\n}\n";
        imports.push("import between.*".into());
    }
    if g.r.chance(0.5) {
        imports.reverse();
    }
    let assume = g.assume(None);
    let all = |f: &dyn Fn(&(Names, String, i64)) -> String, between: &str| parts.iter().map(f).collect::<Vec<_>>().join(between);
    let init = all(&|p| format!("{}{}", p.0[0], p.1), ", ");
    let step = all(&|p| p.0[1].clone(), ", ");
    let right = all(&|p| format!("{} == {}", p.0[2], p.2), " and ");
    g.text += &format!(
        "module main {{\n  {}\n{assume}  action init = all {{ {init} }}\n  action step = all {{ {step} }}\n  val right = {right}\n  val wrong = not(right)\n}}\n",
        imports.join("\n  ")
    );

    let file = dir.join(format!("modules-{seed}-{}.qnt", std::process::id()));
    std::fs::write(&file, &g.text).unwrap();
    let inv = if g.r.chance(0.5) { "right" } else { "wrong" };
    let mut c = Command::new(bin);
    let mut path = Path::new(quint).parent().unwrap().as_os_str().to_owned();
    path.push(":");
    path.push(std::env::var_os("PATH").unwrap_or_default());
    c.args(["check", "--quiet", "--main=main", "--length=1", &format!("--inv={inv}")]).arg(&file).env("PATH", path);
    let Some(q) = run(&mut c, Duration::from_secs(60)) else { return ("timeout".into(), None) };
    let why = String::from_utf8_lossy(&q.stderr).into_owned() + &String::from_utf8_lossy(&q.stdout);
    let conflict = why.contains("QNT");
    let (kind, wrong) = match (q.status.code(), inv) {
        (Some(75), _) => ("refused", None),
        // Quint itself refuses some of them, as two things with the same name.
        (Some(255), _) if conflict => (QUINT_REFUSES, None),
        // `quint compile` adds a variable that nothing uses. That is rare, and a mistake of rapalache could look the same.
        (Some(255), _) if why.contains("no value is assigned to") => (ADDED_VARIABLE, None),
        (Some(255), _) if !g.fine => ("a false assume", None),
        (Some(0), _) if !g.fine => ("", Some("an assume is false")),
        (Some(0), _) if open => ("", Some("an assume has no result")),
        (Some(0), "right") => ("ok", None),
        (Some(12), "wrong") => ("violation", None),
        (Some(0), _) => ("", Some("the invariant is false")),
        (Some(12), _) => ("", Some("the invariant is true")),
        _ => ("failed", Some("no result")),
    };
    let bad = wrong.map(|w| format!("{} --main=main --inv={inv}: {w}, rapalache ends with {}: {}", file.display(), q.status, tail(why.as_bytes())));
    if bad.is_none() {
        let _ = std::fs::remove_file(file);
    }
    (if wrong.is_some() { "wrong" } else { kind }.into(), bad)
}
