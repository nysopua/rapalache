//! Finds out which modules of a .qnt file can be checked, with the help of `quint`.
//!
//! Many files have the state machine in another module than the one with the name of the file, or define it for
//! CONSTANTS that only another module sets. Which one is meant cannot be known. So all of them are checked, and it is
//! only "no error" if none of them has one.

use rapalache::checker::{check, Options, Outcome};
use rapalache::ir::{self, Def, Error, Module};
use std::collections::HashMap;
use std::path::Path;
use std::process::Command;
use std::rc::Rc;

/// The name that `quint compile` gives to all of --temporal together.
pub const TEMPORAL: &str = "q::temporalProps";

/// What the command line says about a .qnt file.
pub struct Spec {
    pub file: String,
    pub main: Option<String>,
    pub init: Option<String>,
    pub next: Option<String>,
}

/// The result for one module.
pub struct Checked {
    pub module: String,
    pub init: String,
    pub next: String,
    /// Whether there was an invariant or a temporal property, or only deadlocks.
    pub inv: bool,
    pub result: Result<Outcome, Error>,
}

/// Why a module was not checked.
pub struct Skipped {
    pub module: String,
    pub why: String,
    /// What to say if there is nothing else to check.
    pub error: Error,
}

pub struct Report {
    pub checked: Vec<Checked>,
    pub skipped: Vec<Skipped>,
    /// Modules after a violation, which ends the search.
    pub left: Vec<String>,
}

enum Tried {
    Checked(Checked),
    Skipped(Skipped),
}

fn quint(args: &[String]) -> Result<Vec<u8>, String> {
    let quint = std::env::var("QUINT").unwrap_or_else(|_| "quint".into());
    let r = Command::new(&quint).args(args).output();
    let r = r.map_err(|e| format!("Cannot run {quint}, which reads .qnt files: {e}"))?;
    if !r.status.success() {
        return Err(format!("{quint} {} failed:\n{}", args[0], String::from_utf8_lossy(&r.stderr).trim_end()));
    }
    Ok(r.stdout)
}

/// Runs `quint compile`, or the program in the environment variable QUINT.
fn compile(s: &Spec, module: &str, init: &str, next: &str, opt: &Options) -> Result<String, String> {
    let mut a = vec!["compile".to_string(), "--target=json".into()];
    a.extend([format!("--main={module}"), format!("--init={init}"), format!("--step={next}")]);
    let inv = &opt.inv;
    if !inv.is_empty() {
        a.push(format!("--invariant={}", inv.iter().map(|i| format!("({i})")).collect::<Vec<_>>().join(" and ")));
    }
    if !opt.temporal.is_empty() {
        a.push(format!("--temporal={}", opt.temporal.join(",")));
    }
    a.push(s.file.clone());
    String::from_utf8(quint(&a)?).map_err(|e| e.to_string())
}

/// The modules that the file itself defines, without those that it imports from other files.
fn modules(file: &str) -> Result<Vec<String>, String> {
    // A new directory, so that nobody else can have put something into it.
    let time = std::time::UNIX_EPOCH.elapsed().map_or(0, |t| t.as_nanos());
    let dir = std::env::temp_dir().join(format!("rapalache-parse-{}-{time}", std::process::id()));
    std::fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let (out, map) = (dir.join("out.json"), dir.join("map.json"));
    let args = [
        "parse".into(),
        format!("--out={}", out.display()),
        format!("--source-map={}", map.display()),
        file.to_string(),
    ];
    let read = |p: &Path| -> Result<serde_json::Value, String> {
        let s = std::fs::read_to_string(p).map_err(|e| format!("quint parse wrote no {}: {e}", p.display()))?;
        ir::json(&s).map_err(|e| format!("{}: {e}", p.display()))
    };
    let r = quint(&args).and_then(|_| Ok((read(&out)?, read(&map)?)));
    let _ = std::fs::remove_dir_all(&dir);
    let (parsed, map) = r?;
    let real = |p: &str| std::fs::canonicalize(p).ok();
    let mut found = vec![];
    for m in parsed["modules"].as_array().ok_or("quint parse gave no modules")? {
        let name = m["name"].as_str().ok_or("a module without a name")?;
        // The place of a module: [file, start, end]
        let source = &map["map"][m["id"].to_string()][0];
        let source = map["sourceIndex"][source.to_string()].as_str();
        let source = source.ok_or_else(|| format!("quint does not say where the module {name} is"))?;
        if real(source).is_some() && real(source) == real(file) {
            found.push(name.to_string());
        }
    }
    Ok(found)
}

/// The name that `quint verify` gives to the inductive invariant.
const INDUCTIVE: &str = "q::inductiveInv";

/// Reads what `quint compile` gave for a module, and `other`, which is the same module with the inductive invariant
/// instead of the others, because `quint compile` has no option for it. The result has both.
fn read_both(json: &str, other: &str) -> Result<Module, Error> {
    // Each has only the definitions that it needs. What has the same name must be the same, up to the numbers of the nodes.
    let (a, b) = (declarations(json)?, declarations(other)?);
    let same = |n: &String| n == "q::inv" || a.get(n).is_none_or(|x| *x == b[n]);
    if let Some(n) = b.keys().find(|n| !same(n)) {
        return Err(Error::Input(format!("quint compiles {n} in two different ways")));
    }
    let (mut m, other) = (ir::read_module(json)?, ir::read_module(other)?);
    let mut found = false;
    for d in other.defs {
        if &*d.name == "q::inv" {
            found = true;
            m.defs.push(Rc::new(Def { name: INDUCTIVE.into(), ..(*d).clone() }));
        } else if !a.contains_key(&*d.name) {
            m.defs.push(d);
        }
    }
    for (all, more) in [(&mut m.vars, other.vars), (&mut m.consts, other.consts)] {
        all.extend(more.into_iter().filter(|x| !a.contains_key(&**x)));
    }
    // An ASSUME has no name here. A second time does no harm.
    m.assumes.extend(other.assumes);
    if found { Ok(m) } else { Err(Error::Input("quint compile left out the inductive invariant".into())) }
}

/// The declarations of the main module by their names, without the numbers of the nodes.
fn declarations(json: &str) -> Result<HashMap<String, serde_json::Value>, Error> {
    fn strip(j: &mut serde_json::Value) {
        match j {
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            serde_json::Value::Object(o) => {
                o.remove("id");
                o.values_mut().for_each(strip);
            }
            _ => (),
        }
    }
    let mut j = ir::json(json).map_err(|e| Error::Input(e.to_string()))?;
    let main = j["main"].clone();
    let modules = j["modules"].as_array_mut().and_then(|ms| ms.iter_mut().find(|m| m["name"] == main));
    let ds = modules.and_then(|m| m["declarations"].as_array_mut());
    let ds = ds.ok_or_else(|| Error::Input("the output of quint compile has no main module".into()))?;
    for d in ds.iter_mut() {
        strip(d);
        // Notes about where the definition comes from. They depend on who uses it, and nothing reads them here.
        if let Some(o) = d.as_object_mut() {
            ["importedFrom", "hidden", "namespaces", "depth", "doc"].iter().for_each(|k| drop(o.remove(*k)));
        }
    }
    Ok(ds.iter().filter_map(|d| Some((d["name"].as_str()?.to_string(), d.clone()))).collect())
}

/// Checks a module with `init` and `step`, or with `Init` and `Next` if it does not have both of them.
/// `usual` says that everybody expects this module, so that only other names are worth a message.
fn try_module(s: &Spec, module: &str, usual: bool, opt: &Options) -> Tried {
    let skipped = |why: String, error| Tried::Skipped(Skipped { module: module.into(), why, error });
    let mut missing: Vec<String> = vec![];
    let mut first = None;
    for (i, n) in [("init", "step"), ("Init", "Next")] {
        let (init, next) = (s.init.as_deref().unwrap_or(i), s.next.as_deref().unwrap_or(n));
        let checked = |inv, result| {
            Tried::Checked(Checked { module: module.into(), init: init.into(), next: next.into(), inv, result })
        };
        let json = match compile(s, module, init, next, opt) {
            Ok(j) => j,
            Err(e) => {
                let absent = [init, next].into_iter().find(|x| e.contains(&format!("[QNT404] Name '{x}' not found")));
                if let Some(x) = absent {
                    if !missing.iter().any(|m| m == x) {
                        missing.push(x.into());
                    }
                    first.get_or_insert(e);
                    if s.init.is_some() && s.next.is_some() {
                        break;
                    }
                    continue;
                }
                if e.contains(&format!("module {module} does not exist")) {
                    return skipped("the file has no such module".into(), Error::Input(e));
                }
                return checked(true, Err(Error::Input(e)));
            }
        };
        let m = match &opt.inductive {
            None => ir::read_module(&json),
            Some(i) => compile(s, module, init, next, &Options { inv: vec![i.clone()], temporal: vec![], ..opt.clone() })
                .map_err(Error::Input)
                .and_then(|other| read_both(&json, &other)),
        };
        let m = match m {
            Ok(m) => m,
            Err(e) => return checked(true, Err(e)),
        };
        // `quint compile` gives these names to what it was told to check.
        let mut o = Options { init: "q::init".into(), next: "q::step".into(), inv: vec![], temporal: vec![], ..opt.clone() };
        o.inductive = opt.inductive.as_ref().map(|_| INDUCTIVE.into());
        if m.defs.iter().any(|d| &*d.name == "q::inv") {
            o.inv = vec!["q::inv".into()];
        }
        if m.defs.iter().any(|d| &*d.name == TEMPORAL) {
            o.temporal = vec![TEMPORAL.into()];
        }
        if !usual || !missing.is_empty() {
            println!("Checking module {module} with --init={init} --step={next}");
        }
        let properties = !o.inv.is_empty() || !o.temporal.is_empty();
        return match check(&m, &o) {
            Err(e @ Error::Input(_)) if !m.consts.is_empty() && opt.cinit.is_none() => {
                // Without a constant in what is checked, or in an ASSUME, the mistake is another one.
                let used = m.constants_of(&["q::init", "q::step", "q::inv", TEMPORAL, INDUCTIVE]);
                if used.is_empty() {
                    return checked(properties, Err(e));
                }
                skipped(format!("no value for the constants {}", used.join(", ")), e)
            }
            r => checked(properties, r),
        };
    }
    let why = format!("quint finds no {}", missing.join(" and no "));
    skipped(why, Error::Input(first.unwrap_or_default()))
}

/// Checks the module of `--main`. Without it, this is the only module of the file, or the one with the name of the file,
/// as `quint` does it. If there is no such module in the file, or nothing to check in it, all others are checked.
pub fn check_file(s: &Spec, opt: &Options) -> Result<Report, String> {
    let mut r = Report { checked: vec![], skipped: vec![], left: vec![] };
    let mut own = if s.main.is_some() { vec![] } else { modules(&s.file)? };
    let stem = Path::new(&s.file).file_name().and_then(|n| n.to_str()).unwrap_or("");
    let stem = stem.strip_suffix(".qnt").unwrap_or(stem);
    let main = match (&s.main, own.as_slice()) {
        (Some(m), _) => Some(m.clone()),
        (None, [only]) => Some(only.clone()),
        // `quint` would also take a module of another file that has this name.
        (None, _) => own.iter().find(|m| *m == stem).cloned(),
    };
    if let Some(main) = main {
        own.retain(|m| *m != main);
        match try_module(s, &main, true, opt) {
            Tried::Checked(c) => {
                r.checked.push(c);
                return Ok(r);
            }
            Tried::Skipped(x) => r.skipped.push(x),
        }
    }
    let mut rest = own.into_iter();
    for m in rest.by_ref() {
        match try_module(s, &m, false, opt) {
            Tried::Skipped(x) => r.skipped.push(x),
            Tried::Checked(c) => {
                let stop = matches!(c.result, Ok(Outcome::Violation(..) | Outcome::Deadlock(_)));
                r.checked.push(c);
                if stop {
                    break;
                }
            }
        }
    }
    r.left = rest.collect();
    Ok(r)
}
