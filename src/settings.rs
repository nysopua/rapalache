//! Options from a configuration file of Apalache (`--config-file`), and its tuning options.
//! An option that could change the answer is never dropped: it is used, or refused.

use rapalache::ir::Error;
use serde::de::{Deserializer, Error as _, MapAccess, Visitor};
use serde::Deserialize;
use serde_json::value::RawValue;
use serde_json::Value as J;
use std::path::PathBuf;

/// The keys of an object, with the text of their values. A key that is there twice is an error, while `serde_json` would take the last one.
struct Object(Vec<(String, Box<RawValue>)>);

impl<'de> Deserialize<'de> for Object {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Keys;
        impl<'de> Visitor<'de> for Keys {
            type Value = Object;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("an object")
            }
            fn visit_map<A: MapAccess<'de>>(self, mut m: A) -> Result<Object, A::Error> {
                let mut all: Vec<(String, Box<RawValue>)> = vec![];
                while let Some(k) = m.next_key::<String>()? {
                    if all.iter().any(|x| x.0 == k) {
                        return Err(A::Error::custom(format!("the key {k} is there twice")));
                    }
                    all.push((k, m.next_value()?));
                }
                Ok(Object(all))
            }
        }
        d.deserialize_map(Keys)
    }
}

/// The file that Apalache would take if no `--config-file` says which one.
pub fn default_file() -> Option<String> {
    if let Some(f) = std::env::var_os("CONFIG_FILE") {
        return Some(f.to_string_lossy().into_owned());
    }
    let home = std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".tlaplus/apalache.json"));
    let found = [Some(PathBuf::from(".apalache.json")), home].into_iter().flatten().find(|f| f.exists())?;
    Some(found.to_string_lossy().into_owned())
}

/// The options that a file stands for, such as `--length=5`. The spec is the last one, without `--`.
/// An empty list of invariants is `--inv-none`, which is not an option of the command line, and `--temporal-none` the same for temporal properties.
pub fn read(file: &str) -> Result<Vec<String>, Error> {
    let input = |m: String| Error::Input(format!("{file}: {m}"));
    if file.ends_with(".cfg") {
        return Err(input("--config-file needs JSON. For a configuration file of TLC, use --config".into()));
    }
    let text = std::fs::read_to_string(file).map_err(|e| Error::Input(format!("Cannot read {file}: {e}")))?;
    options(&text).map_err(|e| match e {
        Error::Input(m) => input(m),
        e => e,
    })
}

fn bad(m: String) -> Error {
    Error::Input(m)
}

fn object(text: &str) -> Result<Vec<(String, Box<RawValue>)>, Error> {
    serde_json::from_str::<Object>(text).map(|o| o.0).map_err(|e| bad(e.to_string()))
}

fn options(text: &str) -> Result<Vec<String>, Error> {
    let (mut all, mut spec) = (vec![], None);
    for (k, v) in object(text)? {
        match &*k {
            "checker" => {
                for (k, v) in object(v.get())? {
                    checker(&k, &v, &mut all)?;
                }
            }
            "source" => match json(&v)? {
                J::String(s) if s.starts_with('-') => spec = Some(format!("./{s}")),
                J::String(s) => spec = Some(path(&s)),
                _ => return Err(Error::Unsupported("a source that is not the name of a file".into())),
            },
            "features" => {
                if let Some(f) = names(&k, &v)?.iter().find(|f| f.as_str() != "rows" && f.as_str() != "no-rows") {
                    return Err(bad(format!("there is no feature {f}")));
                }
            }
            // They say how to work or what to write, not what to check.
            "debug" | "smtprof" | "write-intermediate" | "profiling" => _ = flag(&k, &v)?,
            "out-dir" | "run-dir" | "output" => _ = string(&k, &v)?,
            "typechecker" | "server" | "tracee" => {
                let known = ["typechecker.infer-poly", "server.port", "server.server-type", "tracee.trace", "tracee.expressions"];
                for (x, _) in object(v.get())? {
                    let name = format!("{k}.{x}");
                    if !known.contains(&&*name) {
                        return Err(unknown(&name));
                    }
                }
            }
            _ => return Err(unknown(&k)),
        }
    }
    all.extend(spec);
    Ok(all)
}

fn checker(k: &str, v: &RawValue, all: &mut Vec<String>) -> Result<(), Error> {
    match k {
        "init" | "next" | "cinit" | "view" => all.push(format!("--{k}={}", string(k, v)?)),
        "config" => all.push(format!("--config={}", path(&string(k, v)?))),
        "inv" | "temporal" => {
            all.extend(names(k, v)?.iter().map(|n| format!("--{k}={n}")));
            // An empty list replaces that of a configuration file of TLC.
            if json(v)? == J::Array(vec![]) {
                all.push(format!("--{k}-none"));
            }
        }
        "length" | "max-error" | "timeout-smt" => match json(v)?.as_u64() {
            Some(n) => all.push(format!("--{k}={n}")),
            None => return Err(bad(format!("{k} needs a number"))),
        },
        "no-deadlock" => all.push(format!("--no-deadlock={}", flag(k, v)?)),
        "tuning" => {
            for (k, v) in object(v.get())? {
                tuning(&k, &string(&k, &v)?)?;
            }
        }
        // They choose the way to the answer.
        "discard-disabled" => _ = flag(k, v)?,
        "algo" => one_of(k, &string(k, v)?, &["incremental", "offline", "remote"])?,
        "smt-solver" => one_of(k, &string(k, v)?, &["z3", "cvc5"])?,
        "smt-encoding" => one_of(k, &string(k, v)?, &["oopsla19", "arrays", "funArrays"])?,
        _ => return Err(unknown(&format!("checker.{k}"))),
    }
    Ok(())
}

fn one_of(k: &str, v: &str, all: &[&str]) -> Result<(), Error> {
    if all.contains(&v) { Ok(()) } else { Err(bad(format!("{k} has to be one of {}", all.join(", ")))) }
}

fn unknown(k: &str) -> Error {
    bad(format!("unknown key {k}"))
}

fn json(v: &RawValue) -> Result<J, Error> {
    serde_json::from_str(v.get()).map_err(|e| bad(e.to_string()))
}

fn string(k: &str, v: &RawValue) -> Result<String, Error> {
    match json(v)? {
        J::String(s) if !s.is_empty() => Ok(s),
        _ => Err(bad(format!("{k} needs a string"))),
    }
}

fn flag(k: &str, v: &RawValue) -> Result<bool, Error> {
    json(v)?.as_bool().ok_or_else(|| bad(format!("{k} needs true or false")))
}

fn names(k: &str, v: &RawValue) -> Result<Vec<String>, Error> {
    let name = |x: &J| x.as_str().filter(|x| !x.is_empty() && !x.contains(',')).map(String::from);
    let all = json(v)?.as_array().and_then(|a| a.iter().map(name).collect());
    all.ok_or_else(|| bad(format!("{k} needs a list of names")))
}

/// Apalache replaces a `~` at the start.
fn path(p: &str) -> String {
    match (p.strip_prefix('~'), std::env::var("HOME")) {
        (Some(rest), Ok(home)) if rest.is_empty() || rest.starts_with('/') => home + rest,
        _ => p.into(),
    }
}

/// `--tuning-options=k1=v1:k2=v2`
pub fn tuning_options(text: &str) -> Result<(), Error> {
    text.split(':').try_for_each(|o| match o.split_once('=') {
        Some((k, v)) => tuning(k.trim(), v.trim()),
        None => Err(bad(format!("--tuning-options needs KEY=VALUE, and not {o}"))),
    })
}

/// A properties file of Java. A line that this reads in another way than Java has a key that is unknown here.
pub fn tuning_file(file: &str) -> Result<(), Error> {
    let text = std::fs::read_to_string(file).map_err(|e| bad(format!("Cannot read {file}: {e}")))?;
    let lines = text.split(['\n', '\r']).map(str::trim).filter(|l| !l.is_empty() && !l.starts_with(['#', '!']));
    lines.into_iter().try_for_each(|l| {
        let (k, v) = l.split_once(['=', ':']).unwrap_or((l, ""));
        tuning(k.trim(), v.trim())
    })
}

/// Most of them change how Apalache or its solver finds the answer, so they have no meaning here. Those that leave something out are refused.
fn tuning(k: &str, v: &str) -> Result<(), Error> {
    match k {
        "search.transitionFilter" | "search.invariantFilter" => {
            Err(Error::Unsupported(format!("the tuning option {k}, since rapalache has other numbers for transitions and invariants")))
        }
        "search.invariant.mode" => one_of(k, v, &["before", "after"]),
        "search.outputTraces" | "smt.randomSeed" | "rewriter.shortCircuit" => Ok(()),
        _ if (k.starts_with("z3.") || k.starts_with("cvc5.")) && !k.contains(char::is_whitespace) => Ok(()),
        _ => Err(bad(format!("unknown tuning option {k}"))),
    }
}
