//! Compares rapalache with two references on random specs.
//!
//! 1. The explicit-state search in `search.rs`, which knows nothing about SMT. It also replays each counterexample.
//! 2. With --apalache=path/to/apalache-mc: the original Apalache.
//!
//! With --quint=path/to/quint, the specs are in Quint (`quint.rs`), and --count is the number of files with 20 specs each.
//! With --modules=path/to/quint, they are ways to put Quint modules together (`modules.rs`).

mod gen;
mod ir;
mod modules;
mod quint;
mod search;

use search::{Answer, State, Stop, Val};
use serde_json::Value as J;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{exit, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const USAGE: &str = "Usage: fuzz [--bin=target/release/rapalache] [--count=500] [--seed=1] [--length=3] [--jobs=N]
            [--keep=DIR for the specs with a difference] [--apalache=path/to/apalache-mc]
            [--quint=path/to/quint | --modules=path/to/quint] [--files=DIR to keep the output of quint for the next run]";

/// A further comparison, for a spec where Apalache gives an answer, and the same one
const SAME: &str = "the same answer as Apalache";

struct Options {
    bin: String,
    apalache: Option<String>,
    quint: Option<String>,
    modules: Option<String>,
    files: Option<PathBuf>,
    count: u64,
    seed: u64,
    length: usize,
    jobs: usize,
    keep: Option<PathBuf>,
}

fn wrong(m: &str) -> ! {
    eprintln!("{m}\n{USAGE}");
    exit(2)
}

fn options() -> Options {
    let mut o = Options {
        bin: "target/release/rapalache".into(),
        apalache: None,
        quint: None,
        modules: None,
        files: None,
        count: 500,
        seed: 1,
        length: 3,
        jobs: std::thread::available_parallelism().map_or(2, |n| n.get()),
        keep: None,
    };
    for a in std::env::args().skip(1) {
        let Some((k, v)) = a.split_once('=') else { wrong(&format!("unknown option {a}")) };
        let n = || v.parse::<u64>().unwrap_or_else(|_| wrong(&format!("{k} needs a number")));
        match k {
            "--bin" => o.bin = v.into(),
            "--apalache" => o.apalache = Some(v.into()),
            "--quint" => o.quint = Some(v.into()),
            "--modules" => o.modules = Some(v.into()),
            "--files" => o.files = Some(v.into()),
            "--count" => o.count = n(),
            "--seed" => o.seed = n(),
            "--length" => o.length = n() as usize,
            "--jobs" => o.jobs = n().max(1) as usize,
            "--keep" => o.keep = Some(v.into()),
            _ => wrong(&format!("unknown option {k}")),
        }
    }
    o
}

/// Runs a command that prints little. `None` if it takes too long.
fn run(c: &mut Command, limit: Duration) -> Option<Output> {
    let mut p = c.stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    let start = Instant::now();
    while p.try_wait().unwrap().is_none() {
        if start.elapsed() > limit {
            p.kill().unwrap();
            p.wait().unwrap();
            return None;
        }
        std::thread::sleep(Duration::from_millis(1));
    }
    Some(p.wait_with_output().unwrap())
}

/// A value in the Informal Trace Format.
fn value(j: &J) -> Val {
    let all = |j: &J| j.as_array().unwrap().iter().map(value).collect::<Vec<_>>();
    match j {
        J::Bool(b) => Val::Bool(*b),
        J::Number(n) => Val::Int(n.as_i64().unwrap()),
        J::String(s) => Val::Str(s.clone()),
        J::Array(_) => Val::Seq(all(j)),
        J::Object(o) => {
            if let Some(m) = o.get("#map") {
                Val::Fun(m.as_array().unwrap().iter().map(|p| (value(&p[0]), value(&p[1]))).collect())
            } else if let (Some(tag), Some(v)) = (o.get("tag"), o.get("value")) {
                Val::Var(tag.as_str().unwrap().into(), Box::new(value(v)))
            } else if let Some(i) = o.get("#bigint") {
                Val::Int(i.as_str().unwrap().parse().unwrap())
            } else if let Some(s) = o.get("#set") {
                Val::Set(all(s).into_iter().collect())
            } else if let Some(t) = o.get("#tup") {
                Val::Tup(all(t))
            } else {
                Val::Rec(o.iter().map(|(n, x)| (n.clone(), value(x))).collect())
            }
        }
        J::Null => panic!("null in a trace"),
    }
}

/// The states, and the one that the last is the same as if the trace has a loop.
fn trace(spec: &ir::Spec, file: &Path) -> (Vec<State>, Option<usize>) {
    let j: J = serde_json::from_str(&std::fs::read_to_string(file).unwrap()).unwrap();
    let state = |s: &J| spec.vars.iter().map(|(n, _)| (n.clone(), value(&s[n]))).collect();
    // The loop starts with the state after that one.
    (j["states"].as_array().unwrap().iter().map(state).collect(), j["loop"].as_u64().map(|i| i as usize - 1))
}

fn tail(s: &[u8]) -> String {
    let s = String::from_utf8_lossy(s);
    let s: Vec<char> = s.trim().chars().collect();
    s[s.len().saturating_sub(300)..].iter().collect()
}

/// The kind of result for a seed, and the difference if there is one.
fn check(o: &Options, seed: u64, dir: &Path) -> (String, Option<String>) {
    let mut gen = gen::Gen::new(seed, o.apalache.is_none());
    // Apalache has no option for an inductive invariant.
    let inductive = seed % 5 == 3 && o.apalache.is_none();
    let mut spec = if inductive { gen.inductive() } else { gen.spec() };
    // What a temporal property says about the last state only matters there. So it is not always the one of the longest execution.
    let length = if spec.prop.is_some() && o.apalache.is_none() { (seed / 3) as usize % (o.length + 1) } else { o.length };
    // Some specs look for an observation. A state satisfies it if it violates the invariant that is its negation.
    // Not `seed % 4`, which decides about the values that TLA+ does not specify: both have to come together, too.
    let obs = (!inductive && spec.prop.is_none() && seed / 4 % 4 == 3).then(|| spec.inv.clone());
    if let Some(e) = &obs {
        spec.inv = ir::op(&ir::Ty::Bool, "NOT", vec![e.clone()]);
    }
    // Without `--no-deadlock`, the last steps of an execution that ends are never the last ones of the search.
    spec.deadlock = spec.prop.is_none() || o.apalache.is_some() || seed / 12 % 3 != 0;
    let search = |spec: &ir::Spec| match &spec.ind {
        Some(ind) => search::induction(spec, ind),
        None => search::search(spec, length),
    };
    // Most specs do not need a meaning for the values that TLA+ does not specify, and then the result must be the same.
    let outside = spec.outside.take();
    let want = match search(&spec) {
        Err(Stop::Outside) if outside.is_some() || spec.prop.is_none() => {
            assert!(outside.is_some(), "a condition around it rules this out");
            spec.outside = outside;
            search(&spec)
        }
        x => x,
    };
    let want = match want {
        // After a deadlock, there is nothing more to observe.
        Ok(Answer::Deadlock(_)) if obs.is_some() => Answer::Ok,
        Ok(Answer::Empty) if !spec.deadlock => Answer::Ok,
        Ok(x) => x,
        Err(Stop::TooLarge) => return ("too large".into(), None),
        Err(Stop::Unspecified | Stop::Outside) => return ("unspecified".into(), None),
        Err(Stop::Assert) => unreachable!("only the steps of `search` have an assert"),
    };
    let history = match seed / 7 % 5 {
        _ if obs.is_some() || inductive || spec.prop.is_some() => ir::History::No,
        0 => ir::History::Last,
        1 => ir::History::All,
        _ => ir::History::No,
    };
    let json = ir::module(&spec, obs.as_ref(), history).to_string();
    let (file, itf) = (dir.join(format!("{seed}.json")), dir.join(format!("{seed}.itf.json")));
    std::fs::write(&file, &json).unwrap();
    let args = [format!("--length={length}"), file.display().to_string()];
    let what = if spec.prop.is_some() { "--temporal=Prop" } else { "--inv=Inv" };
    let mut c = Command::new(&o.bin);
    c.args(["check", "--quiet", "--timeout=20"]).arg(format!("--out-itf={}", itf.display())).args(&args);
    c.arg(if obs.is_some() { "--observation=Obs" } else { what });
    c.args(inductive.then_some("--inductive-invariant=Ind")).args((!spec.deadlock).then_some("--no-deadlock"));
    let Some(q) = run(&mut c, Duration::from_secs(60)) else { return ("timeout".into(), None) };

    let kind = match want {
        Answer::Ok => "ok",
        Answer::Undecided => "undecided",
        Answer::Empty => "empty",
        Answer::Violation(_) | Answer::Fails(_) => "violation",
        Answer::Deadlock(_) => "deadlock",
        Answer::NotAtStart => "not at the start",
        Answer::NotKept => "not kept",
        Answer::NotImplied => "not implied",
    };
    let says = |t: &str| String::from_utf8_lossy(&q.stdout).contains(t);
    // The exit code of Apalache for the invariant
    let code = match q.status.code() {
        Some(0) if obs.is_some() => Some(12),
        Some(1) if obs.is_some() => Some(0),
        Some(12) if obs.is_some() => None,
        c => c,
    };
    let got = match code {
        Some(0) => "ok",
        Some(12) if says("does not hold at the start") => "not at the start",
        Some(12) if says("a step breaks") => "not kept",
        Some(12) if says("does not follow") => "not implied",
        Some(12) if says("(deadlock)") => "deadlock",
        Some(12) => "violation",
        Some(75) => "unsupported",
        Some(124) => "unknown",
        _ if String::from_utf8_lossy(&q.stderr).contains("allows no state") => "empty",
        _ => "failed",
    };
    let mut result = kind.to_string();
    if spec.prop.is_some() {
        result += " (temporal)";
    }
    let mut bad = None;
    let mut before_loop = false;
    if spec.outside.is_some() {
        // The search takes one of the meanings that TLA+ allows, and rapalache has to allow for all of them. So it can find
        // more errors, and earlier ones, but never fewer.
        let steps = || trace(&spec, &itf).0.len() - 1;
        // rapalache checks each way to round by itself. So the trace, or the deadlock, can be from another way than the one here.
        let rounds = json.contains("rapalache!Quotient") || json.contains("rapalache!Remainder");
        let missed = match (got, want) {
            ("unsupported" | "unknown", _) | ("empty", Answer::Empty) => false,
            // `Init` can allow no state for only one of the ways to round.
            ("empty", _) if String::from_utf8_lossy(&q.stderr).contains("with a negative number") => false,
            // An observation has to be reached for each meaning.
            ("violation", w) if obs.is_some() => match (w, search::replay(&spec, &trace(&spec, &itf).0, None, true, false)) {
                (Answer::Violation(n), Ok(None)) => steps() < n,
                (Answer::Fails(n), Ok(None)) => steps() <= n,
                (_, Ok(None)) => true,
                (_, wrong) => wrong.is_ok() && !rounds,
            },
            ("violation" | "not at the start" | "not kept" | "not implied", _) => false,
            ("ok", Answer::Violation(_) | Answer::Fails(_) | Answer::Undecided) | ("empty" | "failed", _) => true,
            ("ok", Answer::NotAtStart | Answer::NotKept | Answer::NotImplied) => true,
            ("deadlock", Answer::Deadlock(n)) => steps() < n,
            // It may only be sure of the deadlock, and not of an earlier violation.
            ("deadlock", Answer::Violation(n) | Answer::Fails(n)) => steps() < n,
            ("deadlock", Answer::Ok | Answer::Undecided) => !rounds,
            _ => false,
        };
        if missed {
            bad = Some(format!("one meaning of the spec gives {want:?}, rapalache {got}: {}", tail(&q.stderr)));
        }
        result = format!("{kind} for one meaning: {got}");
    } else if got == "unsupported" || got == "unknown" {
        // All forms of a property that the random specs have are supported.
        // But this search gives Tail(<<>>) and SubSeq(s, -2, -1) the value of Apalache, where TLA+ specifies none.
        let own_value = ["Sequences!Tail", "Sequences!SubSeq"].iter().any(|o| json.contains(o)) && String::from_utf8_lossy(&q.stderr).contains("only come back");
        if got == "unsupported" && spec.prop.is_some() && want != Answer::Undecided && !own_value {
            bad = Some(format!("explicit search says {want:?}, rapalache refuses it: {}", tail(&q.stderr)));
        }
        result = match want {
            Answer::Undecided if got == "unsupported" => "undecided (temporal)".into(),
            // More caution than needed, but not wrong
            _ if spec.prop.is_some() => format!("{got} but {kind} (temporal)"),
            _ => got.into(),
        };
    } else if got != kind {
        bad = Some(format!("explicit search says {want:?}, rapalache {got}: {}", tail(&q.stderr)));
    } else if let (Some(ind), true) = (&spec.ind, want != Answer::Ok && want != Answer::Empty) {
        match search::replay_induction(&spec, ind, &trace(&spec, &itf).0, want) {
            Ok(x) => bad = x,
            Err(_) => result = "unspecified".into(),
        }
    } else if got == "violation" || got == "deadlock" {
        let (t, back) = trace(&spec, &itf);
        let assert = says("an assert fails");
        if assert {
            result += " of an assert";
        }
        // Apalache only finds violations of temporal properties that have a loop.
        before_loop = spec.prop.is_some() && got == "violation" && back.is_none();
        if back.is_some() {
            result += " with a loop";
        }
        match search::replay(&spec, &t, back, got == "violation", assert) {
            Ok(x) => bad = x,
            Err(_) => result = "unspecified".into(),
        }
        if let (None, Answer::Violation(steps) | Answer::Fails(steps) | Answer::Deadlock(steps)) = (&bad, want) {
            // In the same step, another action can lead to a state that violates the invariant.
            let steps = steps + (matches!(want, Answer::Fails(_)) && !assert) as usize;
            // The one that rapalache takes for an observation can be longer, if a shorter one needs a value that TLA+ does not specify.
            if t.len() < steps + 1 || t.len() > steps + 1 && obs.is_none() {
                bad = Some(format!("the shortest error is after {steps} steps, the trace has {}", t.len() - 1));
            }
        }
    }
    if result == "violation" && bad.is_none() && o.apalache.is_none() && seed % 2 == 0 {
        const MOST: usize = 40;
        let view = &spec.vars[seed as usize / 2 % spec.vars.len()].0;
        if let Ok(want) = search::count_violations(&spec, length, view) {
            let mut c = Command::new(&o.bin);
            c.args(["check", "--quiet", "--timeout=20", "--inv=Inv"]).args(&args).args((!spec.deadlock).then_some("--no-deadlock"));
            c.args([format!("--view=View_{view}"), format!("--max-error={MOST}")]);
            let Some(q) = run(&mut c, Duration::from_secs(60)) else { return ("timeout".into(), None) };
            let text = String::from_utf8_lossy(&q.stdout);
            // An `assert` can fail after them, which ends the search.
            let got = text.lines().filter(|l| l.ends_with(": Inv is violated")).count();
            // The spec can have another form for an observation, so that only this search is refused. Or the others need a value that
            // TLA+ does not specify, and Apalache has one for it.
            let refused = q.status.code() == Some(75) || got < want && text.contains("There can be more errors, because the search was not complete. Unsupported");
            result += if refused { " + refused for a view" } else { " + counts for a view" };
            if !refused && (q.status.code() != Some(12) || got != want.min(MOST)) {
                bad = Some(format!("there are {want} violations with another {view}, rapalache: {}", tail(&q.stdout)));
            }
        }
    }
    // A simulation can miss violations, but what it finds has to be real.
    if bad.is_none() && o.apalache.is_none() && spec.outside.is_none() && !inductive && spec.prop.is_none() && seed % 4 == 1 {
        let mut c = Command::new(&o.bin);
        c.args(["simulate", "--quiet", "--timeout=20", "--inv=Inv", "--max-run=8"]).args((!spec.deadlock).then_some("--no-deadlock"));
        c.args([format!("--seed={}", seed % 1000), format!("--out-itf={}", itf.display())]).args(&args);
        let Some(q) = run(&mut c, Duration::from_secs(60)) else { return ("timeout".into(), None) };
        let text = String::from_utf8_lossy(&q.stdout);
        let found = match q.status.code() {
            // A run can end although other executions go on, so only the other direction is certain: a deadlock ends all of them.
            Some(12) if text.contains("(deadlock)") => {
                result += " + deadlocks in a simulation";
                None
            }
            Some(0) if matches!(want, Answer::Deadlock(_)) => Some("no run ends in the deadlock".into()),
            Some(12) => match search::replay(&spec, &trace(&spec, &itf).0, None, true, text.contains("an assert fails")) {
                Ok(Some(wrong)) => Some(wrong),
                _ => {
                    result += " + failures in a simulation";
                    None
                }
            },
            Some(0 | 75) => None,
            _ if kind == "empty" => None,
            _ => Some(tail(&q.stderr)),
        };
        bad = found.map(|x| format!("simulate: {x}"));
    }
    if let (Some(apalache), None, "ok" | "violation" | "deadlock") = (&o.apalache, &bad, got) {
        let out = dir.join(format!("{seed}.out"));
        let ask = |length: usize| {
            let mut c = Command::new(apalache);
            c.arg("check").arg(what).args(obs.is_some().then_some("--no-deadlock"));
            c.env("JVM_ARGS", "-Xmx1g").arg(format!("--out-dir={}", out.display()));
            c.args([&format!("--length={length}"), &args[1]]);
            c.output().unwrap_or_else(|e| panic!("{apalache}: {e}"))
        };
        let mut z = ask(length);
        if spec.prop.is_some() && got == "violation" && !before_loop && z.status.code() == Some(0) {
            // For operators inside of each other, Apalache can need the loop a second time.
            z = ask(2 * length);
        }
        // 255 is a mistake in the input for Apalache. Here, it means one of its limits, such as SUBSET S = {...}.
        if z.status.code() == Some(255) {
            result += ", refused by Apalache";
        } else if before_loop && z.status.code() == Some(0) {
            result += ", which Apalache misses without a loop";
        } else if z.status.code() != code {
            let text = String::from_utf8_lossy(&z.stdout);
            let errors: String = text.lines().filter(|l| l.contains(" E@")).collect::<Vec<_>>().join("\n");
            let (z, q) = (z.status, q.status);
            bad = Some(format!("Apalache ends with {z}, rapalache with {q}: {}", tail(errors.as_bytes())));
        } else {
            result += " + ";
            result += SAME;
        }
        let _ = std::fs::remove_dir_all(out);
    }
    if inductive {
        result = format!("{result} by induction");
    }
    if let (Some(_), Some(keep)) = (&bad, &o.keep) {
        std::fs::create_dir_all(keep).unwrap();
        std::fs::write(keep.join(format!("{seed}.json")), &json).unwrap();
    }
    let _ = (std::fs::remove_file(file), std::fs::remove_file(itf));
    if obs.is_some() {
        result = result.replace("violation", "reached").replace("ok", "not reached");
    }
    (result, bad)
}

fn main() {
    let o = options();
    if !Path::new(&o.bin).is_file() {
        wrong(&format!("{} does not exist. Build rapalache first, or use --bin", o.bin));
    }
    let dir = std::env::temp_dir().join(format!("rapalache-fuzz-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Without --files, only those with a difference stay.
    let files = o.files.clone().unwrap_or("target/quint-random".into());
    if o.quint.is_some() || o.modules.is_some() {
        std::fs::create_dir_all(&files).unwrap();
    }
    let next = AtomicU64::new(o.seed);
    let counts = Mutex::new((BTreeMap::<String, usize>::new(), 0));
    // A panic in one of the threads also ends the program with an error.
    std::thread::scope(|s| {
        for _ in 0..o.jobs {
            s.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= o.seed + o.count {
                    break;
                }
                let (kinds, bad) = if let Some(quint) = &o.quint {
                    quint::check(quint, &o.bin, &files, seed, o.files.is_some())
                } else {
                    let (kind, bad) = match &o.modules {
                        Some(quint) => modules::check(quint, &o.bin, &files, seed),
                        None => check(&o, seed, &dir),
                    };
                    (vec![kind], bad.into_iter().collect())
                };
                let mut c = counts.lock().unwrap();
                for kind in kinds {
                    // The first part is the answer, once for each spec. The others are further comparisons.
                    for k in kind.split(" + ") {
                        *c.0.entry(k.into()).or_default() += 1;
                    }
                }
                for bad in bad {
                    c.1 += 1;
                    println!("seed {seed}: {bad}");
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(dir);
    let (kinds, differences) = counts.into_inner().unwrap();
    // If nearly all are refused, no difference says nothing.
    let useless = |k: &str| !k.starts_with("refused, as it has to be") && ["refused", "a mistake to Quint", modules::ADDED_VARIABLE, "too large", "timeout", "unknown"].iter().any(|u| k.starts_with(u));
    let all: usize = kinds.values().sum();
    let refused: usize = kinds.iter().filter(|k| useless(k.0)).map(|k| k.1).sum();
    let few = (o.quint.is_some() || o.modules.is_some()) && refused * 4 > all * 3;
    // With the right code, both are about 1 in 50.
    let odd = [modules::QUINT_REFUSES, modules::ADDED_VARIABLE].into_iter().find(|k| kinds.get(*k).is_some_and(|n| n * 5 > all));
    let odd = odd.filter(|_| o.modules.is_some());
    // Without a reason that the search knows, some caution is fine. More of it would hide lost answers.
    let careful: usize = kinds.iter().filter(|k| k.0.starts_with("refused for no reason")).map(|k| k.1).sum();
    let careful = if careful * 50 > all + 100 { careful } else { 0 };
    // Apalache refuses about a third. If it never answers, no difference says nothing either.
    let same = kinds.get(SAME).copied().unwrap_or(0);
    let alone = o.apalache.is_some() && (same as u64) * 8 < o.count;
    let kinds: Vec<String> = kinds.iter().map(|(k, n)| format!("{n} {k}")).collect();
    println!("{}; {differences} differences", kinds.join(", "));
    if few {
        println!("more than three quarters of them say nothing about rapalache");
    }
    if let Some(k) = odd {
        println!("more than a fifth of them are {k}, and that is rare without a mistake of rapalache");
    }
    if careful > 0 {
        println!("{careful} are refused for no reason");
    }
    if alone {
        println!("only {same} of {} have the same answer from Apalache", o.count);
    }
    // 1 says that the differences are all that is wrong.
    exit(if few || odd.is_some() || careful > 0 || alone { 3 } else { (differences > 0) as i32 });
}
