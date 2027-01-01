//! Measures the goals in `goals.json`, and fails if one of them is worse than its `max` or `min`.
//!
//! A number that could not be measured is a failure too, never a zero. The last line of the output is JSON.

use serde_json::{json, Value as J};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{exit, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const USAGE: &str = "Usage: goals --examples=DIR --apalache=DIR --apalache-source=DIR [--count=3000] [--seed=1] [--no-mutants] [-- options of cargo for the mutants]
The directories have the examples of Quint, a release of Apalache, and its source. `quint` and `java` have to be in PATH.
With --no-mutants, this does not say how many mistakes on purpose no check notices. For a pull request, GitHub tries them.
       goals --pins   prints the versions of these four";

/// The value of a goal, out of how many, and what to say about it.
type Measured = Result<(u64, u64, String), String>;

/// The last line that a check prints. It exits with 0 if it found nothing wrong, and with 1 if it did.
fn last_line(c: &mut Command) -> Result<(String, Option<i32>), String> {
    let o = c.stderr(Stdio::inherit()).output().map_err(|e| format!("{c:?}: {e}"))?;
    let text = String::from_utf8_lossy(&o.stdout);
    print!("{text}");
    Ok((text.trim_end().lines().last().unwrap_or("").to_string(), o.status.code()))
}

/// The numbers before the words in a line, such as 3 in "3 differences".
fn numbers(line: &str) -> Vec<(u64, String)> {
    let parts = line.split([',', ';']).filter_map(|p| p.trim().split_once(' '));
    parts.filter_map(|(n, word)| Some((n.parse().ok()?, word.to_string()))).collect()
}

fn number(line: &str, word: &str) -> Result<u64, String> {
    let found = numbers(line).into_iter().find(|(_, w)| w == word);
    found.map(|(n, _)| n).ok_or_else(|| format!("no number of {word} in {line:?}"))
}

fn same_as_exit(wrong: u64, code: Option<i32>) -> Result<(), String> {
    if code == Some((wrong > 0) as i32) { Ok(()) } else { Err(format!("{wrong} wrong, but the exit code is {code:?}")) }
}

/// Only the specs that got two answers count. If too many got none, 0 differences would say nothing.
fn read_fuzz(line: &str, code: Option<i32>, count: u64) -> Result<(u64, u64), String> {
    let wrong = number(line, "differences")?;
    same_as_exit(wrong, code)?;
    let answers = ["ok", "empty", "violation", "deadlock", "reached", "not reached", "not at the start", "not kept", "not implied"];
    // Those for a temporal property or an inductive invariant say so.
    let kind = |w: &str| answers.contains(&w.split(" (temporal)").next().unwrap_or(w).trim_end_matches(" by induction"));
    // For these, each other answer is a difference, too: an assert that fails, and a temporal property that nothing can show.
    let kind = |w: &str| kind(w) || ["violation of an assert", "undecided (temporal)"].contains(&w);
    let compared = numbers(line).iter().filter(|(_, w)| kind(w)).map(|(n, _)| n).sum();
    if compared == 0 || compared * 10 < count * 9 {
        return Err(format!("only {compared} of {count} specs were compared: {line}"));
    }
    Ok((wrong, compared))
}

fn read_mutants(line: &str, code: Option<i32>) -> Result<(u64, u64), String> {
    let (all, missed) = (number(line, "mutants")?, number(line, "not noticed")?);
    same_as_exit(missed, code)?;
    if all == 0 { Err("no mutant was tried".into()) } else { Ok((missed, all)) }
}

fn differences(dir: &Path, count: u64, seed: u64) -> Measured {
    let (n, s) = (format!("--count={count}"), format!("--seed={seed}"));
    let (line, code) = last_line(Command::new(dir.join("fuzz")).args([&n, &s, "--keep=target/fuzz"]))?;
    let (wrong, compared) = read_fuzz(&line, code, count)?;
    Ok((wrong, compared, format!("seed {seed}, {count} made")))
}

fn unnoticed(dir: &Path, options: &[String]) -> Measured {
    let (line, code) = last_line(Command::new(dir.join("mutants")).args(options))?;
    let (missed, all) = read_mutants(&line, code)?;
    Ok((missed, all, String::new()))
}

fn read_apalache(line: &str, code: Option<i32>) -> Result<(u64, u64), String> {
    if code != Some(0) {
        return Err(format!("the exit code is {code:?}"));
    }
    match number(line, "tests")? {
        0 => Err("no test was found".into()),
        all => Ok((number(line, "same")?, all)),
    }
}

fn apalache(dir: &Path, release: &Path, source: &Path) -> Measured {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut c = Command::new("python3");
    c.arg(root.join("scripts/apalache-tests.py")).arg(dir.join("rapalache")).args([release, source]);
    let (line, code) = last_line(c.arg(root.join("target/apalache-tests")))?;
    let (same, all) = read_apalache(&line, code)?;
    Ok((same, all, line))
}

/// Whether the value is good enough. A limit that cannot be read is an error, not "no limit".
fn judge(goal: &J, value: u64) -> Result<bool, String> {
    let known = ["id", "what", "max", "min", "target"];
    if let Some(k) = goal.as_object().and_then(|o| o.keys().find(|k| !known.contains(&k.as_str()))) {
        return Err(format!("unknown key {k:?} in goals.json"));
    }
    let limit = |k: &str| match &goal[k] {
        J::Null => Ok(None),
        x => x.as_u64().map(Some).ok_or_else(|| format!("{k} in goals.json is not a number from 0: {x}")),
    };
    match (limit("max")?, limit("min")?) {
        (None, None) => Err("this goal has no max and no min".into()),
        (max, min) => Ok(max.is_none_or(|m| value <= m) && min.is_none_or(|m| value >= m)),
    }
}

fn specs(dir: &Path, found: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for e in std::fs::read_dir(dir)? {
        let p = e?.path();
        if p.is_dir() {
            specs(&p, found)?;
        } else if p.extension().is_some_and(|x| x == "qnt") {
            found.push(p);
        }
    }
    Ok(())
}

/// What rapalache says about a spec, with the `quint` of PATH.
fn try_example(bin: &Path, spec: &Path) -> &'static str {
    let mut c = Command::new(bin);
    c.args(["check", "--length=3", "--quiet"]).arg(spec).stdout(Stdio::null()).stderr(Stdio::null());
    // Its own process group, so that a `quint` that it started ends with it.
    let mut p = c.env_remove("QUINT").process_group(0).spawn().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    let start = Instant::now();
    loop {
        if let Some(s) = p.try_wait().unwrap() {
            return match s.code() {
                Some(0 | 12) => "answer",
                Some(75) => "not supported",
                Some(124) => "no answer in time",
                Some(255) => "not started",
                _ => "crashed",
            };
        }
        if start.elapsed() > Duration::from_secs(60) {
            let _ = Command::new("kill").args(["-KILL", "--", &format!("-{}", p.id())]).status();
            let _ = p.kill();
            p.wait().unwrap();
            return "no answer in time";
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn examples(dir: &Path, examples: &Path) -> Measured {
    // Without this, a missing `quint` would look like many specs with a mistake.
    if !Command::new("quint").arg("--version").stdout(Stdio::null()).status().is_ok_and(|s| s.success()) {
        return Err("quint is not in PATH".into());
    }
    let mut all = vec![];
    specs(examples, &mut all).map_err(|e| format!("{}: {e}", examples.display()))?;
    if all.is_empty() {
        return Err(format!("no .qnt file in {}", examples.display()));
    }
    all.sort();
    let (next, results) = (AtomicUsize::new(0), Mutex::new(vec![]));
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(2, |n| n.get()) {
            s.spawn(|| {
                while let Some(x) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let r = try_example(&dir.join("rapalache"), x);
                    results.lock().unwrap().push((r, x));
                }
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort();
    let count = |k: &str| results.iter().filter(|(r, _)| *r == k).count() as u64;
    for (r, x) in &results {
        if *r != "answer" {
            println!("{r:20}{}", x.strip_prefix(examples).unwrap().display());
        }
    }
    let note = ["not started", "not supported", "no answer in time", "crashed"].map(|k| format!("{} {k}", count(k))).join(", ");
    Ok((count("answer"), all.len() as u64, note))
}

/// The version of Quint, the commit of its examples, the version of Apalache, and the commit of its source.
fn pins(file: &J) -> Result<String, String> {
    let pin = |k: &str| {
        let ok = |x: &&str| !x.is_empty() && x.chars().all(|c| c.is_ascii_alphanumeric() || ".-".contains(c));
        file[k].as_str().filter(ok).ok_or_else(|| format!("goals.json does not say which {k}"))
    };
    Ok(format!("{} {} {} {}", pin("quint")?, pin("examples")?, pin("apalache")?, pin("apalache_source")?))
}

fn main() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join("goals.json")).expect("goals.json");
    let file: J = serde_json::from_str(&file).expect("goals.json");
    if std::env::args().skip(1).eq(["--pins"]) {
        match pins(&file) {
            Ok(p) => println!("{p}"),
            Err(e) => {
                eprintln!("{e}");
                exit(2)
            }
        }
        return;
    }
    let (mut count, mut seed, mut cargo, mut mutants) = (3000, 1, vec![], true);
    let (mut dir, mut release, mut source) = (None, None, None);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.split_once('=') {
            Some(("--count", n)) if n.parse::<u64>().is_ok() => count = n.parse().unwrap(),
            Some(("--seed", n)) if n.parse::<u64>().is_ok() => seed = n.parse().unwrap(),
            Some(("--examples", d)) => dir = Some(PathBuf::from(d)),
            Some(("--apalache", d)) => release = Some(PathBuf::from(d)),
            Some(("--apalache-source", d)) => source = Some(PathBuf::from(d)),
            _ if a == "--no-mutants" => mutants = false,
            _ if a == "--" => cargo.extend(args.by_ref()),
            _ => {
                eprintln!("unknown option {a}\n{USAGE}");
                exit(2)
            }
        }
    }
    let (Some(dir), Some(release), Some(source)) = (dir, release, source) else {
        eprintln!("{USAGE}");
        exit(2)
    };
    let goals = file["goals"].as_array().expect("goals");
    for id in ["differences", "unnoticed", "examples", "apalache"] {
        assert!(goals.iter().any(|g| g["id"] == id), "goals.json has no goal {id}");
    }
    let programs = std::env::current_exe().unwrap().parent().unwrap().to_path_buf();

    let (mut report, mut bad) = (vec![], false);
    for g in goals {
        let id = g["id"].as_str().expect("id");
        println!("== {}", g["what"].as_str().expect("what"));
        if id == "unnoticed" && !mutants {
            println!("not tried here");
            report.push(json!({"id": id, "note": "not tried here"}));
            continue;
        }
        let r = match id {
            "differences" => differences(&programs, count, seed),
            "unnoticed" => unnoticed(&programs, &cargo),
            "examples" => examples(&programs, &dir),
            "apalache" => apalache(&programs, &release, &source),
            _ => Err("nothing measures this goal".into()),
        };
        let r = r.and_then(|(value, of, note)| Ok((value, of, note, judge(g, value)?)));
        report.push(match r {
            Ok((value, of, note, ok)) => {
                bad |= !ok;
                println!("{}: {value} of {of} {note}", if ok { "ok" } else { "WORSE" });
                json!({"id": id, "value": value, "of": of, "note": note, "ok": ok})
            }
            Err(e) => {
                bad = true;
                println!("NOT MEASURED: {e}");
                json!({"id": id, "ok": false, "note": e})
            }
        });
    }
    println!("{}", J::Array(report));
    exit(bad as i32);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn differences_need_specs_that_were_compared() {
        let good = "395 deadlock, 1108 empty, 762 ok, 9 unspecified, 726 violation; 0 differences";
        assert_eq!(read_fuzz(good, Some(0), 3000), Ok((0, 2991)));
        assert!(read_fuzz(good, Some(101), 3000).is_err());
        // Only a part of the result was compared for these.
        let some = "280 ok, 15 ok for one meaning: ok, 5 ok for one meaning: unsupported; 0 differences";
        assert_eq!(read_fuzz(some, Some(0), 300), Ok((0, 280)));
        assert!(read_fuzz("1 unspecified, 299 unsupported; 0 differences", Some(0), 300).is_err());
        let temporal = "100 ok, 150 ok (temporal), 50 violation (temporal) with a loop; 0 differences";
        assert_eq!(read_fuzz(temporal, Some(0), 300), Ok((0, 300)));
        let both = "200 ok, 60 violation of an assert, 30 undecided (temporal), 10 unknown but undecided (temporal); 0 differences";
        assert_eq!(read_fuzz(both, Some(0), 300), Ok((0, 290)));
        assert!(read_fuzz("200 ok, 100 timeout; 0 differences", Some(0), 300).is_err());
        assert!(read_fuzz("; 0 differences", Some(0), 0).is_err());
        assert!(read_fuzz("seed 5: x", Some(101), 300).is_err());
        assert_eq!(read_fuzz("300 ok; 2 differences", Some(1), 300), Ok((2, 300)));
        let induction = "200 ok, 40 ok by induction, 50 not kept by induction, 10 ok for one meaning: ok by induction; 0 differences";
        assert_eq!(read_fuzz(induction, Some(0), 300), Ok((0, 290)));
    }

    #[test]
    fn mutants_need_mutants() {
        assert_eq!(read_mutants("38 mutants, 2 not noticed", Some(1)), Ok((2, 38)));
        assert!(read_mutants("0 mutants, 0 not noticed", Some(0)).is_err());
        assert!(read_mutants("38 mutants, 0 not noticed", Some(1)).is_err());
        assert!(read_mutants("", Some(0)).is_err());
    }

    #[test]
    fn tests_of_apalache_need_tests() {
        assert_eq!(read_apalache("259 tests; 191 same, 27 not supported", Some(0)), Ok((191, 259)));
        assert!(read_apalache("0 tests; 0 same", Some(0)).is_err());
        assert!(read_apalache("259 tests; 191 same", Some(1)).is_err());
        assert!(read_apalache("", Some(0)).is_err());
    }

    #[test]
    fn a_limit_that_cannot_be_read_is_an_error() {
        assert_eq!(judge(&json!({"max": 0}), 0), Ok(true));
        assert_eq!(judge(&json!({"max": 0}), 1), Ok(false));
        assert_eq!(judge(&json!({"min": 34, "target": 50}), 33), Ok(false));
        assert_eq!(judge(&json!({"min": 34}), 34), Ok(true));
        for g in [json!({"max": "0"}), json!({"Max": 0, "min": 0}), json!({"min": 34.0}), json!({"max": -1}), json!({})] {
            assert!(judge(&g, 5).is_err(), "{g}");
        }
    }

    #[test]
    fn versions_are_never_empty() {
        let good = json!({"quint": "0.35.1", "examples": "2cc1", "apalache": "0.62.3", "apalache_source": "3eb1"});
        assert_eq!(pins(&good).unwrap(), "0.35.1 2cc1 0.62.3 3eb1");
        for k in ["quint", "examples", "apalache", "apalache_source"] {
            let mut bad = good.clone();
            bad[k] = json!("");
            assert!(pins(&bad).is_err(), "{k}");
            bad.as_object_mut().unwrap().remove(k);
            assert!(pins(&bad).is_err(), "{k}");
        }
    }
}
