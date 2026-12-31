//! Measures the goals in `goals.json`, and fails if one of them is worse than its `max` or `min`.
//!
//! A number that could not be measured is a failure too, never a zero. The last line of the output is JSON.

use serde_json::{json, Value as J};
use std::path::{Path, PathBuf};
use std::process::{exit, Command, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::{Duration, Instant};

const USAGE: &str = "Usage: goals --examples=DIR [--count=3000] [--seed=1] [-- options of cargo for the mutants]
DIR has the examples of Quint. `quint` has to be in PATH.";

/// The value of a goal, out of how many, and what to say about it.
type Measured = Result<(u64, u64, String), String>;

fn output(c: &mut Command) -> Result<String, String> {
    let o = c.stderr(Stdio::inherit()).output().map_err(|e| format!("{c:?}: {e}"))?;
    Ok(String::from_utf8_lossy(&o.stdout).into_owned())
}

/// The number before `word` in the last line, such as 3 in "3 differences".
fn number(text: &str, word: &str) -> Result<u64, String> {
    let last = text.trim_end().lines().last().unwrap_or("");
    let words: Vec<&str> = last.split([' ', ',', ';']).filter(|w| !w.is_empty()).collect();
    words
        .windows(2)
        .find(|w| w[1] == word)
        .and_then(|w| w[0].parse().ok())
        .ok_or_else(|| format!("no number of {word} in {last:?}"))
}

fn differences(dir: &Path, count: u64, seed: u64) -> Measured {
    let (n, s) = (format!("--count={count}"), format!("--seed={seed}"));
    let text = output(Command::new(dir.join("fuzz")).args([&n, &s, "--keep=target/fuzz"]))?;
    print!("{text}");
    Ok((number(&text, "differences")?, count, format!("seed {seed}")))
}

fn unnoticed(dir: &Path, options: &[String]) -> Measured {
    let text = output(Command::new(dir.join("mutants")).args(options))?;
    print!("{text}");
    let missed = number(&text, "not")?;
    Ok((missed, number(&text, "mutants")?, String::new()))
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

/// The exit code of rapalache, or `None` if it takes too long.
fn exit_code(bin: &Path, spec: &Path) -> Option<i32> {
    let mut c = Command::new(bin);
    c.args(["check", "--length=3", "--quiet"]).arg(spec).stdout(Stdio::null()).stderr(Stdio::null());
    let mut p = c.spawn().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    let start = Instant::now();
    loop {
        if let Some(s) = p.try_wait().unwrap() {
            return s.code();
        }
        if start.elapsed() > Duration::from_secs(60) {
            p.kill().unwrap();
            p.wait().unwrap();
            return None;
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
                    let r = match exit_code(&dir.join("rapalache"), x) {
                        Some(0 | 12) => "answer",
                        Some(75) => "not supported",
                        Some(124) | None => "no answer in time",
                        _ => "not started",
                    };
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
    let note = ["not started", "not supported", "no answer in time"].map(|k| format!("{} {k}", count(k))).join(", ");
    Ok((count("answer"), all.len() as u64, note))
}

fn main() {
    let (mut count, mut seed, mut dir, mut cargo) = (3000, 1, None, vec![]);
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.split_once('=') {
            Some(("--count", n)) if n.parse::<u64>().is_ok() => count = n.parse().unwrap(),
            Some(("--seed", n)) if n.parse::<u64>().is_ok() => seed = n.parse().unwrap(),
            Some(("--examples", d)) => dir = Some(PathBuf::from(d)),
            _ if a == "--" => cargo.extend(args.by_ref()),
            _ => {
                eprintln!("unknown option {a}\n{USAGE}");
                exit(2)
            }
        }
    }
    let Some(dir) = dir else {
        eprintln!("{USAGE}");
        exit(2)
    };
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let file = std::fs::read_to_string(root.join("goals.json")).expect("goals.json");
    let file: J = serde_json::from_str(&file).expect("goals.json");
    let programs = std::env::current_exe().unwrap().parent().unwrap().to_path_buf();

    let (mut report, mut bad) = (vec![], false);
    for g in file["goals"].as_array().expect("goals") {
        let id = g["id"].as_str().expect("id");
        println!("== {}", g["what"].as_str().expect("what"));
        let r = match id {
            "differences" => differences(&programs, count, seed),
            "unnoticed" => unnoticed(&programs, &cargo),
            "examples" => examples(&programs, &dir),
            _ => Err("nothing measures this goal".into()),
        };
        report.push(match r {
            Ok((value, of, note)) => {
                let ok = g["max"].as_u64().is_none_or(|m| value <= m) && g["min"].as_u64().is_none_or(|m| value >= m);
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
