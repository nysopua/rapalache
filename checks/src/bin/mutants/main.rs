//! Puts mistakes into a copy of the code, one at a time, and checks that the tests or the random specs notice each.
//!
//! The mistakes are in `mistakes`. `--only=WORD` tries only the mutants with this word in their name, or with this file, such as `engine/sets`,
//! and `--part=2/8` the second of 8 parts, for several machines.
//! `--random` leaves out the tests. Then it shows which mistakes the random specs would find without a test for each.
//! `--quint=path/to/quint` also uses the random specs in Quint.
//! Other arguments are passed on to cargo, such as `--features gh-release`.

mod mistakes;

use mistakes::Mutant;
use std::path::{Path, PathBuf};
use std::process::{exit, Command};
use std::sync::atomic::{AtomicUsize, Ordering};

const FAST: [&str; 5] = ["--release", "--config", "profile.release.debug=0", "--config", "profile.release.opt-level=1"];

fn copy(from: &Path, to: &Path) {
    if from.is_dir() {
        std::fs::create_dir_all(to).unwrap();
        for f in std::fs::read_dir(from).unwrap() {
            let f = f.unwrap();
            copy(&f.path(), &to.join(f.file_name()));
        }
    } else {
        std::fs::copy(from, to).unwrap_or_else(|e| panic!("{}: {e}", from.display()));
    }
}

/// With `show`, the end of the output goes to this output if it fails.
fn succeeds(c: &mut Command, show: bool) -> bool {
    let r = c.output().unwrap_or_else(|e| panic!("{c:?}: {e}"));
    if show && !r.status.success() {
        for text in [&r.stdout, &r.stderr] {
            let text = String::from_utf8_lossy(text);
            let lines: Vec<&str> = text.lines().collect();
            println!("{}", lines[lines.len().saturating_sub(60)..].join("\n"));
        }
    }
    r.status.success()
}

#[derive(Clone)]
struct Checks {
    fuzz: PathBuf,
    /// Options of cargo
    options: Vec<String>,
    random: bool,
    /// Shows why a check fails. Without a mistake in the code, none should.
    show: bool,
    quint: Option<String>,
    /// For the output of Quint, which is the same for each mutant
    files: PathBuf,
}

/// What the tests and the random specs say about the code in `dir`.
fn checks_say(dir: &Path, c: &Checks) -> &'static str {
    let cargo = |what: &str| {
        succeeds(Command::new("cargo").arg(what).args(FAST).args(&c.options).current_dir(dir).env_remove("CARGO_TARGET_DIR"), c.show)
    };
    let fuzz = |count: u32, more: &[String]| {
        succeeds(Command::new(&c.fuzz).args(["--seed=50000", "--jobs=2", &format!("--count={count}")]).args(more).current_dir(dir), c.show)
    };
    let in_quint = || {
        let Some(quint) = &c.quint else { return true };
        let files = format!("--files={}", c.files.display());
        // The output of Quint for the first ones is there already after the first mutant.
        fuzz(100, &[format!("--quint={quint}"), files.clone()]) && fuzz(120, &[format!("--modules={quint}"), files])
    };
    if !cargo("build") {
        "OUTDATED, does not compile"
    } else if !c.random && !cargo("test") {
        "noticed by the tests"
    } else if !fuzz(1500, &[]) {
        "noticed by random specs"
    } else if !in_quint() {
        "noticed by random Quint"
    } else {
        "MISSED"
    }
}

/// Tries a mutant in `dir`, which has a copy of the code.
fn try_one((file, m): (&str, &Mutant), dir: &Path, c: &Checks) -> &'static str {
    let path = dir.join(format!("src/{file}.rs"));
    let code = std::fs::read_to_string(&path).unwrap();
    if !code.contains(m.old) {
        return "OUTDATED, no such code";
    }
    std::fs::write(&path, code.replacen(m.old, m.new, 1)).unwrap();
    let r = checks_say(dir, c);
    std::fs::write(&path, code).unwrap();
    r
}

/// `--part=2/8`: every 8th mutant from the second one. All parts together have each mutant once.
fn part(args: &[String]) -> (usize, usize) {
    let numbers = |a: &String| {
        let (i, n) = a["--part=".len()..].split_once('/')?;
        Some((i.parse().ok()?, n.parse().ok()?)).filter(|(i, n)| (1..=*n).contains(i))
    };
    match args {
        [] => (1, 1),
        [a] if let Some(x) = numbers(a) => x,
        _ => {
            eprintln!("--part needs the number of the part and how many there are, such as --part=2/8");
            exit(2)
        }
    }
}

fn main() {
    let (only, options): (Vec<String>, Vec<String>) = std::env::args().skip(1).partition(|a| a.starts_with("--only="));
    let (parts, mut options): (Vec<String>, Vec<String>) = options.into_iter().partition(|a| a.starts_with("--part="));
    let (part, of) = part(&parts);
    let random = options.iter().any(|a| a == "--random");
    let quint = options.iter().find_map(|a| a.strip_prefix("--quint=")).map(String::from);
    options.retain(|a| a != "--random" && !a.starts_with("--quint="));
    let chosen: Vec<(&str, &Mutant)> =
        mistakes::all().filter(|(file, m)| only.iter().map(|o| &o["--only=".len()..]).all(|o| m.name.contains(o) || *file == o)).skip(part - 1).step_by(of).collect();
    if chosen.is_empty() {
        eprintln!("no mutant has this word in its name");
        exit(2);
    }
    // The random specs come from the program next to this one, which has no mistakes in it.
    let fuzz = std::env::current_exe().unwrap().with_file_name("fuzz");
    assert!(fuzz.is_file(), "build all of the package first: cargo build --release -p checks");
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let checks = Checks { fuzz, options, random, show: false, quint, files: root.join("target/quint-random") };
    let tmp = std::env::temp_dir().join(format!("rapalache-mutants-{}", std::process::id()));
    let jobs = (std::thread::available_parallelism().map_or(2, |n| n.get()) / 2).clamp(1, chosen.len());
    let (next, missed) = (AtomicUsize::new(0), AtomicUsize::new(0));
    std::thread::scope(|s| {
        for job in 0..jobs {
            let dir = tmp.join(job.to_string());
            let (root, chosen, checks, next, missed) = (&root, &chosen, &checks, &next, &missed);
            s.spawn(move || {
                std::fs::create_dir_all(&dir).unwrap();
                for x in ["Cargo.toml", "Cargo.lock", "src", "tests", "checks"] {
                    copy(&root.join(x), &dir.join(x));
                }
                // Otherwise a check that fails for another reason would look like a mistake that it notices.
                let clean = checks_say(&dir, &Checks { show: true, ..checks.clone() });
                assert!(clean == "MISSED", "the code without a mistake: {clean}");
                while let Some(&(file, m)) = chosen.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let r = try_one((file, m), &dir, checks);
                    println!("{r:28}{}", m.name);
                    if !r.starts_with("noticed") {
                        missed.fetch_add(1, Ordering::Relaxed);
                    }
                }
            });
        }
    });
    let _ = std::fs::remove_dir_all(tmp);
    let missed = missed.into_inner();
    println!("{} mutants, {missed} not noticed", chosen.len());
    exit((missed > 0) as i32);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Trying all mutants takes long, so this says at once which ones a change of the code left behind.
    #[test]
    fn mutants_fit_the_code() {
        let code = |file: &str| std::fs::read_to_string(format!("{}/../src/{file}.rs", env!("CARGO_MANIFEST_DIR"))).unwrap();
        let outdated: Vec<&str> = mistakes::all().filter(|(file, m)| !code(file).contains(m.old)).map(|(_, m)| m.name).collect();
        assert!(outdated.is_empty(), "no such code: {outdated:?}");
    }
}
