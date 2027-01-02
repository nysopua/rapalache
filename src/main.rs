mod linked;
mod modules;
mod settings;

use modules::{Spec, TEMPORAL};
use rapalache::checker::{check, Options, Outcome, Simulate};
use rapalache::{config, ir, itf};
use std::process::exit;

const HELP: &str = "\
rapalache: bounded symbolic model checking of Quint and TLA+, without a JVM (an unofficial port of Apalache)

Usage: rapalache check [OPTIONS] <FILE>
       rapalache simulate [OPTIONS] <FILE>

check looks at all executions up to a length. simulate only takes some sequences of transitions at random, and looks at all
executions of each of them. So it is faster for a long or large spec, but it can miss errors.

FILE is one of
  spec.qnt         a Quint spec. This calls `quint compile`, so `quint` has to be installed
  spec.json        the output of `quint compile --target=json`,
                   or of `apalache-mc typecheck --output=spec.json Spec.tla`

Options:
  --init=NAME      the initial predicate or action [init for Quint, Init for TLA+
                   and for a Quint module without init or step]
  --next=NAME      the transition predicate or action, also --step [step for Quint, Next for TLA+
                   and for a Quint module without init or step]
  --inv=A,B        invariants to check: state or action invariants. Also --invariant
  --temporal=A,B   temporal properties to check, with always, eventually and leadsTo. A violation is an execution
                   that breaks the property whatever comes next, or one that comes back to an earlier state
  --observation=O  search for a state where O holds, instead of checking invariants and deadlocks.
                   O is a definition, or for a .qnt file any expression. Can be given several times,
                   and then the search ends at the first one that it reaches
  --inductive-invariant=NAME
                   a state invariant that shows that no number of steps leads to a violation:
                   it holds at the start, each step keeps it, and it implies the invariants of --inv.
                   It has to say first which values each variable can have. --length does not matter then
  --main=NAME      the main module of a .qnt file [the name of the file, or if there is nothing
                   to check in it, all other modules of the file]
  --config=FILE    a configuration file of TLC, for the JSON of a TLA+ spec. --init, --next, --inv, --temporal and --no-deadlock
                   replace what it says
  --config-file=FILE
                   options in a JSON file as for Apalache. The command line replaces what it says
                   [the variable CONFIG_FILE, .apalache.json here, or .tlaplus/apalache.json in the home directory, if there is one]
  --tuning-options=KEY=VALUE:..., --tuning-options-file=FILE
                   the tuning options of Apalache. They only change how it works, so they do nothing here.
                   But its filters for transitions and invariants are refused
  --cinit=NAME     the predicate that gives the CONSTANTS their values
  --length=N       the maximal number of steps, also --max-steps [10]
  --no-deadlock    do not report a deadlock. This is when no execution can go on after some number of steps.
                   A single state without a next one is not reported if another execution goes on, as in Apalache.
                   But simulate reports it if no other execution has the same transitions
  --max-error=N    go on after a violation of an invariant, until there are N of them. Needs --view [1]
  --view=NAME      with --max-error: an expression about one state. Two violations are only different if it has
                   another value in one of their states, and one is not reported again with more steps after it
                   This is for --inv. With --temporal too, one more violation can come after them, also of a state before
  --timeout=S      a limit for each query to Z3, in seconds, also --timeout-smt [none]
  --out-itf=FILE   write a counterexample in the Informal Trace Format. With --max-error, the next ones are in
                   FILE with 2, 3, ... before the first dot
  --quiet          print only the outcome
  --max-run=N      only for simulate: the number of sequences of transitions [100]
  --seed=N         only for simulate: another number gives other sequences [one that is printed]

Exit codes: 0 no error up to the length, 12 a violation or a deadlock,
75 an unsupported feature, 124 Z3 gave no answer, 255 a mistake in the input.
With --observation, as for `quint verify`: 0 reached, 1 not reached up to the length";

/// No observation was reached. This is a failure, as for `quint verify`.
const NOT_REACHED: i32 = 1;

fn usage(m: &str) -> ! {
    eprintln!("{m}\n\n{HELP}");
    exit(255)
}

fn main() {
    let t = std::thread::Builder::new().stack_size(modules::STACK).spawn(run).expect("cannot start a thread");
    exit(t.join().unwrap_or(255))
}

fn run() -> i32 {
    let mut opt = Options {
        init: "Init".into(),
        next: "Next".into(),
        inv: vec![],
        temporal: vec![],
        observe: vec![],
        inductive: None,
        cinit: None,
        length: 10,
        deadlock: true,
        timeout: 0,
        max_error: 1,
        view: None,
        simulate: None,
        quiet: false,
    };
    let (mut file, mut out, mut main, mut init, mut next, mut config) = (None, None, None, None, None, None);
    let mut seed = None;
    let mut deadlock = None;
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => (),
        Some("simulate") => opt.simulate = Some(Simulate { runs: 100, seed: 0 }),
        Some("--help" | "-h" | "help") => {
            println!("{HELP}");
            return 0;
        }
        Some("--version") => {
            println!("rapalache {} with {}", env!("CARGO_PKG_VERSION"), z3::full_version());
            return 0;
        }
        _ => usage("Expected the command `check` or `simulate`."),
    }
    let args: Vec<String> = args.collect();
    let (args, no_inv, no_temporal) = match with_file(args) {
        Ok(a) => a,
        Err(e) => return report(Err(e), &opt, true, None),
    };
    for a in args {
        let (k, v) = a.split_once('=').map_or((a.as_str(), None), |(k, v)| (k, Some(v)));
        let num = || v.and_then(|v| v.parse().ok()).unwrap_or_else(|| usage(&format!("{k} needs a number: {k}=N")));
        let text = || v.filter(|v| !v.is_empty()).unwrap_or_else(|| usage(&format!("{k} needs a value: {k}=..."))).to_string();
        match k {
            "--init" => init = Some(text()),
            "--next" | "--step" => next = Some(text()),
            "--main" => main = Some(text()),
            "--inv" | "--invariant" => opt.inv.extend(text().split(',').map(|s| s.trim().to_string())),
            "--temporal" => opt.temporal.extend(text().split(',').map(|s| s.trim().to_string())),
            "--observation" => opt.observe.push(text().trim().to_string()),
            "--inductive-invariant" => opt.inductive = Some(text()),
            "--config" => config = Some(text()),
            "--cinit" => opt.cinit = Some(text()),
            "--length" | "--max-steps" => opt.length = num() as usize,
            "--max-run" if opt.simulate.is_some() => opt.simulate = opt.simulate.map(|s| Simulate { runs: num() as usize, ..s }),
            "--seed" if opt.simulate.is_some() => seed = Some(num() as u64),
            "--max-error" => opt.max_error = num() as usize,
            "--view" => opt.view = Some(text()),
            "--timeout" | "--timeout-smt" => opt.timeout = num(),
            "--out-itf" => out = Some(text()),
            "--no-deadlock" if matches!(v, None | Some("1" | "true")) => deadlock = Some(false),
            "--no-deadlock" if matches!(v, Some("0" | "false")) => deadlock = Some(true),
            "--tuning-options" | "--tuning-options-file" => {
                let text = text();
                let r = if k == "--tuning-options" { settings::tuning_options(&text) } else { settings::tuning_file(&text) };
                if let Err(e) = r {
                    return report(Err(e), &opt, true, None);
                }
            }
            "--quiet" if v.is_none() => opt.quiet = true,
            _ if k.starts_with('-') => usage(&format!("Unknown option {a}")),
            _ if file.is_none() => file = Some(a),
            _ => usage("Expected one file."),
        }
    }
    let file = file.unwrap_or_else(|| usage("Expected a file."));
    opt.deadlock = deadlock.unwrap_or(true);
    if let Some(s) = &mut opt.simulate {
        let time = || std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(1, |t| t.subsec_nanos() as u64);
        s.seed = seed.unwrap_or_else(time);
        if s.runs == 0 {
            usage("--max-run needs a positive number.");
        }
        if opt.max_error > 1 || !opt.observe.is_empty() || opt.inductive.is_some() {
            usage("simulate has no --max-error, --observation or --inductive-invariant.");
        }
    }
    if !opt.observe.is_empty() && !opt.inv.is_empty() {
        usage("--observation checks no invariants. Use --inv in a run of its own.");
    }
    if !opt.observe.is_empty() && !opt.temporal.is_empty() {
        usage("--observation checks no temporal properties. Use --temporal in a run of its own.");
    }
    if !opt.observe.is_empty() && opt.inductive.is_some() {
        usage("--observation searches for a state, and --inductive-invariant needs none. Use them in two runs.");
    }
    if opt.max_error == 0 {
        usage("--max-error needs a positive number.");
    }
    if opt.max_error > 1 && opt.view.is_none() {
        usage("--max-error needs --view, which says when two errors are different.");
    }
    if opt.max_error > 1 && (!opt.observe.is_empty() || opt.inductive.is_some()) {
        usage("--max-error is for the invariants of --inv, without --observation and --inductive-invariant.");
    }
    let qnt = file.ends_with(".qnt");
    if main.is_some() && !qnt {
        usage("--main is only for .qnt files.");
    }
    if config.is_some() && qnt {
        usage("--config is only for the JSON of a TLA+ spec.");
    }
    if opt.view.is_some() && qnt {
        usage("--view is only for JSON files, not for .qnt files.");
    }
    if qnt {
        return run_qnt(&Spec { file, main, init, next }, &opt, out.as_deref());
    }
    let mut module = match std::fs::read_to_string(&file) {
        Ok(s) => ir::read_module(&s),
        Err(e) => return report(Err(ir::Error::Input(format!("Cannot read {file}: {e}"))), &opt, true, None),
    };
    if module.as_ref().is_ok_and(|m| m.quint) {
        // `quint compile` gives these names to what it was told to check.
        opt.init = "q::init".into();
        opt.next = "q::step".into();
        if opt.inv.is_empty() && !no_inv && opt.observe.is_empty() && module.as_ref().is_ok_and(|m| m.defs.iter().any(|d| &*d.name == "q::inv")) {
            opt.inv = vec!["q::inv".into()];
        }
        if opt.temporal.is_empty() && !no_temporal && opt.observe.is_empty() && module.as_ref().is_ok_and(|m| m.defs.iter().any(|d| &*d.name == TEMPORAL)) {
            opt.temporal = vec![TEMPORAL.into()];
        }
    }
    if let Ok(m) = &mut module {
        if let Err(e) = if m.quint { Ok(()) } else { config::overrides(m) } {
            return report(Err(e), &opt, true, None);
        }
    }
    if let (Some(c), Ok(m)) = (config, &mut module) {
        let before = Before { names: init.is_some() || next.is_some(), deadlock: deadlock.is_some(), no_inv, no_temporal };
        if let Err(e) = use_config(&c, m, &mut opt, before) {
            return report(Err(e), &opt, true, None);
        }
    }
    opt.init = init.unwrap_or(opt.init);
    opt.next = next.unwrap_or(opt.next);
    let result = module.and_then(|m| check(&m, &opt));
    // The inductive invariant can be `q::inv` itself. Then there is no other one.
    let inv = !opt.temporal.is_empty() || opt.inv.iter().any(|i| Some(i) != opt.inductive.as_ref());
    report(result, &opt, inv, out.as_deref())
}

/// The arguments, after the options of a configuration file that they do not replace. And does it say that there are no
/// invariants, and no temporal properties?
fn with_file(args: Vec<String>) -> Result<(Vec<String>, bool, bool), ir::Error> {
    /// Options with several names
    fn key(a: &str) -> &str {
        match a.split('=').next().unwrap_or(a) {
            "--step" => "--next",
            "--invariant" => "--inv",
            "--max-steps" => "--length",
            "--timeout" => "--timeout-smt",
            "--inv-none" => "--inv", // see settings::read
            "--temporal-none" => "--temporal",
            k if k.starts_with('-') => k,
            _ => "the spec",
        }
    }
    if args.iter().filter(|a| key(a) == "--config-file").count() > 1 {
        return Err(ir::Error::Input("--config-file is there twice".into()));
    }
    let file = args.iter().find_map(|a| a.strip_prefix("--config-file=")).map(String::from);
    let Some(file) = file.or_else(settings::default_file) else { return Ok((args, false, false)) };
    let mut all = settings::read(&file)?;
    // --observation checks nothing else.
    let observe = args.iter().any(|a| key(a) == "--observation");
    all.retain(|a| !args.iter().any(|b| key(a) == key(b)) && !(observe && ["--inv", "--temporal"].contains(&key(a))));
    let mut none = |name: &str| {
        let n = all.len();
        all.retain(|a| a != name);
        all.len() < n
    };
    let (no_inv, no_temporal) = (none("--inv-none"), none("--temporal-none"));
    if !all.is_empty() && !args.iter().any(|a| a == "--quiet") {
        println!("{file}: {}", all.join(" "));
    }
    all.extend(args.into_iter().filter(|a| !a.starts_with("--config-file=")));
    Ok((all, no_inv, no_temporal))
}

/// What the command line or a file of options says, so that a configuration file of TLC does not.
struct Before {
    names: bool,
    deadlock: bool,
    no_inv: bool,
    no_temporal: bool,
}

/// Reads a configuration file of TLC, and uses it for what the command line does not say.
fn use_config(file: &str, m: &mut ir::Module, opt: &mut Options, before: Before) -> Result<(), ir::Error> {
    let input = |m: String| Err(ir::Error::Input(m));
    if m.quint {
        return input("--config is only for the JSON of a TLA+ spec".into());
    }
    let c = match std::fs::read_to_string(file) {
        Ok(s) => config::parse(&s)?,
        Err(e) => return input(format!("Cannot read {file}: {e}")),
    };
    if c.spec.is_some() && before.names {
        return input(format!("--init and --next cannot replace the SPECIFICATION of {file}"));
    }
    let names = config::configure(&c, m, opt.cinit.as_deref())?;
    (opt.init, opt.next, opt.cinit) = (names.init, names.next, names.cinit);
    // --observation checks nothing else.
    if opt.observe.is_empty() {
        if opt.inv.is_empty() && !before.no_inv {
            opt.inv = c.inv;
        }
        if opt.temporal.is_empty() && !before.no_temporal {
            opt.temporal = c.temporal;
        }
        if names.fair && !opt.temporal.is_empty() {
            return Err(ir::Error::Unsupported("a temporal property with the fairness conditions of SPECIFICATION".into()));
        }
    }
    if !before.deadlock {
        opt.deadlock = c.deadlock.unwrap_or(true);
    }
    if !c.ignored.is_empty() && !opt.quiet {
        println!("{file}: {} changes nothing here", c.ignored.join(" and "));
    }
    Ok(())
}

/// Prints the outcome for one module, and gives the exit code.
fn report(result: Result<Outcome, ir::Error>, opt: &Options, inv: bool, out: Option<&str>) -> i32 {
    let save_as = |t, n: usize| {
        itf::print(t);
        if let Some(o) = out {
            let mut path = std::path::PathBuf::from(o);
            if let (Some(name), true) = (path.file_name().and_then(|n| n.to_str()), n > 1) {
                let (start, end) = name.split_at(name.find('.').unwrap_or(name.len()));
                path.set_file_name(format!("{start}{n}{end}"));
            }
            let o = path.display();
            match std::fs::write(&path, format!("{:#}\n", itf::itf(t))) {
                Ok(()) => println!("The trace is in {o}"),
                Err(e) => eprintln!("Cannot write {o}: {e}"),
            }
        }
    };
    let save = |t| save_as(t, 1);
    // What was not checked, for a search that says nothing about errors.
    let only = "Invariants and deadlocks were not checked, because of --observation.";
    if let (Some(s), Ok(_)) = (opt.simulate, &result) {
        println!("simulate --seed={} --max-run={}", s.seed, s.runs);
    }
    match result {
        Ok(r @ (Outcome::NoError | Outcome::TooShort(_))) if let Some(s) = opt.simulate => {
            println!("No error in {} random sequences of up to {} transitions. Others were not checked.", s.runs, opt.length);
            if let Outcome::TooShort(n) = r {
                println!("None of them went on for more than {n} steps.");
            }
            if !inv {
                println!("Only deadlocks were checked, since there is no --inv.");
            }
            println!("The outcome is: NoError (simulation)");
            0
        }
        Ok(Outcome::Observed(t, i)) => {
            save(&t);
            println!("The outcome is: Reached ({} holds in the last state)\n{only}", opt.observe[i]);
            0
        }
        Ok(Outcome::NoError) if !opt.observe.is_empty() => {
            println!("The outcome is: NotReached ({}, up to {} steps)\n{only}", opt.observe.join(", "), opt.length);
            NOT_REACHED
        }
        Ok(Outcome::TooShort(n)) if !opt.observe.is_empty() => {
            let names = opt.observe.join(", ");
            println!("The outcome is: NotReached ({names}, and no execution has more than {n} steps)\n{only}");
            NOT_REACHED
        }
        Ok(Outcome::NoError) => {
            println!("The outcome is: NoError (up to {} steps)", opt.length);
            if !inv {
                println!("Only deadlocks were checked, since there is no --inv or --temporal.");
            }
            0
        }
        Ok(Outcome::TooShort(n)) => {
            println!("The outcome is: NoError (no execution has more than {n} steps)");
            0
        }
        Ok(Outcome::Inductive) => {
            let name = opt.inductive.as_deref().unwrap_or_default();
            println!("The outcome is: NoError (in any number of steps, since {name} is an inductive invariant)");
            if inv {
                println!("The other invariants follow from it. Deadlocks were not checked.");
            } else {
                println!("Nothing else was checked, since there is no --inv.");
            }
            0
        }
        Ok(Outcome::Violation(t, what)) => {
            save(&t);
            println!("The outcome is: Error ({what})");
            12
        }
        Ok(Outcome::Violations(all, why)) => {
            for (i, (t, what)) in all.iter().enumerate() {
                println!("Error {}: {what}", i + 1);
                save_as(t, i + 1);
            }
            if let Some(w) = why {
                println!("There can be more errors, because the search was not complete. {w}");
            }
            println!("Found {} error(s)\nThe outcome is: Error", all.len());
            12
        }
        Ok(Outcome::Deadlock(t)) => {
            save(&t);
            println!("The outcome is: Error (deadlock)");
            12
        }
        Ok(Outcome::Unknown(why)) => {
            println!("The outcome is: Unknown (Z3: {why})");
            124
        }
        Err(e) => {
            eprintln!("{e}");
            println!("The outcome is: NotChecked");
            if matches!(e, ir::Error::Unsupported(_)) { 75 } else { 255 }
        }
    }
}

/// Checks a .qnt file. If there are several modules to check, it is only "no error" if all of them have none.
fn run_qnt(spec: &Spec, opt: &Options, out: Option<&str>) -> i32 {
    let r = match modules::check_file(spec, opt) {
        Ok(r) => r,
        Err(e) => return report(Err(ir::Error::Input(e)), opt, true, out),
    };
    let nothing = r.checked.is_empty();
    for x in &r.skipped {
        println!("Not checked: module {}, {}", x.module, x.why);
    }
    if nothing {
        // The module that was asked for says best what is wrong.
        // For an observation, it is the first module that could have been searched for it.
        let found = r.skipped.iter().position(|x| x.error.to_string().contains("(given with --observation)"));
        let first = r.skipped.into_iter().nth(found.unwrap_or(0)).map(|x| x.error);
        return report(Err(first.unwrap_or(ir::Error::Input("the file has no module".into()))), opt, true, out);
    }
    let several = r.checked.len() > 1;
    let (mut codes, mut searched) = (vec![], vec![]);
    for c in r.checked {
        if several {
            println!("== module {}, --init={} --step={}", c.module, c.init, c.next);
        }
        let opt = Options { observe: c.observe, ..opt.clone() };
        codes.push(report(c.result, &opt, c.inv, out));
        searched.extend(opt.observe);
    }
    for m in r.left {
        let why = if opt.observe.is_empty() { "error" } else { "observation" };
        println!("Not checked: module {m}, because of the {why} before");
    }
    // An error that was found counts, even if another module could not be checked. The same holds for an observation.
    let order: &[i32] = if opt.observe.is_empty() { &[12, 255, 75, 124, 0] } else { &[0, 255, 75, 124, NOT_REACHED] };
    let worst = *order.iter().find(|c| codes.contains(c)).expect("report() gives no other code");
    let nowhere: Vec<&str> = opt.observe.iter().filter(|x| !searched.contains(x)).map(|x| &**x).collect();
    if worst == NOT_REACHED && !nowhere.is_empty() {
        let e = format!("no module that was checked has all names of the observation {}", nowhere.join(", "));
        return report(Err(ir::Error::Input(e)), opt, true, out);
    }
    if several {
        let text = match worst {
            0 if !opt.observe.is_empty() => "Reached (in the last of these modules)".into(),
            NOT_REACHED => format!("NotReached (in any of the {} modules that were checked)", codes.len()),
            0 if opt.simulate.is_some() => format!("NoError (simulation, in all {} modules that were checked)", codes.len()),
            0 => format!("NoError (in all {} modules that were checked)", codes.len()),
            12 => "Error (in the last of these modules)".into(),
            124 => "Unknown (Z3 gave no answer for some of these modules)".into(),
            _ => "NotChecked (some of these modules cannot be checked)".into(),
        };
        println!("== together\nThe outcome is: {text}");
    }
    worst
}
