mod modules;

use modules::{Spec, TEMPORAL};
use rapalache::checker::{check, Options, Outcome};
use rapalache::{ir, itf};
use std::process::exit;

const HELP: &str = "\
rapalache: bounded symbolic model checking of Quint and TLA+, without a JVM (an unofficial port of Apalache)

Usage: rapalache check [OPTIONS] <FILE>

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
  --inductive-invariant=NAME
                   a state invariant that shows that no number of steps leads to a violation:
                   it holds at the start, each step keeps it, and it implies the invariants of --inv.
                   It has to say first which values each variable can have. --length does not matter then
  --main=NAME      the main module of a .qnt file [the name of the file, or if there is nothing
                   to check in it, all other modules of the file]
  --cinit=NAME     the predicate that gives the CONSTANTS their values
  --length=N       the maximal number of steps, also --max-steps [10]
  --no-deadlock    do not report a deadlock. This is when no execution can go on after some number of steps.
                   A single state without a next one is not reported if another execution goes on, as in Apalache
  --timeout=S      a limit for each query to Z3, in seconds [none]
  --out-itf=FILE   write a counterexample in the Informal Trace Format
  --quiet          print only the outcome

Exit codes: 0 no error up to the length, 12 a violation or a deadlock,
75 an unsupported feature, 124 Z3 gave no answer, 255 a mistake in the input";

fn usage(m: &str) -> ! {
    eprintln!("{m}\n\n{HELP}");
    exit(255)
}

fn main() {
    // The recursion follows the depth of the spec, so take more stack than the 8 MB of the main thread.
    let t = std::thread::Builder::new().stack_size(1 << 30).spawn(run).expect("cannot start a thread");
    exit(t.join().unwrap_or(255))
}

fn run() -> i32 {
    let mut opt = Options {
        init: "Init".into(),
        next: "Next".into(),
        inv: vec![],
        temporal: vec![],
        inductive: None,
        cinit: None,
        length: 10,
        deadlock: true,
        timeout: 0,
        quiet: false,
    };
    let (mut file, mut out, mut main, mut init, mut next) = (None, None, None, None, None);
    let mut args = std::env::args().skip(1);
    match args.next().as_deref() {
        Some("check") => (),
        Some("--help" | "-h" | "help") => {
            println!("{HELP}");
            return 0;
        }
        Some("--version") => {
            println!("rapalache {} with {}", env!("CARGO_PKG_VERSION"), z3::full_version());
            return 0;
        }
        _ => usage("Expected the command `check`."),
    }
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
            "--inductive-invariant" => opt.inductive = Some(text()),
            "--cinit" => opt.cinit = Some(text()),
            "--length" | "--max-steps" => opt.length = num() as usize,
            "--timeout" => opt.timeout = num(),
            "--out-itf" => out = Some(text()),
            "--no-deadlock" if matches!(v, None | Some("1" | "true")) => opt.deadlock = false,
            "--quiet" if v.is_none() => opt.quiet = true,
            _ if k.starts_with('-') => usage(&format!("Unknown option {a}")),
            _ if file.is_none() => file = Some(a),
            _ => usage("Expected one file."),
        }
    }
    let file = file.unwrap_or_else(|| usage("Expected a file."));
    let qnt = file.ends_with(".qnt");
    if main.is_some() && !qnt {
        usage("--main is only for .qnt files.");
    }
    if qnt {
        return run_qnt(&Spec { file, main, init, next }, &opt, out.as_deref());
    }
    let module = match std::fs::read_to_string(&file) {
        Ok(s) => ir::read_module(&s),
        Err(e) => return report(Err(ir::Error::Input(format!("Cannot read {file}: {e}"))), &opt, true, None),
    };
    if module.as_ref().is_ok_and(|m| m.quint) {
        // `quint compile` gives these names to what it was told to check.
        opt.init = "q::init".into();
        opt.next = "q::step".into();
        if opt.inv.is_empty() && module.as_ref().is_ok_and(|m| m.defs.iter().any(|d| &*d.name == "q::inv")) {
            opt.inv = vec!["q::inv".into()];
        }
        if opt.temporal.is_empty() && module.as_ref().is_ok_and(|m| m.defs.iter().any(|d| &*d.name == TEMPORAL)) {
            opt.temporal = vec![TEMPORAL.into()];
        }
    }
    opt.init = init.unwrap_or(opt.init);
    opt.next = next.unwrap_or(opt.next);
    let result = module.and_then(|m| check(&m, &opt));
    // The inductive invariant can be `q::inv` itself. Then there is no other one.
    let inv = !opt.temporal.is_empty() || opt.inv.iter().any(|i| Some(i) != opt.inductive.as_ref());
    report(result, &opt, inv, out.as_deref())
}

/// Prints the outcome for one module, and gives the exit code.
fn report(result: Result<Outcome, ir::Error>, opt: &Options, inv: bool, out: Option<&str>) -> i32 {
    let save = |t| {
        itf::print(t);
        if let Some(o) = out {
            match std::fs::write(o, format!("{:#}\n", itf::itf(t))) {
                Ok(()) => println!("The trace is in {o}"),
                Err(e) => eprintln!("Cannot write {o}: {e}"),
            }
        }
    };
    match result {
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
        Ok(Outcome::NoLoop(name)) => {
            println!("The outcome is: NoError (up to {} steps)", opt.length);
            println!(
                "But no execution of up to {} steps comes back to one of its states. So whether something happens at some time, \
                 as {name} says, was not checked. A larger --length can help, or fewer values for the variables.",
                opt.length
            );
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
        let first = r.skipped.into_iter().next().map(|x| x.error);
        return report(Err(first.unwrap_or(ir::Error::Input("the file has no module".into()))), opt, true, out);
    }
    let several = r.checked.len() > 1;
    let mut codes = vec![];
    for c in r.checked {
        if several {
            println!("== module {}, --init={} --step={}", c.module, c.init, c.next);
        }
        codes.push(report(c.result, opt, c.inv, out));
    }
    for m in r.left {
        println!("Not checked: module {m}, because of the error before");
    }
    // An error that was found counts, even if another module could not be checked.
    let worst = [12, 255, 75, 124].into_iter().find(|c| codes.contains(c)).unwrap_or(0);
    if several {
        let text = match worst {
            0 => format!("NoError (in all {} modules that were checked)", codes.len()),
            12 => "Error (in the last of these modules)".into(),
            124 => "Unknown (Z3 gave no answer for some of these modules)".into(),
            _ => "NotChecked (some of these modules cannot be checked)".into(),
        };
        println!("== together\nThe outcome is: {text}");
    }
    worst
}
