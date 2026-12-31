use rapalache::checker::{check, Options, Outcome};
use rapalache::{ir, itf};
use std::process::exit;

const HELP: &str = "\
rapalache: bounded symbolic model checking of TLA+, without a JVM (an unofficial port of Apalache)

Usage: rapalache check [OPTIONS] <spec.json>

The input is Apalache's intermediate representation: `apalache-mc typecheck --output=spec.json Spec.tla`

Options:
  --init=NAME      the initial predicate [Init]
  --next=NAME      the transition predicate [Next]
  --inv=A,B        invariants to check: state or action invariants
  --cinit=NAME     the predicate that gives the CONSTANTS their values
  --length=N       the maximal number of steps [10]
  --no-deadlock    do not report a state without a next one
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
        cinit: None,
        length: 10,
        deadlock: true,
        timeout: 0,
        quiet: false,
    };
    let (mut file, mut out) = (None, None);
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
            "--init" => opt.init = text(),
            "--next" => opt.next = text(),
            "--inv" => opt.inv.extend(text().split(',').map(|s| s.trim().to_string())),
            "--cinit" => opt.cinit = Some(text()),
            "--length" => opt.length = num() as usize,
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
    let src = match std::fs::read_to_string(&file) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("Cannot read {file}: {e}");
            return 255;
        }
    };
    let save = |t| {
        itf::print(t);
        if let Some(o) = &out {
            match std::fs::write(o, format!("{:#}\n", itf::itf(t))) {
                Ok(()) => println!("The trace is in {o}"),
                Err(e) => eprintln!("Cannot write {o}: {e}"),
            }
        }
    };
    match ir::read_module(&src).and_then(|m| check(&m, &opt)) {
        Ok(Outcome::NoError) => {
            println!("The outcome is: NoError (up to {} steps)", opt.length);
            if opt.inv.is_empty() {
                println!("Only deadlocks were checked, since there is no --inv.");
            }
            0
        }
        Ok(Outcome::TooShort(n)) => {
            println!("The outcome is: NoError (no execution has more than {n} steps)");
            0
        }
        Ok(Outcome::Violation(t, inv)) => {
            save(&t);
            println!("The outcome is: Error ({inv} is violated)");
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
