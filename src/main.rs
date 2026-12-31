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
  --init=NAME      the initial predicate or action [init for Quint, Init for TLA+]
  --next=NAME      the transition predicate or action, also --step [step for Quint, Next for TLA+]
  --inv=A,B        invariants to check: state or action invariants. Also --invariant
  --main=NAME      the main module of a .qnt file [the name of the file]
  --cinit=NAME     the predicate that gives the CONSTANTS their values
  --length=N       the maximal number of steps, also --max-steps [10]
  --no-deadlock    do not report a state without a next one
  --timeout=S      a limit for each query to Z3, in seconds [none]
  --out-itf=FILE   write a counterexample in the Informal Trace Format
  --quiet          print only the outcome

Exit codes: 0 no error up to the length, 12 a violation or a deadlock,
75 an unsupported feature, 124 Z3 gave no answer, 255 a mistake in the input";

/// Runs `quint compile`, or the program in the environment variable QUINT.
fn compile(file: &str, main: Option<&str>, init: Option<&str>, next: Option<&str>, inv: &[String]) -> Result<String, String> {
    let quint = std::env::var("QUINT").unwrap_or_else(|_| "quint".into());
    let mut c = std::process::Command::new(&quint);
    c.args(["compile", "--target=json"]);
    for (k, v) in [("main", main), ("init", init), ("step", next)] {
        if let Some(v) = v {
            c.arg(format!("--{k}={v}"));
        }
    }
    if !inv.is_empty() {
        c.arg(format!("--invariant={}", inv.iter().map(|i| format!("({i})")).collect::<Vec<_>>().join(" and ")));
    }
    let r = c.arg(file).output().map_err(|e| format!("Cannot run {quint}, which reads .qnt files: {e}"))?;
    if !r.status.success() {
        return Err(format!("{quint} compile failed:\n{}", String::from_utf8_lossy(&r.stderr).trim_end()));
    }
    String::from_utf8(r.stdout).map_err(|e| e.to_string())
}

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
    let src = if qnt {
        compile(&file, main.as_deref(), init.as_deref(), next.as_deref(), &opt.inv)
    } else {
        std::fs::read_to_string(&file).map_err(|e| format!("Cannot read {file}: {e}"))
    };
    let module = match src.map(|s| ir::read_module(&s)) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("{e}");
            println!("The outcome is: NotChecked");
            return 255;
        }
    };
    if module.as_ref().is_ok_and(|m| m.quint) {
        // `quint compile` gives these names to what it was told to check.
        opt.init = "q::init".into();
        opt.next = "q::step".into();
        if !qnt {
            opt.init = init.unwrap_or(opt.init);
            opt.next = next.unwrap_or(opt.next);
        }
        let compiled = module.as_ref().is_ok_and(|m| m.defs.iter().any(|d| &*d.name == "q::inv"));
        if compiled && (qnt || opt.inv.is_empty()) {
            opt.inv = vec!["q::inv".into()];
        }
    } else {
        opt.init = init.unwrap_or(opt.init);
        opt.next = next.unwrap_or(opt.next);
    }
    let save = |t| {
        itf::print(t);
        if let Some(o) = &out {
            match std::fs::write(o, format!("{:#}\n", itf::itf(t))) {
                Ok(()) => println!("The trace is in {o}"),
                Err(e) => eprintln!("Cannot write {o}: {e}"),
            }
        }
    };
    match module.and_then(|m| check(&m, &opt)) {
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
