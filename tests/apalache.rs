//! The same specs and options must give the same exit code as Apalache. Its own integration tests are in
//! `tests/apalache`.

use serde_json::{json, Value as J};
use std::process::Command;

/// The lines of `expected.txt`, or of the files in `expected`, without the comments
fn expected(dir: &str) -> Vec<String> {
    let mut files: Vec<_> = match std::fs::read_dir(format!("{dir}/expected")) {
        Ok(all) => all.map(|f| f.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "txt")).collect(),
        Err(_) => vec![format!("{dir}/expected.txt").into()],
    };
    files.sort();
    let lines = files.iter().flat_map(|f| std::fs::read_to_string(f).unwrap().lines().map(String::from).collect::<Vec<_>>());
    lines.filter(|l| !l.starts_with('#')).collect()
}

/// Runs the specs of a directory with the options in `expected`.
fn compare(dir: &str, at_least: usize) {
    let dir = format!("{}/tests/{dir}", env!("CARGO_MANIFEST_DIR"));
    let (mut n, mut bad) = (0, vec![]);
    for line in &expected(&dir) {
        let (line, errors) = line.split_once(" # ").map_or((&line[..], None), |(l, n)| (l, n.strip_suffix(" errors")));
        let mut w = line.split(' ');
        let (want, spec) = (w.next().unwrap().parse::<i32>().unwrap(), w.next().unwrap());
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache"))
            .args(["check", "--quiet", "--timeout=60"])
            .args(w)
            .arg(format!("{dir}/{spec}.json"))
            .current_dir(&dir) // for --config
            .output()
            .unwrap();
        n += 1;
        let count = errors.map(|n| format!("Found {n} error(s)"));
        if r.status.code() != Some(want) || count.is_some_and(|c| !String::from_utf8_lossy(&r.stdout).contains(&c)) {
            bad.push(format!("{line}: {:?} {}", r.status.code(), String::from_utf8_lossy(&r.stderr)));
        }
    }
    assert!(n >= at_least, "only {n} tests found");
    assert!(bad.is_empty(), "{} of {n} differ:\n{}", bad.len(), bad.join("\n"));
}

#[test]
fn same_results_as_apalache() {
    compare("apalache", 140);
}

/// The examples of Quint, compiled by `quint`.
#[test]
fn same_results_as_apalache_for_quint() {
    compare("quint", 50);
}

/// Our own specs, for mistakes that the others do not notice.
#[test]
fn own_specs() {
    compare("specs", 1124);
}

/// An invariant I and the temporal property []I are the same. So the results of Apalache for the invariants above are also the
/// ones for this property, although Apalache itself misses some of them, since it needs a loop. If I is about a step, the property
/// is [][I]_vars, since []I is not allowed.
#[test]
fn always_is_an_invariant() {
    let tests = format!("{}/tests", env!("CARGO_MANIFEST_DIR"));
    let tmp = std::env::temp_dir().join(format!("rapalache-always-{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();
    let (mut n, mut steps, mut bad) = (0, 0, vec![]);
    for dir in ["apalache", "specs"] {
        // 255 is for a temporal property as an invariant. Inside of [], it is fine. An inductive invariant starts from other states.
        for line in expected(&format!("{tests}/{dir}")).iter().filter(|l| !l.starts_with("255") && !l.contains("--inductive") && !l.contains("--config") && !l.contains("--view")) {
            let words: Vec<&str> = line.split(' ').collect();
            let Some(inv) = words.iter().find_map(|w| w.strip_prefix("--inv=")).filter(|i| !i.contains(',')) else { continue };
            let mut j: J = serde_json::from_str(&std::fs::read_to_string(format!("{tests}/{dir}/{}.json", words[1])).unwrap()).unwrap();
            let declarations = j["modules"][0]["declarations"].as_array_mut().unwrap();
            let Some(mut d) = declarations.iter().find(|d| d["name"] == inv).cloned() else { continue };
            if d["formalParams"].as_array().is_some_and(|p| !p.is_empty()) {
                continue; // a trace invariant
            }
            let vars = declarations.iter().filter(|d| d["kind"] == "TlaVarDecl");
            let vars: Vec<J> = vars.map(|d| json!({"type": d["type"], "kind": "NameEx", "name": d["name"]})).collect();
            let types: Vec<&str> = vars.iter().map(|v| v["type"].as_str().unwrap()).collect();
            let all = json!({"type": format!("<<{}>>", types.join(", ")), "kind": "OperEx", "oper": "TUPLE", "args": vars});
            let op = |o: &str, args: Vec<J>| json!({"type": "Bool", "kind": "OperEx", "oper": o, "args": args});
            let body = d["body"].take();
            d["name"] = json!("Always");
            let quint = !d["expr"].is_null();
            if quint {
                d["expr"] = json!({"id": "always", "kind": "app", "opcode": "always", "args": [d["expr"].take()]});
                declarations.push(d);
                j["types"][json!("always").to_string()] = json!({"type": {"kind": "bool"}});
            } else {
                d["body"] = op("GLOBALLY", vec![body.clone()]);
                declarations.push(d.clone());
                d["name"] = json!("AlwaysStep");
                d["body"] = op("GLOBALLY", vec![op("STUTTER", vec![body, all])]);
                declarations.push(d);
            }
            let file = tmp.join("spec.json");
            std::fs::write(&file, j.to_string()).unwrap();
            let run = |property: &str| {
                let options = words[2..].iter().filter(|w| !w.starts_with("--inv="));
                let mut c = Command::new(env!("CARGO_BIN_EXE_rapalache"));
                c.args(["check", "--quiet", "--timeout=60", property]).args(options).arg(&file);
                c.output().unwrap()
            };
            let mut r = run("--temporal=Always");
            if String::from_utf8_lossy(&r.stderr).contains("always(A.orKeep(e))") {
                r = run("--temporal=AlwaysStep");
                steps += 1;
            }
            if String::from_utf8_lossy(&r.stderr).contains("Gen in the temporal property") {
                continue; // not supported, unlike in an invariant
            }
            n += 1;
            if r.status.code() != Some(words[0].parse().unwrap()) {
                bad.push(format!("{line}: {:?} {}", r.status.code(), String::from_utf8_lossy(&r.stderr)));
            }
        }
    }
    std::fs::remove_dir_all(&tmp).unwrap();
    assert!(n >= 100 && steps >= 28, "only {n} tests found, {steps} of them about steps");
    assert!(bad.is_empty(), "{} of {n} differ:\n{}", bad.len(), bad.join("\n"));
}

/// What rapalache cannot check must never look like "no error".
#[test]
fn unsupported_is_not_ok() {
    let spec = r#"{"name":"ApalacheIR","modules":[{"kind":"TlaModule","name":"M","declarations":[
        {"type":"Int","kind":"TlaVarDecl","name":"x"},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Init","formalParams":[],"isRecursive":false,"body":
          {"type":"Bool","kind":"OperEx","oper":"EQ","args":[{"type":"Int","kind":"NameEx","name":"x"},
          {"type":"Int","kind":"ValEx","value":{"kind":"TlaInt","value":0}}]}},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Next","formalParams":[],"isRecursive":false,"body":
          {"type":"Bool","kind":"OperEx","oper":"UNCHANGED","args":[{"type":"Int","kind":"NameEx","name":"x"}]}},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Inv","formalParams":[],"isRecursive":false,"body":
          {"type":"Bool","kind":"OperEx","oper":"NoSuchOperator","args":[]}},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Before","formalParams":[],"isRecursive":false,"body":
          {"type":"Bool","kind":"OperEx","oper":"OR","args":[{"type":"Bool","kind":"ValEx","value":{"kind":"TlaBool","value":true}},
          {"type":"Bool","kind":"OperEx","oper":"NoSuchOperator","args":[]}]}}]}]}"#;
    let f = std::env::temp_dir().join(format!("rapalache-{}.json", std::process::id()));
    std::fs::write(&f, spec).unwrap();
    let run = |inv: &str| {
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).args(["check", inv]).arg(&f).output().unwrap();
        r.status.code()
    };
    assert_eq!(run("--no-deadlock"), Some(0));
    assert_eq!(run("--inv=Inv"), Some(75));
    // Nothing needs the value here.
    assert_eq!(run("--inv=Before"), Some(0));
    assert_eq!(run("--inv=Missing"), Some(255));
    std::fs::remove_file(&f).unwrap();
}

/// What a configuration file of TLC says, and Apalache ignores or reads in another way.
#[test]
fn configuration_is_not_ignored() {
    let tests = format!("{}/tests/specs", env!("CARGO_MANIFEST_DIR"));
    let constants = std::fs::read_to_string(format!("{tests}/configs/none.cfg")).unwrap().replace("INIT Init NEXT Next", "");
    let file = std::env::temp_dir().join(format!("rapalache-{}.cfg", std::process::id()));
    let run = |config: &str, option: &str, want: i32, message: &str| {
        std::fs::write(&file, format!("{constants} {config}")).unwrap();
        let mut c = Command::new(env!("CARGO_BIN_EXE_rapalache"));
        c.args(["check", "--length=4", "--no-deadlock", option]).arg(format!("--config={}", file.display()));
        let r = c.arg(format!("{tests}/Settings.json")).output().unwrap();
        let e = String::from_utf8_lossy(&r.stderr).into_owned();
        assert!(r.status.code() == Some(want) && e.contains(message), "{config} {option}: {:?} {e}", r.status.code());
    };
    let names = "INIT Init NEXT Next";
    run(&format!("{names} CONSTRAINT BelowSmall"), "--inv=Below", 75, "CONSTRAINT");
    run(&format!("{names} ACTION_CONSTRAINTS BelowSmall"), "--inv=Below", 75, "ACTION_CONSTRAINT");
    run(&format!("{names} POSTCONDITION Below"), "--inv=Below", 75, "POSTCONDITION");
    run(&format!("{names} CONSTANT N = 1"), "--inv=Below", 255, "N two values");
    run(&format!("{names} CONSTANT Foo = 1"), "--inv=Below", 255, "Foo in the configuration");
    run(&format!("{names} CONSTANT Inc <- Small"), "--inv=Below", 75, "parameters");
    run(&format!("{names} CONSTANT Limit <- Self"), "--inv=Below", 75, "too deeply");
    run(&format!("{names} INIT Init2"), "--inv=Below", 255, "INIT twice");
    run(&format!("{names} SPECIFICATION Spec"), "--inv=Below", 255, "or SPECIFICATION");
    run("SPECIFICATION Fair", "--temporal=Reach", 75, "fairness");
    run("SPECIFICATION Fair", "--inv=Below", 0, "");
    run("SPECIFICATION WithParameter", "--inv=Below", 255, "has parameters");
    run("SPECIFICATION Long", "--inv=Below", 75, "another form");
    // [][Next]_x allows every change of `done`.
    run("SPECIFICATION Other", "--inv=Below", 75, "with the variable done");
    run("SPECIFICATION Spec CONSTANT vars <- vars", "--inv=Below", 75, "with the variable");
    run("SPECIFICATION Spec", "--init=Init2", 255, "cannot replace");
    run("INIT Init INVARIANT Below NEXT Next", "--inv=Below", 0, "");
    run(&format!("{names} INVARIANT NoneDone"), "--inductive-invariant=Ind", 12, "");
    run(&format!("{names} PROPERTY AlwaysBelow"), "--inductive-invariant=Ind", 255, "temporal property");
    run(&format!("{names} CHECK_DEADLOCK TRUE CHECK_DEADLOCK FALSE"), "--inv=Below", 255, "CHECK_DEADLOCK");
    std::fs::remove_file(&file).unwrap();
}

/// A value that TLA+ does not specify could be another one each time, and then the same violation would count again.
#[test]
fn view_has_one_value() {
    let spec = format!("{}/tests/specs/Views.json", env!("CARGO_MANIFEST_DIR"));
    for (init, inv, view) in [("Init", "Small", "VOutside"), ("InitD", "Nothing", "VD"), ("InitApp", "Nothing", "VApp")] {
        let names = [format!("--init={init}"), format!("--inv={inv}"), format!("--view={view}")];
        let options = ["check", "--cinit=CInit", "--length=2", "--max-error=100"];
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).args(options).args(names).arg(&spec).output().unwrap();
        assert_eq!(r.status.code(), Some(75), "{view}");
        assert!(String::from_utf8_lossy(&r.stderr).contains("a --view with a value that TLA+ does not specify"), "{view}");
    }
}

/// After the violations that are found, a value that TLA+ does not specify can hide others, and so can an assert that fails.
#[test]
fn says_that_there_can_be_more_errors() {
    let spec = format!("{}/tests/specs/MayFail.json", env!("CARGO_MANIFEST_DIR"));
    for (next, errors, more) in [("first", 1, true), ("last", 1, false), ("not1", 3, true)] {
        let options = ["check", "--init=two", "--inv=not2", "--length=2", "--max-error=9", "--view=view"];
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).args(options).arg(format!("--next={next}")).arg(&spec).output().unwrap();
        assert_eq!(r.status.code(), Some(12), "{next}");
        let out = String::from_utf8_lossy(&r.stdout);
        assert!(out.contains(&format!("Found {errors} error(s)")), "{next}: {out}");
        assert_eq!(out.contains("There can be more errors"), more, "{next}: {out}");
    }
}

/// An operator with a number of arguments that it cannot have is a mistake in the input, and nothing is checked.
#[test]
fn counts_the_arguments() {
    const SPEC: &str = r#"{"name":"ApalacheIR","modules":[{"kind":"TlaModule","name":"D","declarations":[
        {"type":"Int","kind":"TlaVarDecl","name":"x"},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Init","formalParams":[],"isRecursive":false,"body":IS_0},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Next","formalParams":[],"isRecursive":false,"body":NEXT},
        {"type":"(() => Bool)","kind":"TlaOperDecl","name":"Inv","formalParams":[],"isRecursive":false,"body":INV}]}]}"#;
    let call = |o: &str, args: &[&str]| format!(r#"{{"type":"Bool","kind":"OperEx","oper":"{o}","args":[{}]}}"#, args.join(","));
    let (x, zero) = (r#"{"type":"Int","kind":"NameEx","name":"x"}"#, r#"{"type":"Int","kind":"ValEx","value":{"kind":"TlaInt","value":0}}"#);
    let (is_0, step) = (call("EQ", &[x, zero]), call("EQ", &[&call("PRIME", &[x]), zero]));
    let file = std::env::temp_dir().join(format!("rapalache-arguments-{}.json", std::process::id()));
    let run = |next: &str, inv: &str| {
        std::fs::write(&file, SPEC.replace("IS_0", &is_0).replace("NEXT", next).replace("INV", inv)).unwrap();
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).args(["check", "--length=1", "--inv=Inv"]).arg(&file).output().unwrap();
        (r.status.code(), String::from_utf8_lossy(&r.stderr).into_owned())
    };
    assert_eq!(run(&step, &is_0).0, Some(0));
    for (o, n) in [("IF_THEN_ELSE", 2), ("IMPLIES", 1), ("CASE", 1), ("CASE", 3), ("CASE_OTHER", 0), ("EXCEPT", 2), ("FUN_APP", 0), ("EXISTS3", 1), ("PRIME", 2)] {
        for (r, place) in [(run(&call(o, &vec![&step[..]; n]), &is_0), "Next"), (run(&step, &call(o, &vec![&is_0[..]; n])), "Inv")] {
            assert_eq!(r.0, Some(255), "{o} in {place}");
            assert!(r.1.contains("with other arguments than it has"), "{o} in {place}: {}", r.1);
        }
    }
    std::fs::remove_file(file).unwrap();
}

/// `--config-file`, and the files that are used without it
#[test]
fn options_from_a_file() {
    let specs = format!("{}/tests/specs", env!("CARGO_MANIFEST_DIR"));
    let dir = std::env::temp_dir().join(format!("rapalache-settings-{}", std::process::id()));
    std::fs::create_dir_all(dir.join("home/.tlaplus")).unwrap();
    let run_with = |at: &std::path::Path, options: &[&str], variable: bool| {
        let mut c = Command::new(env!("CARGO_BIN_EXE_rapalache"));
        c.arg("check").args(options).current_dir(at).env("HOME", dir.join("home"));
        let r = if variable { c.env("CONFIG_FILE", dir.join("file.json")) } else { c.env_remove("CONFIG_FILE") };
        let r = r.output().unwrap();
        (r.status.code(), String::from_utf8_lossy(&[r.stdout, r.stderr].concat()).into_owned())
    };
    let run = |at: &std::path::Path, options: &[&str]| run_with(at, options, false);
    let (file, spec) = (dir.join("file.json"), format!("{specs}/Settings.json"));
    let option = format!("--config-file={}", file.display());
    let (mut n, mut bad) = (0, vec![]);
    for line in std::fs::read_to_string(format!("{specs}/settings.txt")).unwrap().lines().filter(|l| !l.starts_with('#')) {
        let [code, text, more] = line.split('|').collect::<Vec<_>>()[..] else { panic!("{line}") };
        std::fs::write(&file, text).unwrap();
        // The file can also name the spec.
        let spec = Some(&*spec).filter(|_| !text.contains("source"));
        let options: Vec<&str> = [Some(&*option), spec].into_iter().flatten().chain(more.split_whitespace()).collect();
        let (got, out) = run(specs.as_ref(), &options);
        n += 1;
        if got != code.parse().ok() {
            bad.push(format!("{line}: {got:?} {out}"));
        }
    }
    assert!(n > 50 && bad.is_empty(), "{} of {n} differ:\n{}", bad.len(), bad.join("\n"));

    // The file here comes before the one in the home directory, and --config-file before both.
    let says = |length: usize| format!(r#"{{"source": "~/Settings.json", "checker": {{"cinit": "CInit", "length": {length}, "inv": ["BelowSmall"]}}}}"#);
    std::fs::copy(&spec, dir.join("home/Settings.json")).unwrap();
    std::fs::write(dir.join("home/.tlaplus/apalache.json"), says(2)).unwrap();
    assert_eq!(run(&dir, &[]).0, Some(12));
    std::fs::write(dir.join(".apalache.json"), says(1)).unwrap();
    assert_eq!(run(&dir, &[]).0, Some(0));
    std::fs::write(&file, says(3)).unwrap();
    assert_eq!(run(&dir, &[&option]).0, Some(12));
    assert_eq!(run_with(&dir, &[], true).0, Some(12));
    std::fs::write(dir.join("old.cfg"), says(1)).unwrap();
    let (code, out) = run(&dir, &["--config-file=old.cfg"]);
    assert!(code == Some(255) && out.contains("needs JSON"), "{out}");
    std::fs::remove_dir_all(dir).unwrap();
}

/// With enough runs, a simulation finds the same as a search of everything, for small specs.
#[test]
fn simulation() {
    let run = |spec: &str, options: &str| {
        let spec = format!("{}/tests/specs/{spec}.json", env!("CARGO_MANIFEST_DIR"));
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).arg("simulate").args(options.split(' ')).arg(spec).output().unwrap();
        (r.status.code().unwrap(), String::from_utf8_lossy(&r.stdout).into_owned() + &String::from_utf8_lossy(&r.stderr))
    };
    let views = |options: &str| run("Views", &format!("--cinit=CInit --seed=5 --length=3 {options}"));
    for (options, code) in [
        ("--inv=Small", 12), ("--inv=Never", 0), ("--inv=StepUp", 12), ("--inv=Start", 12), ("--inv=Back", 12), ("--inv=WithN", 12),
        // Only one sequence of transitions reaches it.
        ("--inv=Small2,Never", 12), ("--inv=Never --next=Up", 12), ("--inv=Never --next=Up --no-deadlock", 0),
        ("--inv=Never --temporal=Later", 75), ("--inv=Small --view=VInt --max-error=2", 255), ("--inv=Missing", 255), ("--max-run=0", 255),
    ] {
        let (got, text) = views(options);
        assert_eq!(got, code, "{options}: {text}");
        assert!(code != 0 || text.contains("Others were not checked"), "{text}");
    }
    // No run can be checked, or Z3 gives up for some transitions.
    assert_eq!(run("Outside", "--no-deadlock --length=2 --max-run=3 --inv=LenBad").0, 75);
    assert_eq!(run("Hard", "--timeout=1 --max-run=2 --length=1 --inv=Inv").0, 124);
    for seed in 1..4 {
        assert_eq!(run("Late", &format!("--timeout=1 --max-run=2 --length=8 --seed={seed}")).0, 12);
    }
    // The seed decides, and a single run does not see everything.
    let codes = || (0..20).map(|i| run("Views", &format!("--cinit=CInit --inv=Small --length=2 --max-run=1 --seed={i}")).0).collect::<Vec<_>>();
    let first = codes();
    assert!(first.contains(&0) && first.contains(&12) && first == codes(), "{first:?}");
}
