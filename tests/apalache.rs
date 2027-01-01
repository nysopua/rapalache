//! The same specs and options must give the same exit code as Apalache. Its own integration tests are in
//! `tests/apalache`.

use serde_json::{json, Value as J};
use std::process::Command;

/// Runs the specs of a directory with the options in its `expected.txt`.
fn compare(dir: &str, at_least: usize) {
    let dir = format!("{}/tests/{dir}", env!("CARGO_MANIFEST_DIR"));
    let list = std::fs::read_to_string(format!("{dir}/expected.txt")).unwrap();
    let (mut n, mut bad) = (0, vec![]);
    for line in list.lines().filter(|l| !l.starts_with('#')) {
        let mut w = line.split(' ');
        let (want, spec) = (w.next().unwrap().parse::<i32>().unwrap(), w.next().unwrap());
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache"))
            .args(["check", "--quiet", "--timeout=60"])
            .args(w)
            .arg(format!("{dir}/{spec}.json"))
            .output()
            .unwrap();
        n += 1;
        if r.status.code() != Some(want) {
            bad.push(format!("{line}: {:?} {}", r.status.code(), String::from_utf8_lossy(&r.stderr)));
        }
    }
    assert!(n >= at_least, "only {n} tests found");
    assert!(bad.is_empty(), "{} of {n} differ:\n{}", bad.len(), bad.join("\n"));
}

#[test]
fn same_results_as_apalache() {
    compare("apalache", 93);
}

/// The examples of Quint, compiled by `quint`.
#[test]
fn same_results_as_apalache_for_quint() {
    compare("quint", 50);
}

/// Our own specs, for mistakes that the others do not notice.
#[test]
fn own_specs() {
    compare("specs", 6);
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
        let list = std::fs::read_to_string(format!("{tests}/{dir}/expected.txt")).unwrap();
        // 255 is for a temporal property as an invariant. Inside of [], it is fine. An inductive invariant starts from other states.
        for line in list.lines().filter(|l| !l.starts_with('#') && !l.starts_with("255") && !l.contains("--inductive")) {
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
          {"type":"Bool","kind":"OperEx","oper":"NoSuchOperator","args":[]}}]}]}"#;
    let f = std::env::temp_dir().join(format!("rapalache-{}.json", std::process::id()));
    std::fs::write(&f, spec).unwrap();
    let run = |inv: &str| {
        let r = Command::new(env!("CARGO_BIN_EXE_rapalache")).args(["check", inv]).arg(&f).output().unwrap();
        r.status.code()
    };
    assert_eq!(run("--no-deadlock"), Some(0));
    assert_eq!(run("--inv=Inv"), Some(75));
    assert_eq!(run("--inv=Missing"), Some(255));
    std::fs::remove_file(&f).unwrap();
}
