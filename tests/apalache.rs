//! The same specs and options must give the same exit code as Apalache. Its own integration tests are in
//! `tests/apalache`.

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
    compare("apalache", 80);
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
