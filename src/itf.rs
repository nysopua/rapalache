//! Counterexamples: as text, and in the Informal Trace Format
//! (<https://apalache-mc.org/docs/adr/015adr-trace.html>).

use crate::checker::{Trace, Value};
use serde_json::{json, Map, Value as J};

fn to_json(v: &Value) -> J {
    match v {
        Value::Bool(b) => json!(b),
        Value::Int(i) => json!({ "#bigint": i }),
        Value::Str(s) => json!(s),
        Value::Tup(xs) => json!({ "#tup": xs.iter().map(to_json).collect::<Vec<_>>() }),
        Value::Rec(fs) => J::Object(fs.iter().map(|(n, x)| (n.clone(), to_json(x))).collect()),
        Value::Set(xs) => json!({ "#set": xs.iter().map(to_json).collect::<Vec<_>>() }),
        Value::Seq(xs) => J::Array(xs.iter().map(to_json).collect()),
        Value::Fun(ps) => json!({ "#map": ps.iter().map(|(k, x)| json!([to_json(k), to_json(x)])).collect::<Vec<_>>() }),
        Value::Variant(tag, x) => json!({ "tag": tag, "value": to_json(x) }),
        Value::Name(n) => json!({ "#unserializable": n }),
    }
}

pub fn itf(t: &Trace) -> J {
    let vars: Vec<&str> = t.vars.iter().map(|v| &**v).collect();
    let params: Vec<&str> = t.consts.iter().map(|v| &**v).collect();
    let states = t.states.iter().enumerate().map(|(i, s)| {
        let mut o = Map::new();
        o.insert("#meta".into(), json!({ "index": i }));
        for n in t.vars.iter().chain(&t.consts) {
            if let Some(v) = s.get(n) {
                o.insert(n.to_string(), to_json(v));
            }
        }
        J::Object(o)
    });
    let mut j = json!({
        "#meta": { "format": "ITF", "description": "Created by rapalache" },
        "params": params,
        "vars": vars,
        "states": states.collect::<Vec<_>>(),
    });
    if let Some(i) = t.back_to {
        // The loop ends in the last state, which is the same as state i. So after it comes the state after i.
        j["loop"] = json!(i + 1);
    }
    j
}

fn to_tla(v: &Value) -> String {
    let all = |xs: &[Value]| xs.iter().map(to_tla).collect::<Vec<_>>().join(", ");
    match v {
        Value::Bool(b) => if *b { "TRUE" } else { "FALSE" }.into(),
        Value::Int(i) => i.clone(),
        Value::Str(s) => format!("\"{s}\""),
        Value::Fun(ps) => {
            let ps: Vec<_> = ps.iter().map(|(k, x)| format!("<<{}, {}>>", to_tla(k), to_tla(x))).collect();
            format!("SetAsFun({{{}}})", ps.join(", "))
        }
        Value::Variant(tag, x) => format!("Variant(\"{tag}\", {})", to_tla(x)),
        Value::Tup(xs) | Value::Seq(xs) => format!("<<{}>>", all(xs)),
        Value::Rec(fs) => {
            let fs: Vec<_> = fs.iter().map(|(n, x)| format!("{n} |-> {}", to_tla(x))).collect();
            format!("[{}]", fs.join(", "))
        }
        Value::Set(xs) => format!("{{{}}}", all(xs)),
        Value::Name(n) => n.to_string(),
    }
}

pub fn print(t: &Trace) {
    for c in &t.consts {
        if let Some(v) = t.states.first().and_then(|s| s.get(c)) {
            println!("CONSTANT {c} = {}", to_tla(v));
        }
    }
    for (i, s) in t.states.iter().enumerate() {
        println!("State {i}:");
        for n in &t.vars {
            if let Some(v) = s.get(n) {
                println!("  /\\ {n} = {}", to_tla(v));
            }
        }
    }
    if let Some(i) = t.back_to {
        println!("State {} is the same as state {i}, so the steps after state {i} can repeat forever.", t.states.len() - 1);
    }
}
