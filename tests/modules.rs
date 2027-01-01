//! Which modules of a .qnt file are checked. A program that repeats what `quint` said stands in for it, so that this
//! needs no `quint`. Apalache 0.62.3 gives the same exit code for each single module (with --length=3):
//! 0 for `far` and `last`, also with the invariant `small`, but 12 for `near` with it; 0 for `good`, 12 for `late`
//! (a deadlock); 0 for `machine`, but 12 with the invariant `zero`. rapalache does not support `broke`.

use std::process::Command;

fn run(args: &str) -> (i32, String, String) {
    let dir = format!("{}/tests/modules", env!("CARGO_MANIFEST_DIR"));
    let (file, options) = args.split_once(' ').unwrap_or((args, ""));
    let r = Command::new(env!("CARGO_BIN_EXE_rapalache"))
        .env("QUINT", format!("{dir}/quint"))
        .args(["check", "--quiet", "--length=3"])
        .args(options.split_whitespace())
        .arg(format!("{dir}/{file}.qnt"))
        .output()
        .unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
    (r.status.code().unwrap(), text(&r.stdout), text(&r.stderr))
}

fn has(text: &str, lines: &[&str]) {
    for l in lines {
        assert!(text.lines().any(|x| x == *l), "no line {l:?} in\n{text}");
    }
}

#[test]
fn all_modules_that_can_be_checked() {
    let (code, out, err) = run("several");
    assert_eq!(code, 0, "{out}{err}");
    let checked = ["far", "near", "last"].map(|m| format!("== module {m}, --init=init --step=step"));
    has(&out, &checked.each_ref().map(|s| &**s));
    has(&out, &["The outcome is: NoError (in all 3 modules that were checked)"]);
    has(&out, &["Not checked: module several, no value for the constants N"]);
    has(&out, &["Not checked: module library, quint finds no init and no Init"]);
    // They are in a file that this one imports.
    assert!(!(out + &err).contains("broke"));
}

#[test]
fn a_violation_in_any_module_counts() {
    let (code, out, err) = run("several --inv=small");
    assert_eq!(code, 12, "{out}{err}");
    has(&out, &["Not checked: module last, because of the error before"]);
    assert!(out.ends_with("The outcome is: Error (in the last of these modules)\n"), "{out}");
}

#[test]
fn a_module_that_cannot_be_checked_is_not_ok() {
    // One module is fine, one is not supported, and one has a deadlock.
    assert_eq!(run("broken").0, 12);
    assert_eq!(run("broken --no-deadlock").0, 75);
    assert_eq!(run("broken --main=good").0, 0);
    // Only the first one has this invariant.
    let (code, out, err) = run("broken --no-deadlock --inv=zero");
    assert_eq!(code, 255, "{out}{err}");
}

#[test]
fn init_and_next_if_there_is_no_step() {
    let (code, out, err) = run("first");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["Checking module machine with --init=Init --step=Next"]);
    assert_eq!(run("first --main=machine").0, 0);
    assert_eq!(run("first --inv=zero").0, 12);
}

/// `quint` would check the module `named` of the file that it imports. Apalache gives 12 for `machine` with `safe`.
#[test]
fn a_module_of_another_file_is_not_the_main_one() {
    assert_eq!(run("named --inv=safe").0, 12);
}

/// `wrong` has a constant, but the mistake is that its step says nothing about z. Apalache gives 255 for it.
#[test]
fn a_constant_does_not_hide_another_mistake() {
    let (code, out, err) = run("mistake");
    assert_eq!(code, 255, "{out}{err}");
}

/// `quint parse` nests an expression deeper than the usual limit of serde_json. Apalache gives 0.
#[test]
fn a_long_expression() {
    let (code, out, err) = run("long");
    assert_eq!(code, 0, "{out}{err}");
}

/// Apalache gives 0 for `comes` with each length and for `stays`, and 12 for `back`.
#[test]
fn temporal_properties() {
    let (code, out, err) = run("repeat --temporal=comes");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["The outcome is: NoError (up to 3 steps)"]);
    // After 2 steps, no execution is at an earlier state again. But each of them has had x = 2 by then, which is all that `comes` needs.
    assert_eq!(run("repeat --temporal=comes --length=2").0, 0);
    let (code, out, err) = run("repeat --temporal=comes --length=1");
    assert_eq!(code, 75, "{out}{err}");
    assert!(err.contains("no execution of up to 1 steps comes back to one of its states"), "{err}");
    assert_eq!(run("repeat --temporal=stays,comes").0, 0);

    let itf = std::env::temp_dir().join(format!("rapalache-{}.itf.json", std::process::id()));
    let (code, out, err) = run(&format!("repeat --temporal=back --out-itf={}", itf.display()));
    assert_eq!(code, 12, "{out}{err}");
    has(&out, &["State 3 is the same as state 2, so the steps after state 2 can repeat forever."]);
    // In this format, the loop ends in the last state. So it starts with the state after state 2.
    let trace = std::fs::read_to_string(&itf).unwrap();
    std::fs::remove_file(&itf).unwrap();
    assert!(trace.contains("\"loop\": 3"), "{trace}");
}

/// With `--main`, nothing else is checked instead.
#[test]
fn only_the_module_of_main() {
    assert_eq!(run("first --main=lib").0, 255);
    assert_eq!(run("several --main=several").0, 255);
    assert_eq!(run("several --main=far --inv=small").0, 0);
    assert_eq!(run("several --main=near --inv=small").0, 12);
}

/// Apalache gives 12 for `grows` with the invariant `not(high)`, and 0 for `still` and `stuck` (with --no-deadlock).
#[test]
fn an_observation_in_any_module_is_enough() {
    let (code, out, err) = run("observe --observation=high");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["The outcome is: NotReached (high, up to 3 steps)", "The outcome is: Reached (high holds in the last state)"]);
    has(&out, &["Not checked: module other, quint finds no high", "Not checked: module last, because of the observation before"]);
    assert!(out.ends_with("The outcome is: Reached (in the last of these modules)\n"), "{out}");
}

#[test]
fn not_reached_is_not_ok() {
    let (code, out, err) = run("observe --observation=huge");
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.ends_with("The outcome is: NotReached (in any of the 3 modules that were checked)\n"), "{out}");
    assert_eq!(run("observe --observation=high --main=still").0, 1);
    assert_eq!(run("observe --observation=high --main=grows").0, 0);
    // It is first reached in the state after step 2.
    assert_eq!(run("observe --observation=high --main=grows --length=2").0, 0);
    assert_eq!(run("observe --observation=high --main=grows --length=1").0, 1);
}

/// The end of all executions is no error here, and then the answer holds for any number of steps.
#[test]
fn a_deadlock_ends_the_search_for_an_observation() {
    let (code, out, err) = run("observe --observation=high --main=stuck");
    assert_eq!(code, 1, "{out}{err}");
    has(&out, &["The outcome is: NotReached (high, and no execution has more than 1 steps)"]);
}

#[test]
fn an_observation_that_is_not_there_is_a_mistake() {
    let (code, out, err) = run("observe --observation=nope");
    assert_eq!(code, 255, "{out}{err}");
    assert!(err.contains("Name 'nope' not found (given with --observation)"), "{err}");
    assert_eq!(run("observe --observation=high --main=other").0, 255);
    assert_eq!(run("observe --observation=high --inv=zero").0, 255);
    assert_eq!(run("observe --observation=high --inductive-invariant=zero").0, 255);
}

#[test]
fn the_first_of_several_observations() {
    let (code, out, err) = run("observe --observation=huge --observation=zero --main=still");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["The outcome is: Reached (zero holds in the last state)"]);
}

/// No module has all of them, but each module is searched for those that it has.
#[test]
fn several_observations_in_several_modules() {
    let (code, out, err) = run("observe --observation=high --observation=odd");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["Not searched for in module grows, which does not have all of its names: odd"]);
    let (code, out, err) = run("observe --observation=high --observation=odd --length=1");
    assert_eq!(code, 1, "{out}{err}");
    has(&out, &["The outcome is: NotReached (high, up to 1 steps)", "Not checked: module other, quint finds no high"]);
    // Nobody looked for `nope`, so this cannot be "not reached".
    assert_eq!(run("observe --observation=high --observation=nope").0, 0);
    let (code, out, err) = run("observe --observation=high --observation=nope --length=1");
    assert_eq!(code, 255, "{out}{err}");
}

/// What the main module does not have is searched for in the others.
#[test]
fn the_main_module_has_only_some_observations() {
    assert_eq!(run("partly --observation=low").0, 1);
    let (code, out, err) = run("partly --observation=low --observation=high");
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(run("partly --observation=low --observation=high --length=1").0, 1);
    assert_eq!(run("partly --observation=low --observation=high --main=partly").0, 255);
}

/// Apalache gives 0, 0, 0 for the three questions about `Even`, 0, 0, 12 for `Even` with `small` and for `Any`, and 0, 12
/// for `Three`.
#[test]
fn an_inductive_invariant() {
    // `notThree` is declared with `invariant`, so it is checked without being named.
    let (code, out, err) = run("induct --inductive-invariant=Even");
    assert_eq!(code, 0, "{out}{err}");
    has(&out, &["The outcome is: NoError (in any number of steps, since Even is an inductive invariant)"]);
    for (options, why) in [
        ("--inductive-invariant=Even --inv=small", "does not follow"),
        ("--inductive-invariant=Any", "does not follow"),
        ("--inductive-invariant=Three", "a step breaks"),
    ] {
        let (code, out, err) = run(&format!("induct {options}"));
        assert_eq!(code, 12, "{options}: {out}{err}");
        assert!(out.lines().last().unwrap().contains(why), "{options}: {out}");
    }
    let (code, out, err) = run("induct --inductive-invariant=Nope");
    assert_eq!(code, 255, "{out}{err}");
    assert!(err.contains("Name 'Nope' not found"), "{err}");
}

/// Apalache gives 0 for each of the three questions.
#[test]
fn an_inductive_invariant_of_an_instance() {
    let (code, out, err) = run("instance --inductive-invariant=Good --inv=safe");
    assert_eq!(code, 0, "{out}{err}");
}

/// `quint run` and goint give a violation for each of these modules, and rapalache would not give one for the first five.
#[test]
fn two_variables_that_quint_compile_mixes_up() {
    for (m, instance) in [("near", "proto"), ("deep", "proto"), ("far", "uses"), ("single", "proto"), ("passed", "proto")] {
        let file = if m == "passed" { m } else { "mixed" };
        let (code, out, err) = run(&format!("{file} --inv=apart --main={m}"));
        assert_eq!(code, 75, "{out}{err}");
        assert!(err.contains(&format!("as in `import {instance}(...) as p`")), "{err}");
    }
    for m in ["named", "unlike", "lone"] {
        let (code, out, err) = run(&format!("mixed --inv=apart --main={m}"));
        assert_eq!(code, 12, "{out}{err}");
    }
}

/// goint says the same for each of these modules, but for `unknown`, which it has no time for.
#[test]
fn assumes_of_other_modules() {
    for m in ["good", "two", "right"] {
        let (code, out, err) = run(&format!("assumes --main={m}"));
        assert_eq!(code, 0, "{out}{err}");
    }
    let wrong = [("zero", "positive", "ring"), ("minus", "more", "ring"), ("one", "several", "ring"), ("plain", "never", "odd"), ("wrong", "second", "literals")];
    for (m, assume, place) in wrong {
        let (code, out, err) = run(&format!("assumes --main={m}"));
        assert_eq!(code, 255, "{out}{err}");
        assert!(err.contains(&format!("the ASSUME {assume} of module {place} is false")), "{err}");
    }
    // It is not known if the ASSUME holds. A violation counts anyway.
    assert_eq!(run("assumes --main=unknown --inv=zero").0, 75);
    assert_eq!(run("assumes --main=unknown --inv=one").0, 12);
    assert_eq!(run("assumes --main=unknown --observation=zero").0, 75);
    // Nothing gives a value to the constant that this one compares with.
    assert_eq!(run("assumes --main=open").0, 75);
}
