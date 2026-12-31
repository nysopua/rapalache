# rapalache

An **unofficial port of [Apalache](https://github.com/apalache-mc/apalache) to Rust**: symbolic, bounded model checking
of TLA+ with [Z3](https://github.com/Z3Prover/z3), without a JVM.

> [!IMPORTANT]
> rapalache is young and covers only a part of Apalache. It is an independent project, not made or endorsed by the
> authors of Apalache. For serious work, use Apalache.

The goal is symbolic checking for [Quint](https://quint.sh) specs without Java. rapalache is not there yet: it
reads the intermediate representation (IR) that Apalache writes after its type checker, so **Java is still needed to prepare
the input**, but not to check it.

## Use

```
apalache-mc typecheck --output=spec.json Spec.tla
rapalache check --inv=Inv --length=10 spec.json
```

`rapalache --help` lists the options. The exit code is 0 if there is no error up to the length, 12 for a violation or a deadlock,
75 for a feature that is not supported, 124 if Z3 gave no answer, and 255 for a mistake in the input. Only 0 means that a spec
was checked and no error was found.

## Build

```
cargo build --release --features gh-release
```

This downloads a static Z3 from its GitHub releases. `--features bundled` compiles Z3 instead. Without a feature, the build links the
Z3 of your system, or the one in the directory `Z3_LIBRARY_PATH_OVERRIDE`.

## What works

| | |
|---|---|
| Values | Booleans, integers, strings, uninterpreted types, tuples, records, finite sets, nested in any way |
| Sets | all operators of TLA+ on finite sets, `SUBSET`, `UNION`, `Cardinality`, `a..b`; `Int` and `Nat` where a witness or a membership test is enough |
| Logic | quantifiers over sets, `CHOOSE`, `IF`, `CASE`, `LET`, operators with parameters, higher-order operators |
| Actions | `x' = e`, `x' \in S`, `UNCHANGED`, disjunctions, quantifiers, `IF` and `CASE` over actions |
| Checks | state invariants, action invariants, deadlocks, `--cinit`, `ASSUME` |

**Not yet:** functions, sequences, variants, folds, recursive operators, temporal properties, trace invariants, `--view`,
TLC configuration files, simulation, and reading TLA+ or Quint without Apalache. rapalache refuses a spec that needs one of these.

## How it is tested

The original is the referee: expected results come from Apalache, never from rapalache.

- `tests/apalache` has the integration tests of Apalache that need only the features above, with the results that Apalache documents.
- `tests/fuzz/fuzz.py` makes random specs, and compares the result with a simple explicit-state search, which knows nothing about SMT.
  It also replays each counterexample, and checks that it is a shortest one. With `--apalache=path/to/apalache-mc`, it compares with Apalache as well.
- `tests/specs` has specs for mistakes that the random ones did not notice when we put them into the code on purpose.

- `tests/mutants.py` puts mistakes into a copy of the code, and checks that the tests or the random specs notice each of them.

`scripts/verify.sh` runs the tests and 3000 random specs, and with `--mutants` also the mutants.

## Differences from Apalache on purpose

- Conjuncts can come in any order: `x = y' /\ y' = 1` is fine, while Apalache wants the assignment to `y'` first.
- Disjuncts are split in more cases, so that some specs work for which Apalache reports a missing assignment.
- Powersets can be compared, and stored in variables.
- `\div` and `%` are the Euclidean ones of SMT-LIB, **as in Apalache**. For a negative divisor, they differ from those of TLA+.

## How it works

The encoding is the one of Apalache ([Konnov, Kukovec, Tran: TLA+ Model Checking Made Symbolic](https://dl.acm.org/doi/10.1145/3360549)):
a set is a list of cells that can be its elements, each with a condition for being one.

| File | Its job | In Apalache |
|---|---|---|
| `src/ir.rs` | reads the IR | `tlair`, `tla-io` |
| `src/prep.rs` | applies operators, moves primes to variables | `tla-pp` |
| `src/trans.rs` | finds the assignments and splits actions into transitions | `tla-assignments` |
| `src/engine.rs` | translates to SMT | `tla-bmcmt`: `rules`, `CherryPick`, `LazyEquality`, `Arena` |
| `src/checker.rs` | the search | `SeqModelChecker`, `TransitionExecutorImpl` |

One thing differs: Apalache makes an SMT constant for each intermediate result, and constrains it. rapalache builds terms, and
needs new constants only for choices, and once for each step.

## License

[Apache License 2.0](LICENSE), as Apalache. See [NOTICE](NOTICE).
