# rapalache

An **unofficial port of [Apalache](https://github.com/apalache-mc/apalache) to Rust**: symbolic, bounded model checking
of [Quint](https://quint.sh) and TLA+ specs with [Z3](https://github.com/Z3Prover/z3), without a JVM.

> [!IMPORTANT]
> rapalache is young and covers only a part of Apalache. It is an independent project, not made or endorsed by the
> authors of Apalache or Quint. For serious work, use Apalache.

## Use

With [Quint](https://quint.sh) installed (`npm i -g @informalsystems/quint`), no Java is needed:

```
rapalache check --invariant=safety --max-steps=10 spec.qnt
```

Without `--main`, this checks the only module of the file, or the one with the name of the file. If that one has no `init` and `step` (nor `Init` and `Next`), or needs
values for constants, all other modules of the file that have them are checked, and there is only no error if none of them has one.
The output says which modules were checked, and which not. With `--inv`, each of them needs this invariant. Otherwise use `--main`.

To ask whether a state can be reached at all, search for an observation. It can be a definition or, for a `.qnt` file, any expression:

```
rapalache check --observation=solved --max-steps=20 river.qnt
```

It prints an execution to such a state. As for `quint verify`, the exit code is 0 if it is reached, and 1 if no execution up to the length reaches it.
With several `--observation`, the search ends at the first one that is reached. A state only counts if it is reached whatever the values are
that TLA+ does not specify, such as `f[x]` outside of the domain, or which of several elements a `CHOOSE` takes (`chooseSome` in Quint).
If it is reached for some of these values only, rapalache refuses the spec, while Apalache reports a violation of the negation. Invariants and deadlocks are not checked in this search, also not
those that the module declares with `invariant`. If several modules are checked, it is enough that one of them reaches it.

This finds no error that needs more than `--max-steps` steps. An inductive invariant shows that there is none in any number of steps:

```
rapalache check --inductive-invariant=ind --invariant=safety spec.qnt
```

It asks the three questions of `quint verify`: does `ind` hold at the start, does each step from a state with `ind` keep it, and does `ind` imply
`safety`? `ind` has to say first which values each variable can have, such as `x.in(Int)`. A violation can start in a state that no execution
reaches. Then `ind` has to say more. Deadlocks are only reported if no state with `ind` has a next one.

For TLA+, rapalache reads the intermediate representation (IR) that Apalache writes after its type checker, so Java is still
needed to prepare the input, but not to check it:

```
apalache-mc typecheck --output=spec.json Spec.tla
rapalache check --inv=Inv --length=10 spec.json
```

`rapalache --help` lists the options. The exit code is 0 if there is no error up to the length, 12 for a violation or a deadlock,
75 for a feature that is not supported, 124 if Z3 gave no answer, and 255 for a mistake in the input. Without `--observation`,
only 0 means that a spec was checked and no error was found.

As in Apalache, a deadlock means that no execution can go on after some number of steps. A state without a next one is not reported
if another execution of the same length goes on. It is not reported either if it depends on a value that TLA+ does not specify, such as `m.get(2)` without a key 2.

## Build

```
cargo build --release --features gh-release
```

This downloads a static Z3 from its GitHub releases. `--features bundled` compiles Z3 instead. Without a feature, the build links the
Z3 of your system, or the one in the directory `Z3_LIBRARY_PATH_OVERRIDE`.

## What works

| | |
|---|---|
| Values | Booleans, integers, strings, uninterpreted types, tuples, records, finite sets, functions (maps), sequences (lists), variants (sum types), nested in any way |
| Sets | all operators of TLA+ on finite sets, `SUBSET`, `UNION`, `Cardinality`, `a..b`; infinite sets and large ones, such as `Nat \ {0}`, `Seq(Int)`, `{i \in Int: i > x}`, `[a: Nat, b: Int]` and `(0..9000) \X (0..9000)`, where a witness or a membership test is enough |
| Functions, sequences | `[x \in S \|-> e]`, `[S -> T]`, `EXCEPT`, `DOMAIN`, `SetAsFun`, the operators of `Sequences`, folds, `MkSeq`, `Repeat` |
| Logic | quantifiers over sets, `CHOOSE`, `IF`, `CASE`, `LET`, operators with parameters, also with type variables, higher-order operators |
| Actions | `x' = e`, `x' \in S`, `UNCHANGED`, disjunctions, quantifiers, `IF` and `CASE` over actions |
| Any value | `Gen(n)` (`apalache::generate(n)`) with a name: `\E x \in {Gen(n)}: ...`, `x' = Gen(n)`, or a whole `LET` definition that is not Boolean |
| Checks | state invariants, action invariants, trace invariants (`Inv(hist)`, about all states so far), inductive invariants, temporal properties, deadlocks, observations, `--cinit`, `ASSUME`, `OVERRIDE_N == ...` for a constant or a definition `N`, configuration files of TLC (`--config=FILE`) and of Apalache (`--config-file=FILE`, `.apalache.json`), several violations (`--max-error=N --view=V`), random sequences of transitions (`rapalache simulate`) |

**Not yet:** the elements of `a..b` if nothing limits a or b (as for `n \in Int`), recursive operators, fairness (`weakFair`, `WF_x`)
and `ENABLED`, reading TLA+ without Apalache.
rapalache refuses a spec that needs one of these. It also refuses what Apalache ignores in a configuration file although it matters:
`CONSTRAINT`, `ACTION_CONSTRAINT`, `POSTCONDITION`, fairness with a temporal property, and `[][Next]_v` if `v` does not have all variables.
It refuses the tuning options `search.transitionFilter` and `search.invariantFilter`, and `Gen` inside of another expression, such as `Gen(1) + 1`: Apalache copies some
expressions, so that one `Gen` can have several values there. Write `\A x \in {Gen(1)}: ... x + 1 ...`, or the same with `\E`.

`f[x]` for an x outside of the domain can be any value, and so can `Head(<<>>)`, a `CHOOSE` without a witness, and
`VariantGetUnsafe` for another tag. It is not reported as an error by itself, while `quint run` stops there.
If such a value is a set, a function or a sequence, rapalache tries only a few elements in it. If it finds no violation that way,
and the result can depend on the other elements, it refuses the spec instead of saying that there is no error. The same holds for `a..b` if a or b is
such a value. A condition such as `x \in DOMAIN f` before `f[x]` avoids this.
With `--max-error`, a state with such a value counts once for each value that it can have, and a view with one is refused.
An execution with the same view as a known violation is not looked at again, also not for an `assert` that fails in it.

### Mistakes that Quint sees when it runs a spec

- An `assert` that is false in a step is a violation. The trace ends with the state before this step. The parts of an action count in their order,
  as in `quint run`: in `all { x > 0, assert(x < 9) }`, the `assert` only matters for x > 0.
  In `any`, each part can be the first one. All parts of a value count, as in `(assert(x < 9) == true) or x < 100`.
  An `assert` inside of a fold, of `select`, or of an action that is an argument is refused.
  In an invariant, a temporal property or an `assume`, the spec is refused if such an `assert` fails, also where the result does not depend on it.
  In an inductive invariant, it is a condition like any other.
- `set` and `setBy` for a key that the map does not have, `replaceAt` and `slice` for a place that the list does not have, `tail` of an empty list, and
  `range(5, 2)`: if the result can depend on one of them, rapalache refuses the spec. To add a key to a map, use `put`.

### What the checkers for Quint do not agree on

- **`/` and `%` with a negative number.** `-7 / 2` is -3 in `quint run` and -4 in TLC. `7 / -2` is -4 in TLC and -3 in the others. Apalache says -4 for
  `x / 2` with x = -7. If a spec can have such a division, rapalache checks it once for each way to round. So "no error" holds for all of them. If only one
  way gives a violation, the result says which one. An observation has to be reached for each of them.
  `7 % -2`, where TLC stops, is refused if the result depends on it. What Apalache can turn into a number
  before its search, such as `-7 / 2` or `(x * 0 - 7) / 2`, it rounds to 0 (-3) instead. rapalache does not guess which divisions these are. It knows
  some that always keep a variable, such as `(x - 1) / 2` and `(m.get("a") - m.get("b")) / 2`. If the result can depend on another one with a negative
  number, it refuses the spec. Then it helps to write the result as a number, or to rule out negative numbers.
  In TLA+, `\div` and `%` are only as in Apalache, see below.
- **`nondet` in a value**, such as an invariant or the condition of an `if`. `quint run` picks one element, and Apalache and TLC ask if there is one
  that makes the value true. So "no error" could hide that the other elements break it. This is refused. Use `nondet` in an action, where each element
  is a step of its own, or write `S.exists(x => ...)`.
- **`orKeep` and `mustChange` with other values than variables.** `Set(x, y)` and `x + y` stay the same if x and y swap their values, and then
  `always(A.orKeep(Set(x, y)))` allows a step that `A` does not. This is refused. Write a tuple, as in `orKeep((x, y))`.

### Quint modules

`quint compile` 0.35.1 loses two things when one module uses another one. rapalache asks `quint typecheck` for them:

- It mixes up two variables if a module imports `Counter.*` and also `Proto(N = 5).*`, where `Proto` uses `Counter` itself, also through other modules. Then each of the two has its own x.
  rapalache refuses this. With a name for the instance, as in `import Proto(N = 5) as p`, all is fine.
- It leaves out each `assume` that is not in the main module. rapalache checks them for the constants of each instance, and a false one is a
  mistake in the spec. One in a module that is not an instance is skipped if it needs a constant of this module, which has no value then.

This works only for a `.qnt` file. The output of `quint compile` does not show that something is missing, so for a `.json` file, rapalache cannot see it.

### Temporal properties

`--temporal=NAME` checks a property with `always`, `eventually` and `leadsTo` (`[]`, `<>` and `~>`), also with actions and quantifiers inside:

```
rapalache check --temporal=liveness --max-steps=10 spec.qnt
```

A violation is an execution of up to so many steps that either breaks the property whatever comes after it, or comes back to an
earlier state, so that the steps between them can repeat forever. Six things to know:

- Each step is one of `step` (or `Next`), as in Apalache. TLA+ and TLC also allow that nothing happens any more, and then
  hardly any `eventually` holds without fairness. An execution that cannot go on does not violate an `eventually` here either.
- Fairness is not supported, neither here nor in Apalache. For Quint, `quint verify --backend tlc` supports it.
- An `eventually` needs such a way back to be violated: without one, it could still happen later. If no execution of up to `--length` steps
  comes back to an earlier state, and something still has to happen in one of them, the result is "unsupported". Apalache says "no error" there.
  The same holds if an execution only comes back with a value that TLA+ does not specify, such as `f[x]` for an x outside of the domain.
  A larger `--length` can help. A counter that only grows is a common reason, and then there is no way back at all.
  This also counts executions that end before the others do. To find them, rapalache goes through all choices of a step. If there are more than
  50000, fewer if each of them needs much work, or if they come from an infinite set and a condition reads them, the result is "unsupported", too.
  If at least one execution comes back, "no error" only says that none of those violates the property. That the others are still open is
  part of any search up to some number of steps.
- A condition about a step, such as `next(x) > x`, can only be in `always(A.orKeep(e))` or `eventually(A.mustChange(e))`, which are `[][A]_e` and
  `<><<A>>_e` in TLA+. Everywhere else, the result is "unsupported", with a hint how to write it. Otherwise, the result could depend on
  steps that change nothing, which checkers treat in different ways: TLA+ and TLC refuse it, and Apalache 0.62.3 can read it wrongly.
  Examples are in `tests/specs/Forms.qnt`. An invariant with `next(x)` is something else, and is still allowed: it is about each step of the spec.
- A violation by the last state alone needs a condition that this state breaks. `always(x < 3 or eventually(1 > 2))` is violated after x = 3,
  since `1 > 2` is the same in all states. But if the condition reads a variable and contradicts itself, as `x > 2 and x < 1` does,
  rapalache does not see that it can never hold.
- Apalache 0.62.3 takes conditions that are joined to a temporal operator one step too late, as in `always((p and eventually(q)) implies p)`. So the
  results can differ there.

A quantifier with a temporal operator inside needs a set that is the same in all states.

### Limits

Three limits, all as in Apalache:

- A fold over a set takes the elements in one order only. So if the result depends on the order, a violation can be missed,
  and an observation is reached only for this order.
- A `CASE` for which several conditions hold has the value of the first of these arms, or holds if any of them does. One for which no condition holds has the value of its last arm, `Tail(<<>>)` is `<<>>`, and `SubSeq` takes only the places that the sequence has.
  TLA+ allows other values, so a violation that needs them is missed.
- `f[x]` and `f[y]` can differ if x and y are equal and outside of the domain. So a violation can be reported that is none.
  This is more likely for an inductive invariant with such a value: a step can seem to break it that changes nothing. A condition before `f[x]` avoids this.
  The same holds for a `CHOOSE` with several witnesses, such as `<>(x = CHOOSE y \in {1, 2}: TRUE)`: it can take another one in each state,
  and in each place where the property is translated more than once.

## How it is tested

The original is the referee: expected results come from Apalache, never from rapalache.

- `tests/apalache` has the integration tests of Apalache that need only the features above, with the results that Apalache documents.
- `tests/quint` has examples of Quint. Each Boolean value that they define is checked as an invariant, with the results of Apalache 0.62.3.
- `tests/modules` has files with several modules, and what `quint` says about them. The results for each module come from Apalache 0.62.3,
  and where `quint compile` gives it a wrong spec, from `quint run` and [goint](https://github.com/ymmt2005/goint).
- `checks/src/bin/fuzz` makes random specs, and compares the result with a simple explicit-state search, which knows nothing about SMT.
  Some are in Quint (`quint.rs`), and some put Quint modules together in different ways (`modules.rs`).
  It also replays each counterexample, and checks that it is a shortest one. Some specs look for an observation. Some use values that TLA+ does not specify.
  There, the search takes one of the meanings that TLA+ allows, and rapalache must not miss an error in it. A third of the specs have a temporal property.
  One in five has an inductive invariant instead, for which the search tries every state that satisfies it. With `--apalache=path/to/apalache-mc`, it compares with Apalache as well.
  `scripts/verify.sh --stlaplus=path/to/apalache-mc` does this with [stlaplus](https://github.com/vjeux/stlaplus), a port of Apalache that needs no Java. Only the original decides if they differ.
  Both comparisons leave out what Apalache is known to do wrong (see below). To be simple, this is more than the mistakes: `VariantFilter`, negative numbers
  in `\div` and `%`, and `SUBSET S` and `[S -> T]` other than directly after `\in`. The explicit search covers these.
- `tests/specs` has specs for mistakes that the random ones did not notice when we put them into the code on purpose.
- `checks/src/bin/mutants` puts mistakes into a copy of the code, and checks that the tests or the random specs notice each of them.

`scripts/verify.sh` runs the tests, 3000 random specs, and 240 in Quint, and with `--mutants` also the mutants. A pull request also runs the mutants on GitHub, in 16 parts.

`goals.json` says how we see that rapalache succeeds, such as how many official examples of Quint give an answer. `scripts/verify.sh --goals` measures it.

## Differences from Apalache on purpose

- Conjuncts can come in any order: `x = y' /\ y' = 1` is fine, while Apalache wants the assignment to `y'` first.
- Disjuncts are split in more cases, so that some specs work for which Apalache reports a missing assignment.
- The ends of `a..b`, and the lengths for `MkSeq` and `Repeat`, can depend on the state. rapalache works out limits for them from the values
  that the variables can have, and refuses the spec if there are none, or if there are too many numbers between them.
- The exponent of a power can depend on the state, as in `2^h`, if rapalache knows limits for it, with at most 300 possible values.
- `0 ^ 0` and a power with a negative exponent can be any number, since TLA+ does not specify them, but the same one each time. Apalache sometimes
  takes 1 for `0 ^ 0`, and sometimes stops.
- Sets of functions can be expanded, up to 5000 functions.
- Powersets can be compared, and stored in variables.
- It does not matter for the answer whether a set is written where it is used, has a name, or is an argument or the value of a variable. So
  `LET S == {i \in Int: i > x} IN 1 \in S` works, where Apalache only takes an infinite set in a few places. What needs each element, such as
  `\E i \in Nat: P` in an invariant, is refused. So is such a set if it has a name and `CHOOSE` in its condition, since each use could take another value.
- `IsFiniteSet(Nat)` is false. Apalache says that each set is finite.
- For Quint, a false `assert` in a step is a violation, a false `assume` of another module is a mistake, and a place that is not there is refused.
  Apalache takes an `assert` for a condition of the step, never sees the `assume`, and lets `set` change nothing. See above.
- A temporal property is also violated if the first steps break it whatever comes after them. Apalache needs a loop, so it
  misses that `[](x < 3)` is wrong for a counter that only grows. It can also need more steps to see that something comes again in a loop.
- Quantifiers can have temporal operators inside.
- `\div` and `%` are the Euclidean ones of SMT-LIB, **as in Apalache**. For a negative divisor, they differ from those of TLA+. But if Apalache computes a number before its search,
  it says that `-7 \div 2` is -3. This is not what TLA+ says, and rapalache says -4.

`quint verify --observation` also checks the invariants, and stops at a violation. rapalache answers one question at a time, so it refuses `--observation` with `--inv` or `--temporal`.

Some results differ from **Apalache 0.62.3**, which is wrong there. The random specs found the first and the last two, and the explicit search
agrees with rapalache there. The one about `f[x]` follows from the meaning of TLA+. The others are findings of the authors of Apalache and its users,
and `tests/specs/Unspecified.tla` checks them:

- `VariantFilter` can make the constraints contradictory, so that violations are missed. It happens if the value of a variant is the constant
  `FALSE`, `0` or `"None"`, and the set also has a variant with another tag. Quint does not use this operator.
- If `a..b` is empty in some state, `\E x \in a..b: P` and `x' \in a..b` remove this state from the search, so that violations are missed
  ([apalache#3503](https://github.com/apalache-mc/apalache/issues/3503), also in 0.63.0).
- `s[i]` outside of the sequence, and a `CHOOSE` without a witness, can be any value or only a default one, depending on how the spec is
  written (`apalache-bmc-024` and `025` in [fuzztla](https://github.com/tlaplus/fuzztla), also in 0.63.0). Here, it is always any value.
- If `f[x]` outside of the domain is a set or a function, it has only about as many elements as the values of `f`, so that violations are missed,
  and a deadlock can be reported where a step is possible. rapalache finds or refuses these (`tests/specs/Outside.tla`).
  On the other hand, Apalache finds violations that need a longer sequence or a longer `1..f[x]` there, where rapalache only refuses.
- It computes `(-2) % (-3)` as -2, but `x % (-3)` for x = -2 as 1. The source of its development version gives 1 for both, as rapalache does.
- These can count as empty, so that a deadlock is reported where a step is possible, and violations are missed (`tests/specs/NotEmpty.tla`, also in 0.63.0):
  `SUBSET S` and `[S -> T]` as one of the cases of an `IF` or a `CASE`, or as the result of a fold, and `[S -> T]` if both S and T are empty in some states.
  The same happens if a map gives the same pair twice to `SetAsFun`, as in `SetAsFun({<<"u", 5>> : z \in {1, 2}})`.

## How it works

The encoding is the one of Apalache ([Konnov, Kukovec, Tran: TLA+ Model Checking Made Symbolic](https://dl.acm.org/doi/10.1145/3360549)):
a set is a list of cells that can be its elements, each with a condition for being one.

| File | Its job | In Apalache |
|---|---|---|
| `src/ir.rs` | reads the IR | `tlair`, `tla-io` |
| `src/operator.rs` | all operators of an expression, and their names in the IR | `TlaOper` in `tlair` |
| `src/modules.rs` | calls `quint`, and finds the modules to check in a `.qnt` file | |
| `src/quint.rs` | reads the output of `quint compile` | `Quint.scala` in `tla-io` |
| `src/prep.rs` | applies operators, moves primes to variables | `tla-pp` |
| `src/prepared.rs` | an expression after `src/prep.rs`, as the files below use it | |
| `src/trans.rs` | finds the assignments and splits actions into transitions | `tla-assignments` |
| `src/engine/` | translates to SMT, with one file for each concern: `sets`, `functions`, `numbers`, `choices`, ... | `tla-bmcmt`: `rules`, `CherryPick`, `LazyEquality`, `Arena` |
| `src/temporal.rs` | when an execution violates a temporal property | `LoopEncoder`, `TableauEncoder` in `tla-pp` |
| `src/checker.rs` | the search | `SeqModelChecker`, `TransitionExecutorImpl` |

One thing differs: Apalache makes an SMT constant for each intermediate result, and constrains it. rapalache builds terms, and
needs new constants only for choices, and once for each step.

## License

[Apache License 2.0](LICENSE), as Apalache. See [NOTICE](NOTICE).
