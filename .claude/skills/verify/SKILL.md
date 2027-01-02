---
name: verify
description: Check that rapalache still gives right answers. Use after every change in src/ or tests/, and before each commit.
---

Run `scripts/verify.sh`. It builds, runs the tests, and compares random specs with an explicit-state search. It picks a new seed each time and prints it.

- For a new rule of the encoding, or a change in `src/engine`: first teach the random specs the new operators (both in
  `checks/src/bin/fuzz/gen.rs` and in `search.rs`, or in `quint.rs` for what only Quint has), and add a mutant to the file in `checks/src/bin/mutants/mistakes` with the name of the one in `src`. Then run `scripts/verify.sh --mutants`, which takes some minutes.
- Before a large change is shown to the person or merged, run `scripts/verify.sh --goals`. It measures `goals.json`, the mutants among them. GitHub tries the mutants for each pull request, in less time (`.github/workflows/mutants.yaml`). Then `scripts/verify.sh --goals --no-mutants` measures the rest here, in about 5 minutes, and the pull request needs both.
- If the original Apalache is at hand, add `--apalache=path/to/apalache-mc`. It needs Java.
- If stlaplus is at hand, the port of Apalache without Java, add `--stlaplus=path/to/apalache-mc`. It is a fast first look, and does not replace the original:
  with both options, a difference is tried again with the original. Do not take an expected result from stlaplus.

  Differences where the explicit search agrees with rapalache can be mistakes of Apalache. README.md lists the known ones
  (such as `VariantFilter`, `SUBSET S` in an `IF`, division of negative constants), and the random specs for Apalache leave them out. Make a small TLA+ spec before you say so.

If there is a difference, the spec is in `target/fuzz/<seed>.json`. Find the cause, and never change an expected result to make a check pass:
expected results come from Apalache or the explicit search. Turn the case into a small spec in `tests/specs`.

Report what ran, with the counts, and what did not run.
