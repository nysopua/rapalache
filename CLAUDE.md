# rapalache

An unofficial port of Apalache to Rust. The goal is symbolic checking of Quint specs without Java. README.md has the scope and the layout.

- A wrong `NoError` is the worst mistake. Refuse what is not supported with `Error::Unsupported`. Never guess.
- The original is the referee. Expected results come from Apalache or the explicit search in `checks`, never from rapalache. So `checks` must not use the code of rapalache.
- Before each commit, use the `verify` skill.
- Constraints for the solver that are not part of a condition go to `Engine::side`, and must have a solution in every case.
- Where TLA+ does not specify a value, use `Engine::anything` or `Engine::arbitrary`, never a fixed default. A default misses violations.
- Keep LICENSE and NOTICE. Do not suggest that this is an official project of Apalache.
- Commits use the author `nysopua <nysopua@gmail.com>`.
- Push to `main`, without a pull request, unless asked.

## How we work

The person decides two things: whether the intent is right, and whether the evidence is enough. All between is your work.

1. **Intent.** Before a big task (a new feature, a change of what counts as right, or more than one commit), say in your own words
   which problem the person wants to solve, and then in three lines the goal, what is left out, and how we will see that it is done.
   Then wait for a yes. Do small tasks at once. The person can also ask for the first part alone, with `/in-your-own-words`.
2. **Work.** Tasks are goals, not steps. Decide the details, go on until `verify` passes, and ask only about the scope or about what cannot be undone.
3. **Evidence.** Run `verify` here, push, and wait for the CI on GitHub. It is a second opinion from another machine, so a run here does not replace it.
4. **Report**, in the language of the person: what was asked, what changed, the evidence (with counts, and where the expected results come from),
   and what was not checked. Say the last one even if it is awkward.

A scheduled run without a person (the weekly check) only reports, with a small spec that shows the problem. It does not push.

- A mistake that a check did not notice is worth two changes: the fix, and a spec, a fuzz operator or a mutant that would have noticed it.
  If a rule would have prevented it, add it to this file.
- Commit only if `scripts/verify.sh` succeeded in the same command (`scripts/verify.sh && git commit ...`). It was once forgotten, and a red commit was pushed.
- When asking a person, say where the work stands, why the decision is needed now, and what depends on it.
