# rapalache

An unofficial port of Apalache to Rust. The goal is symbolic checking of Quint specs without Java. README.md has the scope and the layout.

- A wrong `NoError` is the worst mistake. Refuse what is not supported with `Error::Unsupported`. Never guess.
- The original is the referee. Expected results come from Apalache or the explicit search in `checks`, never from rapalache. So `checks` must not use the code of rapalache.
- Before each commit, use the `verify` skill.
- Constraints for the solver that are not part of a condition go to `Engine::side`, and must have a solution in every case.
- Where TLA+ does not specify a value, use `Engine::anything` or `Engine::arbitrary`, never a fixed default. A default misses violations.
- Keep LICENSE and NOTICE. Do not suggest that this is an official project of Apalache.
- Commits use the author `nysopua <nysopua@gmail.com>`.
- Large changes go through a pull request. Others go to `main`. See "How we work".

## How we work

The person decides two things: whether the intent is right, and what evidence is enough. All between is your work.

A change is **large** if it needs more than one commit, or if it changes what counts as right (expected results, `checks`, or when the answer is `NoError`).

1. **Intent.** Before a large change or a new feature, say in your own words
   which problem the person wants to solve, and then in three lines the goal, what is left out, and how we will see that it is done
   (which number of `project-goals` moves, if one does).
   Then wait for a yes. Do small tasks at once. The person can also ask for the first part alone, with `/in-your-own-words`.
2. **Work.** Tasks are goals, not steps. Decide the details with `design-principles`, and by running something (`empirical-research`). Go on until `verify` passes, and ask only about the scope or about what cannot be undone.
3. **Evidence.** Run `verify` here, push, and wait for the CI on GitHub. It is a second opinion from another machine, so a run here does not replace it.
   - Large: push a branch and open a pull request. In a new session or a subagent that did not write the change, run `/code-review` on it.
     Take only findings shown by running something (a spec, a test, a mutant), and list the others as not shown.
     Merge it without asking if the verdict on the version to merge is 合格 (`project-goals`). But ask the person first if it changes
     what 合格 needs, or if an important miss stays. Where the three checks of the verdict do not apply, the person merges.
   - Other: once `verify` passes, push to `main`.
4. **Report**, in the language of the person: what was asked, what changed, the evidence (with counts, and where the expected results come from),
   and what was not checked. Say the last one even if it is awkward.
   If the change affects when the answer is `NoError`, also show which lines to read (`file:line`, as few as possible), and explain them
   with a comparison to TypeScript. The person knows TypeScript well, and Rust less. For other changes, do not ask the person to read code.

Work goes round: `verify` fails and you fix it, the review shows something and you go back, the person sees the evidence and the intent changes.
If it comes back for the same reason a third time, stop fixing. The intent or an assumption is probably wrong, so ask the person.

Work in parallel as much as the task allows, with threads of a Claude Code Project if there is one. Give each thread its own branch and its own part.
Before a push to `main`, rebase on the latest `main` and run `verify` again, because another thread may have changed it.

A scheduled run without a person (the weekly check) only reports, with a small spec that shows the problem. It does not push.

- A mistake that a check did not notice is worth two changes: the fix, and a spec, a fuzz operator or a mutant that would have noticed it.
- When the same mistake happens a second time, add a check that stops it, not a rule in this file. Write a rule here only if no check can do it.
- Commit only if `scripts/verify.sh` succeeded in the same command (`scripts/verify.sh && git commit ...`). It was once forgotten, and a red commit was pushed.
- When asking a person, say where the work stands, why the decision is needed now, and what depends on it.
