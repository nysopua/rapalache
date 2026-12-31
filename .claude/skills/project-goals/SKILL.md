---
name: project-goals
description: How we see that rapalache succeeds, in numbers. Use when choosing what to do next, when stating how a large change will be judged, and before saying that something got better.
---

`goals.json` has the goals, and `scripts/verify.sh --goals` measures them (some minutes). Do not copy the numbers to other files.

- Say before the work which number should move, and to what. Afterwards show the number before and after, from the same command.
- `max` and `min` never get looser to make a check pass. Only the person changes them and `target`.
- "Gives an answer" does not say that the answer is right. A spec that starts to work needs a second source for its answer,
  such as Apalache, `quint run`, or the explicit search in `checks`.
- When a number rose for good, propose to raise `min` to it.
