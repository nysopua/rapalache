---
name: quiver
description: Record where the work stands on the person's dashboard. Use at each step of a large change (start, build, verify, review, show), when work goes back, and when it waits for the person. Needs the tools for artifacts.
---

The work is a path in a quiver: five vertices, and named arrows between them. The dashboard is an artifact of the person with the title
"rapalache のクイバー". Find it with `list_artifacts`. If it or the tools are not there, go on without it, and say so in the report.

| arrow | from → to | when |
|---|---|---|
| `restate` | intent → intent | the intent is said again, or changed before the work |
| `start` | intent → make | the person said yes, or the task is small |
| `try` | make → verify | a check runs |
| `fix` | verify → make | a check failed |
| `harden` | verify → verify | a check was too weak, and got stronger |
| `pass` | verify → review | large change, all checks passed |
| `finding` | review → make | the review showed something by running it |
| `show` | review → ship | large change: the pull request is ready for the person |
| `direct` | verify → ship | small change: pushed to `main` |
| `doubt` | verify → intent | it came back for the same reason a third time |
| `redirect` | make → intent | the person said something that changes the intent during the work |
| `broken` | ship → make | it was wrong after it was shipped, such as a red CI on `main` |
| `rethink` | ship → intent | the person saw the evidence, and the intent changes |

The dashboard shows each work as its own line with the vertex where it is now. A click opens the intent and the log.

Data, with `db_write`:

- `works/<name>`: `{title, state, intent, done, ask?, url?}`. `intent` is what the person wants and why, `done` is what we will see when it is reached.
  `state` is `moving`, `waiting` (then `ask` is the question) or `done`. This document changes: read it first, and pass its version.
- `log/<name>-<nnn>`: `{work, n, a, t, what, ref?, cause?}`, **one document for each arrow, written like a line of a log**:
  - Only add. Never change or delete a line. If one was wrong, the next line says so. A write without a version fails if the line exists, so do not pass one.
  - `n` counts from 1 in each work. Each arrow `a` starts where the last one ended, and the first starts at the intent.
  - `t` is when it happened, in UTC (`2026-12-31T14:00:00Z`), from a clock, a commit or a message. Never a guess.
  - `what` is one line with one fact: what happened, with its numbers. No reasons, no praise, no plans.
  - `ref` is where to look: a commit, a pull request, a command with its seed.
  - `cause` only for an arrow that goes back: a few words, the same words for the same cause. The dashboard counts them, and warns at the third.
- `goals/<id>`: `{points: [{date, commit, value, of, note}]}`, one point for each `scripts/verify.sh --goals` on `main` or on a large change, from its last
  lines of output. A goal that was not measured gets no point.

`title`, `intent`, `done`, `ask`, `what` and `cause` are short, and in the language of the person. Write one line per step, not for each command.
