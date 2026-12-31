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
| `rethink` | ship → intent | the person saw the evidence, and the intent changes |

Data, with `db_write` (read the document first, and pass its version):

- `works/<name>`: `{title, state, path, ask?, url?}`. `state` is `moving`, `waiting` (then `ask` is the question) or `done`.
  `path` is a list of `{a, why, t}`: the arrow, one short reason, and the time in UTC (`2026-12-31T14:00:00Z`).
  Only add to `path`. Each arrow starts where the last one ended, and the first starts at the intent. Use the same `why` for the same reason, since the dashboard counts it.
- `goals/<id>`: `{points: [{date, commit, value, of, note}]}`, one point for each `scripts/verify.sh --goals` on `main` or on a large change, from its last lines of output.

`title`, `why` and `ask` are short, and in the language of the person. Write what happened, never a step that did not run.
Write once per step, not for each command.
