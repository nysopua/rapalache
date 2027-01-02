---
name: design-principles
description: What rapalache prefers when two good things conflict. Use when a design has more than one reasonable answer, before asking the person.
---

An earlier principle wins over a later one.

1. **Never a wrong `NoError`.** Not for speed, not for a feature, not for the same answer as Apalache.
2. **Refuse instead of guess.** `Error::Unsupported` says what is missing. A refusal is honest, and a default is not.
3. **Fix the root cause, not with a workaround.** Caches, timeouts and limits are not there to hide that something is slow.
4. **Users of Quint do not get stuck.** Cover what Apalache can do. First get the design right, then add what more real specs need. Messages say what to type next.
5. **The same answer as Apalache.** Where they differ on purpose, README.md says so, with the reason.
6. **Speed.** On hot paths, compute the limit of the hardware, and work until near it. Keep only changes with a measured gain.
   Leave fixes on paths that are rarely used simple.

If a principle decides, say which one in the report, and go on. If the principles do not decide, that is a question for the person.
Their answer can become a line here: propose it, because only the person changes this list.
