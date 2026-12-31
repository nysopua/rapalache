---
name: design-principles
description: What rapalache prefers when two good things conflict. Use when a design has more than one reasonable answer, before asking the person.
---

An earlier principle wins over a later one.

1. **Never a wrong `NoError`.** Not for speed, not for a feature, not for the same answer as Apalache.
2. **Refuse instead of guess.** `Error::Unsupported` says what is missing. A refusal is honest, and a default is not.
3. **Users of Quint do not get stuck.** Prefer what more real specs need, and messages that say what to type next. Do not port a feature only because Apalache has it.
4. **The same answer as Apalache.** Where they differ on purpose, README.md says so, with the reason.
5. **Speed**, only where it was measured to matter.

If a principle decides, say which one in the report, and go on. If the principles do not decide, that is a question for the person.
Their answer can become a line here: propose it, because only the person changes this list.
