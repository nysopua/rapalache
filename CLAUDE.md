# rapalache

An unofficial port of Apalache to Rust. The goal is symbolic checking of Quint specs without Java. README.md has the scope and the layout.

- A wrong `NoError` is the worst mistake. Refuse what is not supported with `Error::Unsupported`. Never guess.
- The original is the referee. Expected results come from Apalache or the explicit search in `tests/fuzz`, never from rapalache.
- Before each commit, use the `verify` skill.
- Constraints for the solver that are not part of a condition go to `Engine::side`, and must have a solution in every case.
- Keep LICENSE and NOTICE. Do not suggest that this is an official project of Apalache.
- Commits use the author `nysopua <nysopua@gmail.com>`.
- Push to `main`, without a pull request, unless asked.
