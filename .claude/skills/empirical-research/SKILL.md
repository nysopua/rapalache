---
name: empirical-research
description: Test an idea or a claim by running something before building on it. Use for a new requirement, a choice between designs, a guess about a cause, or a claim about speed.
---

1. Write the claim so that it can turn out false, and the result that would show it. Do this before the run, and do not move the line afterwards.
2. Find the cheapest run that tells: a small spec, a count over the examples of Quint, a mutant, a timing. Throw-away code is fine.
3. Run it on the version before and after. For a time, repeat it, and give the spread.
4. Look for the opposite: which input would break the claim? Try that one too.
5. Report the command, the numbers, and what the run cannot say. "It did not work" is a result. So is "no difference".

Compare the claim with `design-principles` and `project-goals`. If the run changes what the goal should be, propose that to the person.
