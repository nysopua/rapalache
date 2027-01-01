---
name: project-goals
description: How we see that rapalache succeeds, in numbers, and the words for the result of a check. Use when choosing what to do next, when stating how a large change will be judged, before saying that something got better, and before reporting a result or merging a pull request.
---

`goals.json` has the goals, and `scripts/verify.sh --goals` measures them (some minutes). Do not copy the numbers to other files.

- Say before the work which number should move, and to what. Afterwards show the number before and after, from the same command.
- `max` and `min` never get looser to make a check pass. Only the person changes them and `target`.
- "Gives an answer" does not say that the answer is right. A spec that starts to work needs a second source for its answer,
  such as Apalache, `quint run`, or the explicit search in `checks`.
- When a number rose for good, propose to raise `min` to it.
- `apalache` compares only exit codes. Where they differ, rapalache can still be right, so look at each of them before you call it a mistake.

## The words for a result

Use these words as they are, in Japanese. Do not write 「問題なし」, because it can mean too many things.

What rapalache says about one spec is exactly one of these:

- **違反検出**: it found a violation.
- **違反未検出**: it found no violation within the number of steps that it searched.
- **判定なし**: everything else, such as not supported, out of time, or a crash.

Three checks judge a pull request that changes rapalache. They differ in who picks what is tried. Each is 通過, 不通過 or 未了 (not finished).

- **既知検査** (the author picks): passes if the tests and the official examples all give the expected answers.
- **乱数検査** (the machine picks): passes if random specs show 0 differences from what they are compared with.
- **第三者検査** (someone else picks): another Claude, which did not write the change, reviews it up to the last fix.
  Passes if no known miss is left, and no other mistake that should be fixed.

A **known miss** (知っている見逃し) is a way to write a spec for which we know that the answer is 違反未検出 although there is a violation or a mistake.
Count those in what the pull request is about, and those that it adds. To remove one, fix it, or refuse the spec so that the answer is 判定なし.
Do not count older ones in `main` that the pull request is not about, but list them in the report.

The verdict (総合判定) on all three is exactly one of these:

- **合格**: all three pass, with 0 known misses.
- **例外つき合格**: only known misses are left, they are hard to fix and hard to refuse, and the person accepted them. Always say what they are.
- **不合格**: at least one does not pass, and it is not 例外つき合格.
- **確認中**: none failed, and at least one is 未了.

After a fix, each check is 未了 again until it ran on the new version.
合格 does not prove that there is no mistake, so always add what was not tried:
「総合判定: 確認中(既知検査: 通過、乱数検査: 通過、第三者検査: 未了)。試していない書き方: 〇〇」
