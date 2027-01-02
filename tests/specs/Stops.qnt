// Some executions end while others go on, and the steps have an `assert`. The results are in expected/Stops.txt.
module Stops {
  var x: int
  var n: int
  action init = { nondet i = Set(0, 5).oneOf() all { x' = i, n' = 0 } }
  action initFive = all { x' = 5, n' = 0 }
  // Ends at once from 0. The assert holds wherever it is evaluated.
  action step = all { x >= 5, assert(x > 4), x' = 6, n' = n + 1 }
  action pick = any {
    all { x >= 5, { nondet k = Int.oneOf() all { assert(n >= 0), x' = 6, n' = n + 1 } } },
    all { x > 9, assert(false), x' = 6, n' = n + 1 }
  }
  // The assert fails at 0.
  action bad = all { assert(x > 4), x' = 6, n' = n + 1 }
  temporal gets6 = eventually(x == 6)
}
