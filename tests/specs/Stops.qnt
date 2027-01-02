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
  // An assert after a condition about any value. Some k is 1, so none of the two asserts of false is evaluated.
  action afterOr = all { or { { nondet k: int = apalache::generate(1) k == 1 }, assert(false) }, x' = x, n' = n }
  action afterIf = all { if ({ nondet k: int = apalache::generate(1) k == 1 }) true else assert(false), x' = x, n' = n }
  action inside = { nondet k: int = apalache::generate(1) all { k > 0, assert(k > 0), x' = k, n' = n } }
  action insideBad = { nondet k: int = apalache::generate(1) all { k > 0, assert(k > 1), x' = k, n' = n } }
  temporal gets6 = eventually(x == 6)
}
