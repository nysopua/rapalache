// A step that is never possible, and that gives s a value which is not specified. It changes nothing.
// Impossible.json is `quint compile --target=json Impossible.qnt`, with all fields left out that rapalache does not read.
module Impossible {
  var x: int
  var s: Set[int]
  action init = all { x' = 0, s' = Set() }
  action up = all { x < 3, x' = x + 1, s' = s }
  action impossible = all { s' = Map(1 -> Set(1)).get(9), x' = x, false }
  action step = any { up, impossible }
  temporal same = always((next(s) == s).orKeep(x))
  temporal differs = always((next(s) != s).orKeep(x))
}
