// An assert whose result depends on how a checker computes -9 / 2, next to a part that decides the result without it
module MayFail {
  var x: int
  action init = x' = 1
  // For x = 1, this compares -9 / 2 with -9 / 2. Apalache computes one of them before its search, where it is -4, and the other one not.
  val early = (((x + 5) / (x + 5)) - 1 + (-9)) / 2 == (x - 10) / 2
  action two = any { x' = 1, x' = 2 }
  action step = x' = x

  action first = all { or { not(assert(early)), x > 0 }, x' = x }
  action each = all { Set(1, 2).exists(i => i == x + 1 or not(assert(early)) or i > 0), x' = x }
  action either = any { all { not(assert(early)), x' = x }, x' = x }
  action up = all { or { not(assert(early)), x > 0 }, x' = x + 1 }
  action not1 = any { x' = x + 1, all { assert(x != 1), x' = x } }
  // Here, the assert is not evaluated.
  action last = all { or { x > 0, not(assert(early)) }, x' = x }

  val positive = x > 0
  // early does not matter for the result, and there is no assert.
  val anyway = early or x > 0
  val is2 = x == 2
  val not2 = x != 2
  val view = x
  val firstInv = not(assert(early)) or x > 0
  val lastInv = x > 0 or not(assert(early))
  // No element of this set is there in the translation, and one that is missing would make the assert fail.
  val gone = 0.to(Map(1 -> 1).get(x + 1)).exists(i => assert(i > 99)) or x > 0
  temporal steps = always(either.orKeep(x))
  // An assert counts even if another part decides the result, unless that one comes first and is about the same state.
  temporal other = always(assert(x == 5)) or always(x > 0)
  temporal decided = always(x > 0 or eventually(assert(x == 5)))
  temporal choice = always(if (x == 1) eventually(x == 1) else eventually(assert(x == 5)))
  temporal every = always((Set(1, 2).forall(i => i == x) and eventually(assert(x == 5))) or x > 0)
  temporal lastProperty = always(x > 0 or assert(early))
}
