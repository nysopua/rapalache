// What Quint calls a mistake: a place that is not there, and an `assert` that fails.
module Places {
  var x: int
  var m: int -> int
  var l: List[int]

  action init = all { x' = 0, m' = Map(1 -> 5), l' = [1, 2, 3] }
  action same = all { x' = x, m' = m, l' = l }

  action setThere = all { x' = x, m' = m.set(1, 7), l' = l }
  action setMissing = all { x' = x, m' = m.set(2, 7), l' = l }
  action setByMissing = all { x' = x, m' = m.setBy(2, old => old + 1), l' = l }
  action putMissing = all { x' = x, m' = m.put(2, 7), l' = l }
  // Nothing depends on the map that has a mistake in it.
  action setUnused = all { x' = x, m' = if (x == 0) m else m.set(2, 7), l' = l }

  action replaceThere = all { x' = x, m' = m, l' = l.replaceAt(2, 9) }
  action replaceOutside = all { x' = x, m' = m, l' = l.replaceAt(3, 9) }
  action sliceAll = all { x' = x, m' = m, l' = l.slice(0, 3) }
  action sliceNone = all { x' = x, m' = m, l' = l.slice(3, 3) }
  action sliceOutside = all { x' = x, m' = m, l' = l.slice(0, 4) }
  action sliceReversed = all { x' = x, m' = m, l' = l.slice(2, 1) }
  action tailThere = all { l.length() > 0, x' = x, m' = m, l' = l.tail() }
  action tailEmpty = all { x' = x, m' = m, l' = l.tail() }
  action rangeThere = all { x' = x, m' = m, l' = range(2, 2) }
  action rangeReversed = all { x' = x, m' = m, l' = range(5, 2) }

  // After two steps, x < 2 is false.
  action grow = all { x' = x + 1, m' = m, l' = l }
  action assertAfter = all { grow, assert(x < 2) }
  action assertGuarded = all { x < 2, assert(x < 2), grow }
  action assertOr = all { x >= 2 or assert(x < 2), grow }
  action assertBefore = all { assert(x < 2) or x >= 2, grow }
  action assertOne = any { all { assert(x < 2), grow }, same }
  action assertEach = { nondet i = 1.to(3).oneOf() all { x < 2, assert(i != 3), grow } }
  action assertMembers = all { 1.to(3).filter(i => i <= x).forall(i => assert(i < 2)), grow }
  action assertSome = { nondet k = 1.to(2).oneOf() all { 1.to(3).filter(i => i <= k).forall(i => assert(i < 3)), same } }
  action assertNever = { nondet i = 1.to(3).oneOf() all { x < 2, i > 3, assert(i == 3), grow } }
  action assertStart = all { assert(1 > 2), init }

  // `quint compile` leaves out what nothing uses.
  action each = any { same, setThere, setMissing, setByMissing, putMissing, setUnused, replaceThere, replaceOutside, sliceAll, sliceNone, sliceOutside, sliceReversed, tailThere, tailEmpty, rangeThere, rangeReversed, grow, assertAfter, assertGuarded, assertOr, assertBefore, assertOne, assertEach, assertMembers, assertSome, assertNever, assertStart, all { sure, small, assertInside, assertNot, reached, typed, same } }

  val sure = true
  val small = x < 3
  // The result depends on an `assert` that fails.
  val assertInside = x == 0 or assert(x == 9)
  val assertNot = not(assert(x == 0)) or x == 0
  val reached = x == 9
  val typed = x.in(0.to(2)) and m.in(Set(Map(1 -> 5))) and l.in(Set([1, 2, 3]))
}
