// What Quint calls a mistake: a place that is not there, and an `assert` that fails.
module Places {
  var x: int
  var m: int -> int
  var l: List[int]
  type Maybe = Some(int) | None
  val o = if (x == 0) Some(1) else None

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
  // Each part of `any` can be the first one. With `or`, x >= 2 is enough.
  action assertAny = all { any { x >= 2, assert(x < 2) }, grow }
  // `quint run` stops before it sees that the action is not possible.
  action assertDeep = any { same, all { assert(x > 5) == true, x < 0, same } }
  action assertMatch = any { same, all { match o { | Some(v) => assert(v > 2) | None => true }, x < 0, same } }
  action assertTail = any { same, all { assert([x].tail().tail().length() >= 0), x < 0, same } }
  action assertNamed = { val fine = assert(x < 2) any { same, all { fine, grow } } }
  // m.get(2) can be any number. So nothing is known about r, also where it is used a second time.
  action assertCut = { val k = m.get(2) val r = 1.to(k) all { assert(r.size() >= 0), x' = r.size() - k, m' = m, l' = l } }
  action assertSize = { val k = m.get(2) val r = 1.to(k) all { assert(k < 1 or r.size() == k), same } }
  action assertTwice = { val fine = assert(x < 2) any { all { fine, grow }, all { fine, x > 5, same } } }
  action count = all { x' = if (x < 1) x + 1 else 0, m' = m, l' = l }
  action stepBad = all { bad.size() == 1, count }
  action assertNever = { nondet i = 1.to(3).oneOf() all { x < 2, i > 3, assert(i == 3), grow } }
  action assertStart = all { assert(1 > 2), init }

  // `quint compile` leaves out what nothing uses.
  action each = any { same, setThere, setMissing, setByMissing, putMissing, setUnused, replaceThere, replaceOutside, sliceAll, sliceNone, sliceOutside, sliceReversed, tailThere, tailEmpty, rangeThere, rangeReversed, grow, assertAfter, assertGuarded, assertOr, assertBefore, assertOne, assertEach, assertMembers, assertSome, assertAny, assertDeep, assertMatch, assertTail, assertNamed, assertCut, assertSize, assertTwice, count, stepBad, assertNever, assertStart, all { sure, small, assertInside, assertNot, reached, positive, usesBad, typed, asserted, same } }

  val sure = true
  val small = x < 3
  // The result depends on an `assert` that fails.
  val assertInside = x == 0 or assert(x == 9)
  val assertNot = not(assert(x == 0)) or x == 0
  val reached = x == 9
  // A constant with an `assert` that fails: a condition in the invariant, but not in the step
  pure val bad = Set(1, 2).filter(i => assert(i < 2))
  val usesBad = typed and (x >= 0 or bad.size() == 7)
  val positive = x >= 0
  // In an inductive invariant, an `assert` is a condition like any other.
  val asserted = x.in(0.to(5)) and m.in(Set(Map(1 -> 5))) and l.in(Set([1, 2, 3])) and assert(x < 2)
  val typed = x.in(0.to(2)) and m.in(Set(Map(1 -> 5))) and l.in(Set([1, 2, 3]))
}
