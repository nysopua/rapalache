// Conditions about a state and the step after it. Mixed.json is `quint compile --target=json --step=up3 Mixed.qnt`, with all
// fields left out that rapalache does not read. TLA+ does not allow these without [...]_x.
module Mixed {
  var x: int
  action init = x' = 0
  action up3 = all { x < 3, x' = x + 1 }
  action flip = x' = if (x == 0) 1 else 0
  // After x = 3, there is no step. But this state breaks the first part of each of them.
  temporal both = always(x < 3 and next(x) > x)
  temporal notOr = always(not(x == 3 or next(x) == x))
  temporal ifElse = always(if (x < 3) next(x) > x else false)
  temporal each = always(Set(3, 9).forall(i => x != i and next(x) > x))
  temporal named = always({ val small = x < 3  small and next(x) > x })
  temporal same = always((x < 3) iff (x < 3 and next(x) > x))
  temporal isUp = always(x < 3 implies next(x) > x)
  // Both parts are possible alone, but not together.
  temporal parts = always(next(x) > x) and always(next(x) < x)
  temporal partsOk = always(next(x) > x) and always(next(x) < x + 5)
  temporal can = always(enabled(up3))
  temporal zero = always(eventually(x == 0))
  temporal differ = zero != zero
}
