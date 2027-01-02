// Where a temporal property can have a condition about a step, and where not. The results are in expected/Forms.txt.
// Forms.json is `quint compile --target=json Forms.qnt`, with all fields left out that rapalache does not read.
module Forms {
  var x: int
  var y: int
  action init = all { x' = 0, y' = 0 }
  // 0, 1, 2, 0, 1, 2, ...
  action step = all { x' = (x + 1) % 3, y' = y }
  action lazy = any { step, all { x' = x, y' = y } }
  action stop = all { x < 2, x' = x + 1, y' = y }

  temporal up = always((next(x) > x).orKeep(x))
  temporal upTo2 = always((x < 2 implies next(x) > x).orKeep(x))
  temporal falls = eventually((next(x) < x).mustChange(x))
  temporal jumps = eventually((next(x) > x + 1).mustChange(x))
  temporal again = always(eventually((next(x) < x).mustChange(x)))
  temporal upAtLast = eventually(always((next(x) > x).orKeep(x)))
  temporal neverFalls = not(eventually((next(x) < x).mustChange(x)))
  temporal notUp = not(always((next(x) > x).orKeep(x)))
  temporal pair = always((next(x) != x).orKeep((x, y)))
  temporal yStays = always(false.orKeep(y))
  temporal yChanges = eventually(true.mustChange(y))
  temporal aStep = always(step.orKeep((x, y)))
  temporal named = always({
    val old = x + 0
    (old < 2 implies next(x) > old).orKeep(x)
  })
  temporal around = {
    val old = x + 0
    always((old < 2 implies next(x) > old).orKeep(x))
  }
  temporal keeps = (x < 2 implies next(x) > x).orKeep(x)
  temporal byName = always(keeps)
  temporal each = Set(0, 1).forall(i => always((x == i implies next(x) == i + 1).orKeep(x)))
  temporal follows = always(x == 0 implies eventually((next(x) < x).mustChange(x)))
  temporal upAnd2 = always((next(x) > x).orKeep(x)) and eventually(x == 2)
  temporal differ = always(eventually(x == 0)) != always(eventually(x == 0))
  // It holds whatever the spec does.
  temporal alone = always((x == 0 and eventually(x == 0)) implies x == 0)

  // Not allowed
  temporal first = next(x) == 1
  temporal firstStep = step
  temporal boxed = always(next(x) >= 0)
  temporal diamond = eventually(next(x) == 0)
  temporal boxMust = always((next(x) > x).mustChange(x))
  temporal diamondKeep = eventually((next(x) > x).orKeep(x))
  temporal guarded = always(x < 2 implies (next(x) > x).orKeep(x))
  temporal allInside = always(Set(0, 1).forall(i => (x == i implies next(x) == i + 1).orKeep(x)))
  temporal notInside = always(not((next(x) < x).mustChange(x)))
  temporal joined = always((next(x) >= 0).orKeep(x) and eventually(x == 1))
  temporal leads = x == 0 leadsTo next(x) == 0
  // The part with next(x) does not matter for the result.
  temporal beside = always(x >= 0) or (x < 0 and next(x) == 5)
  temporal can = always(enabled(step))
}
