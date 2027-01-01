// Conditions about a step, by themselves and joined to a temporal operator. TLA+ does not allow these, but Quint does.
// Joined.json is `quint compile --target=json Joined.qnt`, with all fields left out that rapalache does not read.
module Joined {
  var x: int
  action init = x' = 0
  action step = x' = 1 - x
  temporal first = next(x) == 1
  temporal firstBad = next(x) == 0
  temporal boxed = always(x == 0 implies next(x) == 1)
  temporal joined = always(x == 0 implies (next(x) == 1 and eventually(x == 1)))
  temporal joinedBad = always(x == 0 implies (next(x) == 0 and eventually(x == 1)))
  // It holds whatever the spec does.
  temporal alone = always((x == 0 and eventually(x == 0)) implies x == 0)
  temporal started = eventually(x == 5) iff eventually(x == 0 or next(x) == 9)
}
