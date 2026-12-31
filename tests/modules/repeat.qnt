// Counts from 0 to 2, and then stays there.
module repeat {
  var x: int
  action init = x' = 0
  action step = x' = if (x < 2) x + 1 else x
  temporal comes = eventually(x == 2)
  temporal stays = always(x == 2 implies always(x == 2))
  temporal back = always(eventually(x == 1))
}
