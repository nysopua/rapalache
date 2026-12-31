// rapalache does not support apalache::generate.
module good {
  var x: int
  action Init = x' = 0
  action Next = x' = x
  val zero = x == 0
}

module broke {
  var s: Set[int]
  action init = {
    nondet i: Set[int] = apalache::generate(3)
    s' = i
  }
  action step = s' = s
}

module late {
  var x: int
  action init = x' = 0
  action step = all { x < 1, x' = x + 1 }
}
