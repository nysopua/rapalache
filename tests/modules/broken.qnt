// rapalache refuses -7 / 2, since tools round it in two ways.
module good {
  var x: int
  action Init = x' = 0
  action Next = x' = x
  val zero = x == 0
}

module broke {
  var s: int
  action init = s' = -7 / 2
  action step = s' = s
}

module late {
  var x: int
  action init = x' = 0
  action step = all { x < 1, x' = x + 1 }
}
