// The module with the name of the file has `low` only, and `high` holds in some state of the other one.
module partly {
  var x: int
  action init = x' = 0
  action step = x' = x
  val low = x < 0
}

module second {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val high = x > 1
}
