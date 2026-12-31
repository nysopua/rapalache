// `high` holds in some state of `grows` only. `other` does not have it. Only `stuck` has `odd`, which never holds.
module still {
  var x: int
  action init = x' = 0
  action step = x' = x
  val high = x > 1
  val zero = x == 0
  val huge = x > 100
}

module other {
  var x: int
  action init = x' = 2
  action step = x' = x
}

module stuck {
  var x: int
  action init = x' = 0
  action step = all { x < 1, x' = x + 1 }
  val high = x > 1
  val odd = x == -1
}

module grows {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val high = x > 1
  val huge = x > 100
}

module last {
  import grows.*
}
