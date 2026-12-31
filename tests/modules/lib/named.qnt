module named {
  var y: int
  action init = y' = 0
  action step = y' = y
  val safe = y == 0
}
