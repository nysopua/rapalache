// An assert that fails in an assume, next to a part that decides the result without it
module AssertAssume {
  var x: int
  assume A = or { not(assert(1 == 2)), 1 == 1 }
  action init = x' = 1
  action step = x' = x
  val inv = x > 0
}
