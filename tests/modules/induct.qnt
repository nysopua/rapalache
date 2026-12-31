module induct {
  var x: int
  action init = x' = 0
  action step = x' = x + 2
  invariant notThree = x != 3
  val small = x < 5
  val Even = x.in(Nat) and x % 2 == 0
  val Any = x.in(Int)
  val Three = x.in(0.to(3))
}
