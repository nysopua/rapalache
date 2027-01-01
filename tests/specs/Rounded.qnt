// An `assume` that is only true for some of the ways to round, see Differ.qnt.
module Rounded {
  var x: int
  assume rounded = 7 / -2 == -3
  action init = x' = -7
  action step = x' = x
  val always7 = x == -7
}
