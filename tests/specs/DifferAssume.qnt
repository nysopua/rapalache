// An `assume` that holds for each way to round, but not if Apalache rounds only one of both divisions to 0.
// DifferAssume.json is `quint compile --target=json DifferAssume.qnt`, without the fields that rapalache does not read.
module DifferAssume {
  assume rounded = -7 / 2 == -9 / 2 + 1
  var x: int
  action init = x' = 0
  action step = x' = x
  val fine = x == 0
}
