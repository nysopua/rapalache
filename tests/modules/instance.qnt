// The invariant `safe` is used by q::inv and by `Good`, and quint notes in two ways where it comes from.
module instance {
  import counter(N = 4).*
}

module counter {
  const N: int
  var x: int
  action init = x' = 0
  action step = x' = if (x < N) x + 1 else 0
  val safe = x != N + 1
  val Good = and { x.in(Int), safe, x >= 0, x <= N }
}
