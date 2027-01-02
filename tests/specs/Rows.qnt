// The type of a parameter names a field twice: G[C] is { foo: int | { foo: int, bar: bool } }.
module Rows {
  type G[o] = { foo: int | o }
  type C = G[{ bar: bool }]
  var s: C
  pure def more(c: G[C]): G[C] = { foo: c.foo + 1, bar: true }
  action init = s' = { foo: 1, bar: true }
  action step = s' = more(s)
  val ok = s.foo < 10
  val bad = s.foo < 2
}
