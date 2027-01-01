// `quint compile` leaves out each ASSUME that is not in the main module.
module ring {
  type Node = int
  type Pair = { a: Node, b: Set[Node] }
  const N: int
  const S: Set[Node]
  const op: (int) => int
  pure def first(p: Pair): Node = p.a
  assume positive = S.forall(i => { val k = first({ a: i, b: S }) k > 0 })
  assume more = op(N) == N + 1
  assume several = S.exists(k => S.exists(i => i != k))
  var x: int
  action start = x' = N
  action keep = x' = x
}

module limit {
  const M: int
  assume big = M > 3
  pure def inc(i) = i + 1
}

module good {
  import limit.*
  import ring(N = 2, S = Set(1, 2), op = inc).*
  action init = start
  action step = keep
}

module zero {
  import ring(N = 2, S = Set(0, 2), op = (i => i + 1)) as r
  action init = r::start
  action step = r::keep
}

module minus {
  import ring(N = 2, S = Set(1, 2), op = iuminus) as r
  action init = r::start
  action step = r::keep
}

module middle {
  const K: int
  import ring(N = K, S = Set(1, K), op = (i => i + 1)) as r
  action go = r::start
  action on = r::keep
}

module two {
  import middle(K = 2) as m
  action init = m::go
  action step = m::on
}

module one {
  import middle(K = 1) as m
  action init = m::go
  action step = m::on
}

module odd {
  assume never = 1 > 2
  pure val seven = 7
}

module plain {
  import odd.*
  var y: int
  action init = y' = seven
  action step = y' = y
}

module huge {
  const T: Set[int]
  assume finite = T.powerset().powerset().powerset().size() == 1
  var z: int
  action go = z' = 0
  action on = z' = z
}

module unknown {
  import huge(T = Set(1, 2, 3, 4, 5, 6)) as h
  action init = h::go
  action step = h::on
  val zero = h::z == 0
  val one = h::z == 1
}

module free {
  const M: int
  pure val m = M
}

module between {
  import free.*
  assume low = 1 < m
  pure val one = 1
}

module open {
  import between.*
  var w: int
  action init = w' = one
  action step = w' = w
}

module signs {
  pure def positive(i) = i > 0
}

module passes {
  import signs.*
  export signs.*
}

module literals {
  import passes.*
  const N: int
  assume passed = positive(N)
  assume two = [1, N].length() == 2
  assume sides = (1, N)._2 == N
  assume keys1 = Map(1 -> N).keys() == Set(1)
  assume second = [1, N][1] == 2
  var v: int
  action go = v' = N
  action on = v' = v
}

module right {
  import literals(N = 2) as p
  action init = p::go
  action step = p::on
}

module wrong {
  import literals(N = 3) as p
  action init = p::go
  action step = p::on
}
