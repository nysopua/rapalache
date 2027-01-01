// `quint compile` 0.35.1 takes one x for the other in `near` and `deep`, and then `apart` holds.
module counter {
  var x: int
  action reset = x' = 0
  action startAt(n) = x' = n
  action keep = x' = x
}

module proto {
  const N: int
  import counter.*
  action begin = startAt(N)
  action stay = keep
  val value = x
}

module near {
  import counter.*
  import proto(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == value
}

module middle {
  const K: int
  import counter.*
  import proto(N = K).*
  action go = all { reset, begin }
  action on = all { keep, stay }
  val same = x == value
}

module deep {
  import middle(K = 5) as m
  action init = m::go
  action step = m::on
  val apart = m::same
}

module named {
  import counter.*
  import proto(N = 5) as p
  action init = all { reset, p::begin }
  action step = all { keep, p::stay }
  val apart = x == p::value
}

module wrapped {
  import counter.*
  action first(n) = startAt(n)
  action again = keep
  val now = x
}

module uses {
  const N: int
  import wrapped.*
  action begin = first(N)
  action stay = again
  val value = now
}

module far {
  import counter.*
  import uses(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == value
}
