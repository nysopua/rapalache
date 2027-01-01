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

module relay {
  import wrapped.*
  action begun(n) = first(n)
  action further = again
  val current = now
}

module uses {
  const N: int
  import relay.*
  action begin = begun(N)
  action stay = further
  val value = current
}

module far {
  import counter.*
  import uses(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == value
}

module other {
  var x: int
  action start = x' = 0
  action same = x' = x
}

// The two are different variables, and quint compile keeps them apart.
module unlike {
  import other as o
  import proto(N = 5).*
  action init = all { o::start, begin }
  action step = all { o::same, stay }
  val apart = o::x == value
}

module lone {
  import counter as c
  import proto(N = 5).*
  action init = all { c::reset, begin }
  action step = all { c::keep, stay }
  val apart = c::x == value
}

module single {
  import counter.reset
  import counter.keep
  import counter.x
  import proto(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == value
}
