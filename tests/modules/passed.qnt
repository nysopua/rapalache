// Like mixed.qnt. Together with the module `lone` there, `quint compile` 0.35.1 stops with an internal error.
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

module passes {
  import counter.*
  export counter.*
}

module passed {
  import passes.*
  import proto(N = 5).*
  action init = all { reset, begin }
  action step = all { keep, stay }
  val apart = x == value
}
