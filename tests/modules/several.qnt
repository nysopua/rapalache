// The module with the name of the file needs a value for N, so the others are checked.
module several {
  import broke from "./broken"
  const N: int
  var x: int
  action init = x' = 0
  action step = x' = if (x < N) x + 1 else x
  val small = x < N
}

module library {
  pure val a = 1
}

module far {
  import several(N = 100).*
}

module near {
  import several(N = 2).*
}

module last {
  import several(N = 200).*
}
