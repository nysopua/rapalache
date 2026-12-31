// Only a module without the name of the file has init and step, and it has them as Init and Next.
module lib {
  pure val a = 1
}

module machine {
  var x: int
  action init = x' = 5
  action Init = x' = 0
  action Next = x' = 1 - x
  val zero = x == 0
}
