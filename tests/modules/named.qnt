// It imports a module with the name of this file.
module machine {
  import named as other from "./lib/named"
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val safe = x < 1
}
