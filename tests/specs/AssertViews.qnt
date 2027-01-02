// An assert that fails, and several violations that differ in the value of a view
module AssertViews {
  var x: int
  var on: bool

  action init = all { x' = 0, nondet b = Bool.oneOf() on' = b }
  // It fails only after a violation of `off` in the first state.
  action step = all { on implies assert(not(on)), x' = x + 1, nondet b = Bool.oneOf() on' = b }
  val off = not(on)
  val view = on

  // The assert fails in another first state than the violation of `positive`.
  action start = any {
    all { x' = 0, on' = true },
    all { assert(false), x' = 1, on' = true },
  }
  val positive = x > 0
  val number = x
}
