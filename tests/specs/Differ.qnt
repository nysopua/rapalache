// What checkers for Quint do not agree on, so that rapalache refuses it. The results are in expected/Differ.txt.
// Differ.json is `quint compile --target=json Differ.qnt`, with all definitions, and without the fields that rapalache does not read.
module Differ {
  var x: int
  var y: int
  action init = all { x' = -7, y' = 2 }
  action same = all { x' = x, y' = y }
  action swap = all { x' = y, y' = x }
  action up = all { x' = x + 1, y' = y }

  // `quint run` rounds -7 / 2 to -3, and the others to -4. rapalache reports what is wrong for one of them.
  val halfDown = x / 2 == -4
  val halfUp = x / 2 == -3
  val restUp = x % 2 == 1
  val restDown = x % 2 == -1
  // For 7 / -2, it is TLC that says something else.
  val byNegative = -x / -y == -3
  val restNegative = -x % -y == 1
  // Here, all agree.
  val exact = (x - 1) / 2 == -4 and (x - 1) % 2 == 0 and -x / y == 3 and -x % y == 1
  val exactNegative = (x - 1) / -2 == 4
  val guarded = x >= 0 implies x / 2 >= 0
  val either = x / 2 <= -3
  val eitherNegative = -x / -y == -3 or -x / -y == -4
  // Apalache rounds some divisions of two constants to 0, and others so that the rest is not negative.
  val constant = -7 / 2 == x / 2
  val constantRest = -7 % 2 == x % 2
  val constantNamed = { val a = -7 / 2 a == x / 2 }
  val constantUp = -7 / 2 == -3
  val constantOnly = -7 / 2 == -3 or -7 / 2 == -4
  // Apalache makes a number of these first, although they have variables. So it finds a violation of each: -3 is not -4.
  val zeroTimes = (x * 0 - 7) / 2 == x / 2
  val zeroFirst = (0 * x - 7) / 2 == x / 2
  val zeroRest = (x * 0 - 7) % 2 == x % 2
  val minusSelf = (x - x - 7) / 2 == x / 2
  val minusSum = ((x + y) - (x + y) - 7) / 2 == x / 2
  val powerZero = (x^0 - 8) / 2 == x / 2
  val restOne = (x % 1 - 7) / 2 == x / 2
  val sameIf = (if (x < 0) -7 else -7) / 2 == x / 2
  val surelyIf = (if (x == x) -7 else x) / 2 == x / 2
  val surelyOr = (if (x < 0 or true) -7 else x) / 2 == x / 2
  val tuplesIf = (if ((x, 1) == (x, 2)) x else -7) / 2 == x / 2
  val emptyIf = (if (Set().contains(x)) x else -7) / 2 == x / 2
  val filterIf = (if (Set(x).filter(i => false).exists(i => i == 0)) x else -7) / 2 == x / 2
  val sizeZero = (1.to(x - x).size() * y - 7) / 2 == x / 2
  val fieldZero = ({ a: 0, b: x }.a * x - 7) / 2 == x / 2
  def zeroOf(a) = a * 0 - 7
  val callZero = zeroOf(x) / 2 == x / 2
  // All checkers say 3 here, but 4 for two variables.
  val foldedNegative = (x * 0 - 7) / (y * 0 - 2) == 3
  val onlyNumbers = (-3 - 4 + 0) / 2 == x / 2
  // Apalache computes the copy in `exists` before its search, and the other one later.
  val halves = Set(1, 2).map(k => -7).map(i => i / 2)
  val twoCopies = halves.exists(h => h == -4) iff halves.contains(-4)
  action stuck = all { -7 / 2 == x / 2, same }
  val quotientOne = (x / x - 8) / 2 == x / 2
  // 7 / 2 rounds up only for variables that are negative. So this is no violation for any checker.
  val byMinusTwo = Set(x).forall(i => i / -2 == x / -2)
  val restMinusTwo = Set(x).forall(i => i % -2 == x % -2)
  // Apalache does not do that here, but rapalache does not know it.
  val onlyIf1 = (if (x < y) -7 else 7) / 2 == x / 2
  val sameSign = (if (Set(y).contains(x)) 10 else -7) / 2 < 9
  val sizeLess = (Set(x, y).size() - 9) / 2 == x / 2
  // For the element of a set, Apalache can put in the expression that makes it.
  val mapped = Set(1, 2).map(k => -7).forall(i => i / 2 == x / 2)
  val member = (-7).in(Set(x).filter(i => i / 2 == x / 2))
  val sizeMinus = (x + Set(1).size() - (x + 1) - 7) / 2 == x / 2
  val sameBranches = (if ((if (x < 0) y > 0 else y > 0) == (y > 0)) -7 else x) / 2 == x / 2
  val staysSmall = x < 9
  action fromMapped = {
    nondet i = Set(1, 2).map(k => -7).oneOf()
    all { x' = if (i / 2 == x / 2) x else 9, y' = y }
  }
  // And here it knows that all agree.
  val times1 = (x * 1 + 0) / 2 == x / 2
  val minusOther = (x - y + 2) / 2 == x / 2
  // For TLC, % with a negative divisor is a mistake, also if nothing is left.
  val restExact = (x - 1) % -2 == 0
  val restUnused = x < 0 or x % -2 == 0
  val power = 2^(x / 2 + 5) >= 2
  // The same rounding for all divisions
  val together = (x / 2 == -3 and x % 2 == -1) or (x / 2 == -4 and x % 2 == 1)
  val notMixed = x / 2 == -3 implies (x - 2) / 2 == -4
  // 9 / -2 rounds down only if 7 / -2 does.
  val sameWay = -x / -y == -4 iff (2 - x) / -y == -5
  val reachedByNone = x / 2 == -5
  val oneWay = not(x / 2 == -3 and -x / -y == -4)
  val never = x / 2 != -5 and -x / -y != -5
  val zero = 7 / (x + 7) < 100

  // `quint run` picks one i, and the others try all of them.
  pure val luck = { nondet i = 1.to(9).oneOf() i < 5 }
  pure def below(n) = { nondet i = 1.to(9).oneOf() i < n }
  val lucky = luck
  val luckyBelow = below(5)
  action pick = { nondet i = 1.to(9).oneOf() i < 5 }
  val picked = pick
  val notPicked = not(pick)
  action pickBelow(n) = { nondet i = 1.to(9).oneOf() i < n }
  val pickedBelow = pickBelow(5)
  val some = 1.to(9).exists(i => i < 5)

  action each = { nondet i = 1.to(2).oneOf() all { i > 1, x' = x + i, y' = y } }
  action nested = any { same, { val n = 2 nondet i = 1.to(n).oneOf() nondet j = i.to(n).oneOf() all { x' = x + j, y' = y } } }
  action inIf = if (x < 0) each else same
  action guard = all { pick, same }
  action inAction = { action go = { nondet i = 1.to(2).oneOf() x' = x + i } all { go, y' = y } }
  action unlucky = all { not(pick), same }
  action condition = if (pick) same else each
  action local = { val b = { nondet i = 1.to(9).oneOf() i < 5 } all { b, same } }
  action equal = all { pick == true, same }
  def apply(f) = f(2)
  action given = all { apply(n => { nondet i = 1.to(9).oneOf() i < n }), same }

  // Apalache finds a violation of each: -7 / 2 is -3, but debt.get(1) / 2 and a / 2 are -4.
  pure val debt = Map(1 -> -7)
  val twoWays = debt.get(1) / 2 == -7 / 2
  pure def half(a) = a / 2
  val twoHalves = half(-7) == half(debt.get(1))
  val large = { val a = -170141183460469231731687303715884105727 a / 2 == -170141183460469231731687303715884105727 / 2 }
  val largeExact = -170141183460469231731687303715884105728 / 2 < 0
  // All say 3, but for names in place of the numbers, Apalache says 4.
  val bothNegative = -7 / -2 == 3
  val twoNamed = { val a = -7 a / 2 == -7 / 2 }
  val down = x / 4 == -2
  val up0 = x / 4 == -1
  action start3 = { nondet i = Set(-9).oneOf() all { init, i / 4 == -2 } }
  action start4 = { nondet i = Set(-9).oneOf() all { init, i / 4 == -3 } }
  // Apalache has no step here, and the others have one.
  action only3 = all { x / 2 == -3, same }
  action only4 = all { x / 2 == -4, same }

  action forEach(act) = { nondet i = 1.to(2).oneOf() all { act(i), y' = y } }
  action chooseX(i) = { nondet j = i.to(2).oneOf() x' = x + j }
  action passed = forEach(chooseX)
  action passedLambda = forEach(i => { nondet j = i.to(2).oneOf() x' = x + j })
  action onlyIf(c, act) = all { c, act }
  action passedStep = onlyIf(x < 9, each)
  action passedCondition = onlyIf(pick, same)
  action refuted(c, act) = all { not(c), act }
  action passedNot = refuted(pick, same)
  action shadow = { action go = each all { { val go = x + 1 go < 99 }, go } }
  action passedLocal = { action small(p) = all { x < 5, p } any { small(each), same } }
  action passedLocalNot = { action unless(p) = all { not(p), same } any { unless(pick), same } }
  // Each of the two sees its own `part`.
  action steady = { action part(c) = all { c, same } part(pick) }
  action refusing = { pure def part(c) = not(c) all { part(pick), up } }
  action twice = any { { action part(p) = all { x < 5, p } part(each) }, { action part(p) = all { x < 6, p } part(each) } }
  action partNot = any { { action part(p) = all { x < 5, p } part(each) }, { action part(p) = all { not(p), same } part(pick) } }
  // This is not the action `go` of inAction.
  val hidden = { val go = x + 1 go < 99 }

  // x and y change, but neither the set nor the sum.
  temporal keepSet = always(false.orKeep(Set(x, y)))
  temporal keepSum = always(false.orKeep(x + y))
  temporal changeSet = eventually(true.mustChange(Set(x, y)))
  temporal keepPart = always(false.orKeep((x, x + y)))
  temporal keepTuple = always(false.orKeep((x, y)))
  temporal keepNested = always(false.orKeep((x, (y, x))))
  temporal keepOne = always(false.orKeep(Set(x)))
  temporal keepRecord = always(false.orKeep({ a: x, b: y }))
  temporal keepRecordSum = always(false.orKeep({ a: x + y }))
  val vars = (x, y)
  temporal keepNamed = always(false.orKeep(vars))
  temporal keepLocal = { val all2 = (x, y) always(false.orKeep(all2)) }
  temporal keepLocalSum = { val sum = x + y always(false.orKeep(sum)) }
  temporal steps = always(each.orKeep((x, y)))
  temporal stepInside = always({ nondet i = 1.to(2).oneOf() all { x' = x + i, y' = y } }.orKeep((x, y)))
  temporal stepLocal = { action g = { nondet i = 1.to(2).oneOf() all { x' = x + i, y' = y } } always(g.orKeep((x, y))) }
  temporal chance = always({ nondet i = 1.to(9).oneOf() i < 5 })
}
