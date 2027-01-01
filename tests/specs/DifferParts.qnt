// Which divisions keep a variable when Apalache comes to its search, for parts of variables and constants (see `is_steady`).
// DifferParts.json is `quint compile --target=json DifferParts.qnt`, without the fields that rapalache does not read.
module DifferParts {
  const N: int
  var m: str -> int
  var s: Set[int]
  var l: List[int]
  var r: { a: str -> int, b: str -> int }
  action init = all { m' = Map("a" -> -5, "b" -> 2), s' = Set(1), l' = [1], r' = { a: Map("k" -> -5), b: Map("k" -> 2) } }
  action step = all { m' = m, s' = s, l' = l, r' = r }
  val seven = N == 7
  val half = -(m.get("b") - m.get("a")) / m.get("b")
  // They do.
  val twoKeys = (m.get("a") - m.get("b")) / 2 == half
  val negated = -(m.get("b") - m.get("a")) / 2 == half
  val sizes = (s.size() - 8) / 2 == half and (l.length() - 8) / 2 == half and (1 - 8 * s.size()) / 2 == half
  val branches = (if (m.get("b") > 0) m.get("a") - 2 else m.get("b")) / 2 == half
  val nested = (m.get("a") / 2 - 4) / 2 == half and (m.get("b") % 3 - 9) / 2 == half
  val twoFields = (r.a.get("k") - r.b.get("k")) / 2 == half
  // They do not.
  val sameKeys = (m.get("a") - m.get("a") - 7) / 2 == half
  val constant = (N - 14) / 2 == half
}
