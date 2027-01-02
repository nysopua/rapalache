------------------------------- MODULE Ranges -------------------------------
\* The elements of a..b, where a and b depend on the state. Apalache refuses these, so the expected results come from
\* the same spec with the definitions of R and Numbers that are comments.
EXTENDS Integers, Sequences, FiniteSets, Apalache
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y,
  \* @type: Set(Int);
  s,
  \* @type: Int -> Int;
  f
\* @type: (Int, Int) => Set(Int);
R(a, b) == a..b
\* R(a, b) == {i \in -100..100: a <= i /\ i <= b}
\* @type: Int => Seq(Int);
Numbers(n) == MkSeq(n, LAMBDA i: i)
\* Numbers(n) == SubSeq(<<1, 2, 3, 4>>, 1, n)

Init == x \in 0..3 /\ y = 0 /\ s = {} /\ f = [i \in {1, 2} |-> i]
Next ==
  /\ x' \in {1, 2, 4}
  /\ y' = (IF x > 2 THEN y - x ELSE y + x)
  /\ s' = R(y - 1, x + 1)
  /\ f' = [i \in R(1, x) |-> i * x]
\* The limits have to follow the variables through many steps.
Count == x' = x + 1 /\ y' = y - x /\ s' = R(x, x + 1) /\ UNCHANGED f

CardOk == Cardinality(R(1, x)) = x
EmptyOk == R(x + 1, x) = {}
CardBad == Cardinality(s) /= 5
\* Products, quotients and remainders with negative numbers
ArithOk == \A i \in R(-(2 * x), (y - 7) \div (-2)): i >= -8 /\ i <= 9
ArithBad == \A i \in R(-(2 * x), (y - 7) \div (-2)): i /= 5
ModOk == R(0, (y - 1) % 3) \subseteq {0, 1, 2}
ModBad == 2 \notin R(0, (y - 1) % 3)
\* These need the elements, while a membership test or a quantifier can do without.
ModBad2 == Cardinality(R(0, (x + 1) % 3)) /= 3
ProductBad == x = 0 \/ Cardinality(R(-50, (x + 1) * (y - 20))) /= 15
SeqOk == Len(Numbers(x)) = x /\ (x > 0 => Numbers(x)[x] = x) /\ Numbers(x - 9) = <<>>
SeqBad == Len(Numbers(x)) /= 2
SetBad == \A i \in s: i /= -5
\* The domain of a function, and a value of the function as the end
DomOk == \A i \in DOMAIN f: f[i] >= i
DomBad == Cardinality({f[i]: i \in DOMAIN f}) < 4
AppBad == IF 1 \in DOMAIN f THEN Cardinality(R(1, f[1])) < 4 ELSE TRUE
SumOk == ApaFoldSet(LAMBDA a, i: a + i, 0, R(1, x)) * 2 = x * (x + 1)
SetLimitBad == \A i \in s: Cardinality(R(i, 3)) /= 8
\* The elements do not matter for x = 1, and nothing limits them for other x.
UnusedBad == (IF x = 1 THEN 0 ELSE Cardinality(R(f[9], f[9]))) = 1
CountBad == s /= {9, 10}
=============================================================================
