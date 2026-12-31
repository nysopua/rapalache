------------------------------ MODULE Guards ------------------------------
\* Properties for which random specs rarely notice a mistake in the encoding.
EXTENDS Integers, FiniteSets
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y,
  \* @type: Set(Int);
  s
Init == x \in 0..2 /\ y \in 0..2 /\ s = {}
Next == x' \in 0..2 /\ y' = x /\ s' = {z \in {x'}: z > 0} \union {y'}

\* A cell that equals another one, but is not in the set, must not count for it.
CardOk == Cardinality(s) >= 1 \/ s = {}
CardBad == Cardinality(s) /= 2

\* No witness may be taken for a condition, since it can also have to be false.
IfOk == IF \E a \in {x, 2}: a > 1 THEN TRUE ELSE FALSE
IfBad == IF \E a \in {x, y}: a > 1 THEN FALSE ELSE TRUE
EquivOk == (\E a \in {x, 2}: a > 1) <=> TRUE

\* The remainder is never negative, not even for a negative divisor.
ModOk == /\ ((x - 5) % (-3)) \in 0..2
         /\ x - 5 = ((-3) * ((x - 5) \div (-3))) + ((x - 5) % (-3))
===========================================================================
