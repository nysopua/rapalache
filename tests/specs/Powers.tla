---- MODULE Powers ----
(* Powers with an exponent that depends on the state *)
EXTENDS Integers, Apalache
VARIABLES
    \* @type: Int;
    x,
    \* @type: Int;
    n,
    \* @type: Int -> Int;
    f
Init == x = 0 /\ n \in 2..3 /\ f = [i \in {1, 2} |-> i]
Next == x' = x + 1 /\ UNCHANGED <<n, f>>
Down == x' = x - 1 /\ UNCHANGED <<n, f>>
Far == x' \in 0..400 /\ UNCHANGED <<n, f>>
Any == x' \in Int /\ UNCHANGED <<n, f>>
Around == x' \in -1..1 /\ UNCHANGED <<n, f>>
Zeros == x' \in 0..1 /\ n' \in 0..1 /\ UNCHANGED f
Keep == x' = x - 1 /\ n' = 2 ^ x' /\ UNCHANGED f
ValuesOk == 2 ^ x \in {1, 2, 4, 8}
ValuesBad == 2 ^ x /= 8
BaseOk == n ^ x >= 2 ^ x /\ (n ^ 2 = 4 \/ n ^ 2 = 9)
BaseBad == n ^ x /= 27
SumOk == 2 ^ (x + 1) = 2 * 2 ^ x
SumBad == 2 ^ (x + n) < 64
NodesOk == \A h \in 0..x: 2 ^ h <= 2 ^ x
NodesBad == \A h \in 0..x: 2 ^ h < 2 ^ x \/ h < 3
NegativeBase == (0 - n) ^ x /= -8
ParentsOk == {7 \div 2 ^ h: h \in 1..x} \subseteq {3, 1, 0}
ParentsBad == 0 \notin {7 \div 2 ^ h: h \in 1..x}
RangeOk == 2 ^ x - 1 \in 0..2 ^ x
GuardOk == x < 0 \/ 2 ^ x > 0
GuardBad == 2 ^ x > 0
OutsideBad == 2 ^ f[3] /= 8
FromTwoOk == 2 ^ n = (IF n = 2 THEN 4 ELSE 8)
NegativeBad == 2 ^ x \in {1, 2}
GenBad == \A g \in { Gen(1) }: 2 ^ g /= 8
GenWholeBad == \A g \in { Gen(1) }: g >= 0 => 2 ^ g /= 8
ZeroBad == 0 ^ x = 1 - x
ZeroBaseBad == n ^ x = 1 \/ x = 1
ZeroSameOk == 0 ^ x = 0 ^ x /\ n ^ x = n ^ (0 + x)
KeepOk == x < 0 => n = 2 ^ x
KeepBad == x < 0 => n /= 2 ^ x
AgainOk == 2 ^ (x - 1) = 2 ^ (x - 1)
MovedOk == 2 ^ (x - 1) = 2 ^ (x + 1 - 2)
LargeOk == x <= 1 \/ 10 ^ (x + 30) > 10 ^ 31
====
