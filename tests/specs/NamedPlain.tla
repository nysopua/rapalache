---- MODULE NamedPlain ----
(* `Named` with conditions in place of the sets, for Apalache. It gives the results for `Named`. *)
EXTENDS Integers, Sequences, FiniteSets
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Seq(Int);
    q,
    \* @type: Int -> Int;
    f
Init == x = 1 /\ s = {-1, 2} /\ q = <<1, 2>> /\ f = [i \in {1, 2} |-> i]
Next == x' = x + 1 /\ s' = {i + 1: i \in s} /\ q' = Append(q, x - 2) /\ UNCHANGED f
Take == \E i \in Int: \E k \in Int: i > x /\ i /= 3 /\ k > x /\ x' = i + 2 * k /\ UNCHANGED <<s, q, f>>
TakeArg == \E i \in Int: ((i >= 0 /\ i /= 0 /\ i /= 1) \/ i = -5) /\ x' = i /\ UNCHANGED <<s, q, f>>
TakeIf == \E i \in Int: (IF x > 1 THEN i >= 0 ELSE i < 0) /\ x' = i /\ UNCHANGED <<s, q, f>>
TakeRecord == \E i \in Int: i >= 0 /\ i /= x /\ x' = i + 7 /\ UNCHANGED <<s, q, f>>
TakeUnion == \E i \in Int: (i = 10 \/ i > 20) /\ x' = i /\ UNCHANGED <<s, q, f>>
ArgOk == x >= 0 /\ x /= 0 /\ x >= 1
ArgBad == x >= 0 /\ x /= 2
WhereOk == x > 0 /\ x + 1 > 0 /\ ~(0 > 0)
WhereBad == \A y \in s: y > 0
WhereBad2 == x > 0 /\ ~(x - 2 > 0)
SeqOk == TRUE
SeqBad == \A i \in DOMAIN q: q[i] >= 0
SeqBad2 == \A i \in DOMAIN q: q[i] >= 0 /\ q[i] /= 0
RecOk == x >= 0
RecBad == x >= 0 /\ x /= 3
TupOk == x >= 0 /\ x = x
TupBad == x >= 0 /\ x /= 3
IfOk == IF x > 1 THEN TRUE ELSE x >= 0
IfBad == IF x > 1 THEN x - 1 >= 0 /\ x - 1 /= 0 ELSE x - 1 >= 0 /\ x - 1 /= 1 /\ x - 1 /= 0
GuardOk == ~(IF x > 5 THEN x <= 5 ELSE x > 5)
GuardBad == IF x > 5 THEN x > 6 ELSE x <= 5
UnionOk == x = 1 \/ x /= 1
UnionBad == x = 1 \/ (x /= 1 /\ x /= 2)
Union2Bad == x = 1 \/ x > 2
FiniteOk == TRUE
FiniteBad == x < 2
WithinOk == x >= 0
WithinBad == \A y \in s: y >= 0
WithinBad2 == x >= 0 /\ x /= 2
EqualOk == TRUE
EqualBad == (x + 1 >= 0 /\ x + 1 /= x) /\ (x - 1 >= 0 /\ x - 1 /= x /\ x - 1 /= 1)
FunOk == TRUE
FunBad == x >= 0 /\ x /= 2
FunEmptyOk == {i \in {1}: i > x} = {} \/ (x >= 0 /\ x /= 2)
FunEmptyOk2 == {i \in {1}: i > x} = {} \/ (x >= 0 /\ x /= 2)
PowBad == (\A y \in s: y >= 0 \/ y = -1) /\ (\A y \in s: y /= 3)
PowOk == \A y \in s: y >= -1 /\ y <= 30
BigOk == x >= 0 /\ x <= 9000
BigBad == (x >= 0 /\ x <= 9000 /\ x >= 3) \/ x < 2
VagueOk == ~(-x >= 0 /\ -x /= 7)
VagueBad == x >= 0 /\ x /= 1
StepOk == (~(\E j \in s: 2 - x = j + 3)) \/ x = 0
StepBad == ~(\E j \in s: x + 1 = j + 3)
NestedBad == x + 1 > x /\ 2 > x
====
