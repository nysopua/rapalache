---- MODULE LoosePlain ----
(* `Loose` with a constant for f[3] and for g[3], and with 0..5 for Nat *)
EXTENDS Integers, FiniteSets
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Int;
    f3,
    \* @type: Set(Int);
    g3
N == 0..5
Init == x = 1 /\ s = {} /\ f3 \in -3..3 /\ g3 \in SUBSET (-1..5)
Next == x' = x + 1 /\ UNCHANGED <<s, f3, g3>>
Guard == N \ g3 = {1} /\ x' = 7 /\ UNCHANGED <<s, f3, g3>>
Keep == x' = x + 1 /\ UNCHANGED <<f3, g3>> /\ s' = {i \in N: ~(1 <= i /\ i <= f3)}
KeepUsed == Keep
EqualBad == N \ g3 /= {1}
EqualBad2 == x < 2 \/ N \ g3 /= {1}
RecordBad == [a |-> N \ g3, b |-> 1] /= [a |-> {1}, b |-> 1]
InBad == (N \ g3) \notin {{1}, {}}
SevenBad == x /= 7
OneOk == x > 1 /\ 1 \in s => f3 < 1
OneBad == x = 1 \/ 1 \in s
====
