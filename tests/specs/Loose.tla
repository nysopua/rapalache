---- MODULE Loose ----
(* Sets that TLA+ does not specify, in infinite sets. `LoosePlain` has any possible value in place of f[3] and g[3]. *)
EXTENDS Integers, FiniteSets
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Int -> Int;
    f,
    \* @type: Int -> Set(Int);
    g
Init == x = 1 /\ s = {} /\ f = [i \in {1, 2} |-> i] /\ g = [i \in {1, 2} |-> {i}]
Next == x' = x + 1 /\ UNCHANGED <<s, f, g>>
Guard == Nat \ g[3] = {1} /\ x' = 7 /\ UNCHANGED <<s, f, g>>
Keep == x' = x + 1 /\ UNCHANGED <<f, g>> /\ s' = Nat \ UNION {1..f[3]}
KeepUsed == LET T == UNION {1..f[3]} IN (1 \in T \/ x >= 0) /\ x' = x + 1 /\ UNCHANGED <<f, g>> /\ s' = {i \in Nat: i \notin T}
EqualBad == Nat \ g[3] /= {1}
EqualBad2 == x < 2 \/ Nat \ g[x + 1] /= {1}
RecordBad == [a |-> Nat \ g[3], b |-> 1] /= [a |-> {1}, b |-> 1]
InBad == (Nat \ g[3]) \notin {{1}, {}}
FiniteBad == IsFiniteSet(Nat \intersect g[3])
FiniteBad2 == ~IsFiniteSet(Nat \ g[3])
FiniteOk == IsFiniteSet({x} \intersect g[3])
SevenBad == x /= 7
OneOk == x > 1 /\ 1 \in s => f[3] < 1
OneBad == x = 1 \/ 1 \in s
====
