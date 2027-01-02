---- MODULE KeptPlain ----
(* `Kept` with the smallest element in place of each set: b is the one of `above`, and c the one of r.all, which does not have d. *)
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Int;
    b,
    \* @type: Int;
    c,
    \* @type: Int;
    d,
    \* @type: Str;
    name
Init == x = 1 /\ b = 2 /\ c = 0 /\ d = 1 /\ name = "a"
Next == x' = x + 1 /\ UNCHANGED <<b, c, d, name>>
Move == x' = x + 1 /\ b' = x' + 1 /\ UNCHANGED <<c, d, name>>
Either == x' = x + 1 /\ b' \in {b, 0} /\ UNCHANGED <<c, d, name>>
Take == (\E i \in Int: i >= b /\ x' = i) /\ c' = b /\ d' = b - 1 /\ name' = "b" /\ UNCHANGED b
\* @type: Int => Bool;
InAbove(i) == i >= b
\* @type: Int => Bool;
InAll(i) == i >= c /\ i /= d
AboveOk == InAbove(2) /\ ~InAbove(1)
AboveBad == InAbove(x + 1) /\ ~InAbove(x)
ZeroBad == ~InAbove(0)
RecordOk == InAll(0) /\ ~InAll(1)
RecordBad == InAll(x + 1) /\ ~InAll(-x) /\ (x > 3 => ~InAll(x))
NameOk == name = "b" => ~InAll(0)
TakeOk == x >= 1
TakeBad == x /= 7
SmallBad == InAbove(x) \/ x = 0
====
