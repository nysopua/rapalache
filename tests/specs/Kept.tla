---- MODULE Kept ----
(* An infinite set as the value of a variable *)
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    above,
    \* @type: { all: Set(Int), name: Str };
    r
Init == x = 1 /\ above = {i \in Int: i > x} /\ r = [all |-> Nat \ {x}, name |-> "a"]
\* The set is still about the first state.
Next == x' = x + 1 /\ UNCHANGED <<above, r>>
\* This one is about the state after the step.
Move == x' = x + 1 /\ above' = {i \in Int: i > x'} /\ UNCHANGED r
Either == x' = x + 1 /\ above' \in {above, Nat} /\ UNCHANGED r
Take == x' \in above /\ r' = [r EXCEPT !.all = above, !.name = "b"] /\ UNCHANGED above

AboveOk == 2 \in above /\ 1 \notin above
AboveBad == x + 1 \in above /\ x \notin above
ZeroBad == 0 \notin above
RecordOk == 0 \in r.all /\ 1 \notin r.all
RecordBad == x + 1 \in r.all /\ -x \notin r.all /\ (x > 3 => x \notin r.all)
NameOk == r.name = "b" => 0 \notin r.all
TakeOk == x >= 1
TakeBad == x /= 7
SmallBad == {0, x} \subseteq above \union {0}
====
