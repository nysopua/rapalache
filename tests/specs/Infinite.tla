---- MODULE Infinite ----
(* Differences and intersections with an infinite set *)
EXTENDS Integers, FiniteSets
VARIABLES
    \* @type: Int;
    x,
    \* @type: { a: Int, b: Str };
    r,
    \* @type: Str -> Int;
    f,
    \* @type: Set(Int);
    s
Positive == Nat \ {0}
Negative == Int \ Nat
Few == Nat \intersect (-2)..3
Rest == s \intersect Nat
Other(t) == Nat \ t
Init == x \in Positive /\ r \in [a: Negative, b: {"u"}] /\ f \in [{"u", "v"} -> Few] /\ s = {-1, 0, 1}
Next == \/ \E d \in Positive: x' = x + d /\ UNCHANGED <<r, f, s>>
        \/ \E d \in Negative \ {-1}: r' = [r EXCEPT !.a = d] /\ UNCHANGED <<x, f, s>>
        \/ \E d \in Other(s) \intersect Few: f' = [f EXCEPT !["u"] = d] /\ UNCHANGED <<x, r, s>>
        \/ x' \in Int \ (Int \ {1, 2}) /\ s' = s \ Nat /\ UNCHANGED <<r, f>>
Zero == x = 0 /\ r = [a |-> 0, b |-> "u"] /\ f = [i \in {"u"} |-> 0] /\ s = {}
Stay == UNCHANGED <<x, r, f, s>>

XOk == x > 0
XBad == x > 1
ROk == r.a < 0
RBad == r.a /= -1
FOk == f["u"] \in 0..3 /\ f["v"] >= 0
FBad == f["u"] < 3
FBad2 == f["v"] > 0
SOk == s \intersect Nat \subseteq {0, 1}
SBad == Rest /= {}
InOk == x \in Positive /\ r.a \in Negative /\ r.a \notin Nat \ {5}
InBad == x \in Positive \ {7}
InBad2 == x \notin Nat \intersect {3, 4}
InBad3 == r.a \in Int \ {-4}
ExOk == \E y \in Positive: y = x
ExBad == \E y \in Positive: y + 1 = x
AllOk == \A y \in Positive: y + x > 1
AllBad == \A y \in Positive: y + x > 2
SetOk == [a |-> x, b |-> r.a] \in [a: Positive, b: Negative]
SetBad == [a |-> x, b |-> r.a] \in [a: Positive, b: Negative \ {-2}]
SubOk == {x} \subseteq Positive
SubBad == {x, r.a} \subseteq Int \ {1}
PowOk == {x} \in SUBSET Positive
PowBad == {x, 3} \in SUBSET (Positive \ {3})
ChooseOk == (CHOOSE y \in Positive: y = x) = x
FilterBad == {y \in Positive: y < 3} = {1, 2}
\* All elements of a finite set without those of an infinite one
WholeOk == s \ (Int \ Nat) = {i \in s: i >= 0} /\ {5, x} \ (Nat \ {5}) = {5} /\ (Nat \ {1}) \intersect {0, 1, 2} = {0, 2}
MinusOk == s \ (Nat \ {-1, 0}) = s \ {1}
AgainOk == Cardinality({1, 2} \ (Nat \ {CHOOSE y \in {1, 2, x}: y > 0})) = 1
WholeBad == s \ (Int \ Nat) = s
\* f["w"] can be any value, but nothing that is negative is in Nat.
VagueOk == r.a \notin Nat \ {f["w"]}
VagueBad == x \in Nat \ {f["w"]}
\* A name for a set that cannot be listed, with a condition about sets
NamedOk == LET T == {y \in Nat: {y} \subseteq s} IN (1 \in T) = (1 \in s)
NamedBad == LET T == {y \in Nat: {y} \subseteq s} IN 1 \in T
====
