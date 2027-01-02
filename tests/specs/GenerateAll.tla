---- MODULE GenerateAll ----
(* `\A x \in { Gen(n) }: P` is what Apalache suggests for a test of a property. It is the same as with \E, since the set has one element. *)
EXTENDS Integers, FiniteSets, Apalache
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x + 1
\* @type: (Int) => Int;
Abs(i) == IF i < 0 THEN -i ELSE i
AbsOk == \A g \in { Gen(1) }: Abs(g) >= 0 /\ Abs(g) >= g
AbsBad == \A g \in { Gen(1) }: Abs(g) > 0
OneOk == \A g \in { Gen(1) }: g = g /\ g - g = 0 /\ ~(g \in 2..1)
TwoOk == \A g \in { Gen(1) }: \A h \in { Gen(1) }: g > h => g - h > 0
TwoBad == \A g \in { Gen(1) }: \A h \in { Gen(1) }: g + 0 = h
SetOk == \A T \in { Gen(3) }: Cardinality(T \union {1}) <= 4 /\ T \subseteq Int
SetBad == \A T \in { Gen(3) }: T \subseteq Int => Cardinality(T) < 3
InnerOk == \A g \in { Gen(1) }: (g \in 1..3) => \E i \in 1..3: i = g
InnerBad == \A i \in 1..3: \A g \in { Gen(1) }: g /= i + x
MixedBad == \A g \in { Gen(1) }: \E h \in { Gen(1) }: h = g + 1
NotOk == ~(\A g \in { Gen(1) }: g \in {x} /\ g > x)
NotBad == ~(\A g \in { Gen(1) }: g \in {x})
StepAll == \A g \in { Gen(1) }: g > 3 /\ g < 6 /\ x' = g
====
