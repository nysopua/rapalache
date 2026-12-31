-------------------------------- MODULE Maps --------------------------------
\* Functions whose arguments and domains depend on the state.
EXTENDS Integers, Sequences, FiniteSets, Apalache, Variants

VARIABLES
    \* @type: Int -> Int;
    f,
    \* @type: Seq(Int);
    s,
    \* @type: Int;
    k,
    \* @type: Set(Int);
    d

vars == <<f, s, k, d>>

Init ==
    /\ d \in SUBSET (1..3)
    /\ k \in 1..3
    /\ f = [x \in d |-> 0]
    /\ s = <<>>

Set1 == k \in DOMAIN f /\ f' = [f EXCEPT ![k] = 5] /\ s' = Append(s, k)
Cut == Len(s) > 0 /\ f' = [x \in d \ {Head(s)} |-> x] /\ s' = Tail(s)
Move == f' = f /\ s' = s

Next == /\ (Set1 \/ Cut \/ Move)
        /\ k' \in 1..3
        /\ d' = IF k = 2 THEN d ELSE d \union {k}

\* Only the value of one argument changes.
OneStep == \A x \in DOMAIN f: x \in DOMAIN f' => (f'[x] /= f[x] => (x = k \/ Len(s') < Len(s)))
OneBad == \A x \in DOMAIN f: x \in DOMAIN f' => f'[x] = f[x]

\* The domain is never larger than the possible one.
DomOk == DOMAIN f \subseteq d
DomBad == DOMAIN f = d
AllFive == Cardinality({x \in DOMAIN f: f[x] = 5}) < 2

\* If one function is chosen, its domain comes with it.
G == IF k = 1 THEN f ELSE [x \in d \ {3} |-> 7]
MergeOk == DOMAIN G \subseteq d /\ (k /= 1 => 3 \notin DOMAIN G)
MergeBad == 3 \in d => 3 \in DOMAIN G

\* A function from a set of functions has values of the right set, for all arguments that are there.
ChooseOk == \A g \in [d -> {1, k}]: \A x \in d: g[x] \in {1, k}
ChooseSome == \A g \in [d -> {y \in 1..3: y >= k}]: \A x \in d: g[x] >= k
ChooseBad == \E g \in [d -> {2, k}]: \A x \in d: g[x] = 1

SeqOk == \A i \in DOMAIN s: s[i] \in 1..3
SeqBad == Len(s) < 2 \/ s[1] = s[2]
SliceOk == Len(SubSeq(s, 2, 3)) <= Len(s) /\ SubSeq(s, 3, 2) = <<>> /\ SubSeq(s, k + 1, k) = <<>>
AppendOk == LET t == Append(s, k + 5) IN Len(t) = Len(s) + 1 /\ t[Len(s) + 1] = k + 5
CatOk == LET t == s \o <<k>> \o s IN Len(t) = 2 * Len(s) + 1 /\ t[Len(s) + 1] = k /\ (Len(s) > 0 => t[Len(t)] = s[Len(s)])
\* @type: (Int, Int) => Int;
Plus(a, b) == a + b
SumOk == ApaFoldSeqLeft(Plus, 0, s) <= 3 * Len(s) /\ ApaFoldSet(Plus, 0, {k, 1, 1}) = IF k = 1 THEN 1 ELSE k + 1

\* @type: Int => A(Int) | B(Bool);
Var(x) == IF x = 1 THEN Variant("A", x) ELSE Variant("B", x = 2)
VarOk == /\ (Var(k) = Var(1)) = (k = 1)
         /\ VariantFilter("A", {Var(k), Var(2)}) = IF k = 1 THEN {1} ELSE {}
VarBad == VariantGetOrElse("B", Var(k), TRUE)
=============================================================================
