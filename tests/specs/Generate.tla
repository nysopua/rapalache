---- MODULE Generate ----
(* Gen(n) is any value of its type. In sets, functions and sequences, there are up to n elements. *)
EXTENDS Integers, Sequences, FiniteSets, Apalache, Variants

CONSTANT
    \* @type: Int;
    N
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Int -> Set(Str);
    f,
    \* @type: Seq(Bool);
    q,
    \* @type: Num(Int) | Word(Str);
    v

CInit == N = Gen(1) /\ N > 3

Init == x = Gen(1) /\ s = Gen(3) /\ f = Gen(2) /\ q = Gen(2) /\ v = Gen(1)
Next == UNCHANGED <<x, s, f, q, v>>

\* The bound
SetOk == Cardinality(s) <= 3
SetBad == Cardinality(s) < 3
FunOk == Cardinality(DOMAIN f) <= 2 /\ \A i \in DOMAIN f: Cardinality(f[i]) <= 2
\* A key has one value.
KeyOk == \A i \in DOMAIN f: Cardinality({ f[j]: j \in DOMAIN f \ (DOMAIN f \ {i}) }) = 1
FunBad == ~(Cardinality(DOMAIN f) = 2 /\ \A i \in DOMAIN f: Cardinality(f[i]) = 2)
EmptyBad == s /= {} \/ DOMAIN f /= {} \/ q /= <<>>
SeqOk == Len(q) \in 0..2
SeqBad == q /= <<TRUE, FALSE>>
TagOk == VariantTag(v) = "Num" \/ VariantTag(v) = "Word"
TagBad == VariantTag(v) = "Num" => VariantGetUnsafe("Num", v) /= 5
IntBad == x /= -12345
StrBad == \A i \in DOMAIN f: "a" \notin f[i]
ConstOk == N > 3
ConstBad == N /= 77

\* Each place has a value of its own, but a name has one.
OneInit == /\ LET \* @type: () => Int;
                  y == Gen(1) IN x = y /\ s = { y, y }
           /\ \E a \in { Gen(1) }: \E b \in { Gen(1) }: f = [i \in {1, 2} |-> IF i = 1 THEN a ELSE b]
           /\ \E b \in { Gen(1) }: q = <<b, b>>
           /\ v = Gen(1)
NameOk == s = { x } /\ q[1] = q[2]
PlaceBad == f[1] = f[2]
NextTwice == /\ \E b \in { Gen(1) }: b /\ ~b
             /\ UNCHANGED <<x, s, f, q, v>>
\* The two subsets are of the same set.
SubInit == /\ LET \* @type: () => Set(Int);
                  T == Gen(2) IN
                LET S == SUBSET T IN \E a \in S: \E b \in S: s = a /\ x = Cardinality(a \union b)
           /\ f = [i \in {1} |-> {}] /\ q = <<>> /\ v = Variant("Num", 1)
SubOk == x <= 2
SubBad == x < 2
ExistsOk == \E b \in { Gen(1) }: b \/ ~b
\* An invariant has to hold for each value.
AnyBad == \E g \in { Gen(1) }: g /= 3
IfBad == IF x = 0 THEN \E g \in { Gen(1) }: g /= 3 ELSE TRUE
IfOk == IF x = 0 THEN x = 0 ELSE \E g \in { Gen(1) }: g /= x \/ x /= 0

NextAct == /\ x' = Gen(1) /\ x' > x
           /\ \E T \in { Gen(2) }: s' = T \union {x'}
           /\ UNCHANGED <<f, q, v>>
StepOk == x' > x /\ x' \in s' /\ Cardinality(s') <= 3
StepBad == x' /= x + 7

AlwaysOne == [](\E g \in { Gen(1) }: g = 1)
Ind == x \in Int /\ x = Gen(1)
====
