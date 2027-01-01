---- MODULE GenerateInside ----
(* Without a name, Apalache makes several values of one Gen, or takes two for the same. It depends on the text around them. *)
EXTENDS Integers, FiniteSets, Apalache
VARIABLE
    \* @type: Int;
    x

\* @type: () => Int;
G == Gen(1)
\* @type: () => Set(Int);
S == Gen(2)
\* @type: (Int) => Bool;
Eq(i) == i = i /\ i - 1 < i
\* @type: (Int) => Bool;
Put(i) == x = i /\ i /= 0

Init == x = 0
Keep == x' = x

Argument == Put(G)
BoolLet == LET b == G = 1 IN b \/ ~b
BoolLetOnce == LET b == G = 1 IN ~b
BoolLetExists == LET b == \E g \in { Gen(1) }: g = 1 IN b \/ ~b

\* Compared as text
NextSelf == G /= G /\ x' = x
NextMinus == G - G /= 0 /\ x' = x
NextUnion == S \union S = 1..3 /\ x' = x
NextUnchanged == ~(UNCHANGED G) /\ x' = x

\* Copied
InRange == ~(G \in 2..1)
MapTwice == ~(\E z \in { G: i \in {1} }: z = 1 /\ z = 2)
Intersect == ~(Cardinality({1, 2, 3} \intersect S) = 3)
LetIntersect == LET g == S \union {} IN Cardinality({1, 2, 3} \intersect g) /= 3
LetInRange == ~((LET g == G IN g) \in 2..1)
Condition == ~(IF \E g \in { Gen(1) }: g = 1 THEN x > 0 ELSE x > 0)
Iff == (\E g \in { Gen(1) }: g = 1) <=> TRUE

\* With a name
Named == \E g \in { Gen(1) }: g = g /\ g - g = 0 /\ ~(g \in 2..1) /\ Eq(g)
NamedSet == \E T \in { Gen(2) }: Cardinality({1, 2, 3} \intersect T) <= 2
NextNamed == \E g \in { Gen(1) }: g > 0 /\ g < 0 /\ x' = x
====
