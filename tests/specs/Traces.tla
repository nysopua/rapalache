---- MODULE Traces ----
(* Trace invariants: conditions about all states so far *)
EXTENDS Integers, Sequences, FiniteSets, Apalache
VARIABLES
    \* @typeAlias: state = { x: Int, s: Set(Int), f: Int -> Bool };
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Int -> Bool;
    f
Init == x = 0 /\ s = {} /\ f = [i \in 0..3 |-> FALSE]
Next == \/ /\ x < 3
           /\ x' = x + 1
           /\ s' = s \union {x}
           /\ f' = [f EXCEPT ![x] = TRUE]
        \/ /\ x > 0
           /\ x' = x - 1
           /\ UNCHANGED <<s, f>>
        \/ UNCHANGED <<x, s, f>>
Stop == x < 2 /\ x' = x + 1 /\ UNCHANGED <<s, f>>

\* @type: Seq($state) => Bool;
FirstOk(h) == h[1].x = 0 /\ h[1].s = {} /\ Len(h) >= 1
\* @type: Seq($state) => Bool;
LenOk(h) == Len(h) <= 4
\* @type: Seq($state) => Bool;
LenBad(h) == Len(h) <= 3
\* @type: Seq($state) => Bool;
StepOk(h) == \A i \in DOMAIN h: i > 1 => h[i].x - h[i - 1].x \in (-1)..1
\* @type: Seq($state) => Bool;
StepBad(h) == \A i \in DOMAIN h: i > 1 => h[i].x /= h[i - 1].x
\* It needs a return to an earlier state.
\* @type: Seq($state) => Bool;
BackBad(h) == \A i, j \in DOMAIN h: i < j /\ h[i].x = h[j].x => h[i + 1].x = h[i].x
\* @type: Seq($state) => Bool;
SeenOk(h) == h[Len(h)].s \subseteq { h[i].x: i \in DOMAIN h }
\* @type: Seq($state) => Bool;
SeenBad(h) == { h[i].x: i \in DOMAIN h } \subseteq h[Len(h)].s \union { h[Len(h)].x }
\* @type: Seq($state) => Bool;
SubSeqOk(h) == LET t == Tail(h) IN Len(t) = Len(h) - 1 /\ (Len(t) > 0 => t[Len(t)].x = h[Len(h)].x)
\* @type: (Int, $state) => Int;
Sum(a, b) == a + b.x
\* @type: Seq($state) => Bool;
SumOk(h) == ApaFoldSeqLeft(Sum, 0, h) <= 6
\* @type: Seq($state) => Bool;
SumBad(h) == ApaFoldSeqLeft(Sum, 0, h) < 6
\* @type: Seq($state) => Bool;
MapOk(h) == \E i \in DOMAIN h: h[i].f[0] = h[Len(h)].f[1]
\* The step does not change the variables, but the history gets longer.
\* @type: Seq($state) => Bool;
StillBad(h) == Len(h) > 2 => h[1] /= h[3]
\* Nothing says what h[5] is.
\* @type: Seq($state) => Bool;
OutsideBad(h) == h[5].x = 0
\* @type: Seq($state) => Bool;
GenBad(h) == \E g \in { Gen(1) }: h[Len(h)].x /= g

\* Not trace invariants
\* @type: Seq($state) => Bool;
Variable(h) == h[1].x = x
\* @type: Seq({ x: Int }) => Bool;
Part(h) == h[1].x = 0
\* @type: Seq({ x: Str, s: Set(Int), f: Int -> Bool }) => Bool;
WrongType(h) == h[1].x = "0"
\* @type: Int => Bool;
NoSeq(h) == h = 0
\* @type: (Seq($state), Int) => Bool;
Two(h, i) == h[i].x = 0
Ind == x \in 0..3 /\ s \in SUBSET (0..2) /\ f \in [0..3 -> BOOLEAN]
====
