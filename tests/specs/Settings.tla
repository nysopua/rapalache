---- MODULE Settings ----
(* What the configuration files of TLC can say *)
EXTENDS Integers
CONSTANTS
    \* @type: Int;
    N,
    \* @type: Set(PROC);
    Procs,
    \* @type: Set(Str);
    Names,
    \* @type: Str;
    Name,
    \* @type: Bool;
    On
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(PROC);
    done
vars == <<x, done>>
Limit == 3
Small == 1
Three == N + 1
Self == Limit + 1
\* @type: Int => Int;
Inc(a) == a + 1
CInit == N \in 1..2 /\ Procs = { "p1_OF_PROC", "p2_OF_PROC" } /\ Names = { "a", "b" } /\ Name = "a" /\ On = TRUE
Any == N \in 1..3
Init == x = 0 /\ done = {}
Next == \/ x < Limit /\ x' = x + 1 /\ UNCHANGED done
        \/ On /\ \E p \in Procs \ done: done' = done \union {p} /\ UNCHANGED x
Init2 == x = 5 /\ done = {}
Stay == UNCHANGED vars
Spec == Init /\ [][Next]_vars
Fair == [][Next]_vars /\ (WF_vars(Next) /\ Init) /\ SF_vars(Stay)
Long == x = 0 /\ done = {} /\ [][Next]_vars
\* @type: Int => Bool;
WithParameter(i) == Init /\ [][Next]_vars
Other == Init /\ [][Next]_x

Ind == x \in 0..4 /\ done \in SUBSET Procs
Below == x < 5
BelowN == x <= N
BelowLimit == x <= 3
BelowSmall == x <= 1
NoneDone == done = {}
NotAll == done /= Procs
TwoProcs == \E p, q \in Procs: p /= q
NamesOk == Name \in Names
Model == Name /= "a"
SameName == Name = "a"
NIsTwo == N = 2
Reach == <>(x = 3)
AlwaysBelow == [](x < 5)
====
