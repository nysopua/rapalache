---- MODULE Override ----
(* As in Apalache, OVERRIDE_N takes the place of N, for constants and for definitions. *)
EXTENDS Integers
CONSTANTS
    \* @type: Int;
    Limit,
    \* @type: Set(Str);
    Names,
    \* @type: Int;
    Free
VARIABLES
    \* @type: Int;
    x,
    \* @type: Str;
    who
Base == 2
Three == 3
Step == 1
\* @type: (Int, Int) => Int;
Add(i, j) == i + j
Uses == Step * 10
CInit == Free \in 3..4
Wrong == Limit = 2 /\ Free = 3
ASSUME Limit > 0
Init == x = 0 /\ who \in Names
Next == x < Limit /\ x' = Add(x, Step) /\ who' \in Names
OVERRIDE_Limit == Base * 3
OVERRIDE_Names == {"a", "b"}
OVERRIDE_Step == 2
\* @type: (Int, Int) => Int;
OVERRIDE_Add(a, b) == b + a + 1
OVERRIDE_Nothing == 3
LimitOk == Limit = 6
StepBad == x /= 3
StepOk == x /= 2
UsesOk == Uses = 20
NamesOk == who /= "c"
NamesBad == who /= "b"
FreeOk == Free < 5
FreeBad == Free < 4
====
