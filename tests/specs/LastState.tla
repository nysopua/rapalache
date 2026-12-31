---- MODULE LastState ----
\* Conditions about a step, in a state that has none after it. The results are in expected.txt.
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x

Init == x = 3
\* Never possible
Next == x < 3 /\ x' = x + 1
Loop == x' = x

CaseOther == CASE x < 3 -> x' > x [] OTHER -> FALSE
CaseOtherOk == CASE x < 3 -> FALSE [] OTHER -> x' > x
Case == CASE x < 3 -> x' > x [] x > 3 -> TRUE
\* Whatever the condition is, both branches are wrong.
IfStep == IF x' > x THEN x < 3 ELSE x > 3
IfStepOk == IF x' > x THEN x < 3 ELSE x = 3
IfTemporal == IF x' > x THEN [](x < 3) ELSE [](x > 3)
\* Wrong in the last state, but this is not shown: the result must be "unsupported" and never "no error".
SomeIn == \E i \in 1..x': x > 3
AllIn == \A i \in {x', 3}: i /= x
Both == x' > x /\ x' < x
\* These read the next state in the same places, and some next state agrees with them.
SomeInOk == \E i \in {x'}: i > x
AllInOk == \A i \in {x', 4}: i /= x
BetweenOk == x' >= x /\ x' <= x + 1
InsideOk == (IF x = 3 THEN x' ELSE 0) > x
ArmsSame == ~(CASE x' > x -> TRUE [] OTHER -> x = 3)
Inside == (IF x < 3 THEN x' ELSE 0) > x
\* Both branches are the same, so it does not matter what CHOOSE takes.
Choose == IF (CHOOSE c \in 1..2: TRUE) = 1 THEN x' = x ELSE x' = x
ChooseTemporal == IF (CHOOSE c \in 1..2: TRUE) = 1 THEN [](x < 4) ELSE [](x < 4)
====
