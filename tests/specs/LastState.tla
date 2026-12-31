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
\* Not known, because a comparison reads the next state.
Inside == (IF x < 3 THEN x' ELSE 0) > x
\* Both branches are the same, so it does not matter what CHOOSE takes.
Choose == IF (CHOOSE c \in 1..2: TRUE) = 1 THEN x' = x ELSE x' = x
ChooseTemporal == IF (CHOOSE c \in 1..2: TRUE) = 1 THEN [](x < 4) ELSE [](x < 4)
====
