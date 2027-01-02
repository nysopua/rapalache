---- MODULE Temporal ----
\* Temporal properties. The results are in expected/Temporal.txt.
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Bool;
    on

Init == x = 0 /\ on = FALSE
\* 0, 1, 2, and then 1, 2, 1, 2, ...
Next == x' = (IF x = 2 THEN 1 ELSE x + 1) /\ on' = (x = 1)
\* 0, 1, 2, 0, 1, 2, ...
Round == x' = (x + 1) % 3 /\ UNCHANGED on
\* No execution comes back to an earlier state.
Up == x' = x + 1 /\ UNCHANGED on
\* Nothing has to happen.
Lazy == x' \in {x, 2} /\ UNCHANGED on
\* Stops at 2
Stop == x < 2 /\ x' = x + 1 /\ UNCHANGED on

Again == []<>(x = 2)
NotAgain == []<>(x = 0)
Leads == x = 0 ~> x = 2
NotLeads == x = 2 ~> x = 0
Stays == <>[](x > 0)
NotStays == <>[](x = 1)
\* The state where the loop starts belongs to it.
Alternates == <>[][x' /= x]_x
StartOnce == ~<>(x = 0 /\ <>[](x < 2))
\* A violation needs a state of the loop after one that comes later.
Order == ~<>(x = 2 /\ <>(x = 1))
\* The steps after the loop has started again count as well.
Avoids == <>[](x /= 1)
IfTemporal == IF <>[](x > 1) THEN x = 1 ELSE x = 1
Same == (<>(x = 2)) <=> ([]<>(x = 2))
NotSame == (<>(x = 0)) <=> ([]<>(x = 0))
\* y is another number in each state.
Let == LET y == x + 1 IN <>(y = 3)
LetBad == LET y == x + 1 IN [](y = 1)
Each == \A i \in {1, 2}: []<>(x = i)
NotEach == \A i \in {0, 1, 2}: []<>(x = i)
Some == \E i \in {0, 5}: []<>(x = i)
Moving == \A i \in 0..x: []<>(x = i)
Reaches == <>(x = 2)
Below == [](x < 2)
\* No state after x = 2 can repair this, since 2 > 5 reads no variable.
Never5 == [](x < 2 \/ <>(2 > 5))
Both == [](x >= 0) /\ <>(x = 2)
After50 == x = 50 ~> x = 0
After3 == x = 3 ~> x = 0
Falls == <><<x' < x>>_x
NoStart == x = 0 /\ on = FALSE /\ x = 1
Step == [][x' > x]_x
\* No temporal operator: only about the first state. TLA+ does not allow this for a step.
First == x = 0
FirstBad == x = 1
FirstStep == x' = x + 1
FirstStepBox == [][x = 0 => x' = x + 1]_x
\* Refused although the first part is always enough: a part that is not supported must never look like a checked one.
CanOr == x < 9 \/ ENABLED Next
Fair == WF_x(Next) => <>(x = 2)
\* Another [A]_v inside, by a name, a definition and an argument
Named == LET B == [Next]_<<x, on>> IN [][B]_x
NamedBad == LET B == [x' > x]_x IN [][B]_<<x, on>>
NamedMust == LET B == <<x' < x>>_x IN <><<B>>_<<x, on>>
\* @type: Bool => Bool;
Box(P) == [][P]_x
Passed == Box([x' <= 2]_on)
PassedBad == Box([x' > x]_on)
\* Both branches are the same, so it does not matter what CHOOSE takes.
ChooseTemporal == IF (CHOOSE c \in 1..2: TRUE) = 1 THEN [](x < 4) ELSE [](x < 4)
====
