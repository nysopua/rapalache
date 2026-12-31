---- MODULE Observe ----
\* Observations with --observation. TLA+ does not specify the values in those that end with Open.
EXTENDS Integers, Sequences, Apalache
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int -> Int;
  f,
  \* @type: Seq(Int);
  q
Init == x = 0 /\ f = [i \in {1} |-> 1] /\ q = <<>>
Next == x' = x + 1 /\ UNCHANGED <<f, q>>
\* f[9] can be 7, but nothing says so.
NextOpen == x' = f[9] /\ UNCHANGED <<f, q>>
\* A deadlock after one step
NextOnce == x < 1 /\ x' = x + 1 /\ UNCHANGED <<f, q>>

NextOverlap ==
  /\ CASE x = 0 -> x' = 1
       [] x < 1 -> x' = 2
       [] x > 0 -> x' = x
  /\ UNCHANGED <<f, q>>
NextApart ==
  /\ CASE x = 0 -> x' = 2
       [] x > 0 -> x' = x
  /\ UNCHANGED <<f, q>>

Two == x = 2
Five == x = 5
Seven == x = 7
Inside == x \in DOMAIN f /\ f[x] = 1
Never == x \in DOMAIN f /\ f[x] = 2
One == (CHOOSE i \in {1, 2}: i > x) = 2
AppOpen == f[x + 5] = 7
\* Equal arguments give equal values, so no state satisfies this. rapalache cannot tell.
TwiceOpen == \E i \in {4, 5}: i = x + 5 /\ f[x + 5] /= f[i]
HeadOpen == Head(q) = 5
ChooseOpen == (CHOOSE i \in {1, 2, x + 1}: TRUE) = 2
EmptyOpen == (CHOOSE i \in {1, 2}: i > x + 2) = 7
DivOpen == 7 \div (x - x) = 3
PairOpen == SetAsFun({<<x, 1>>, <<x, 2>>})[x] = 2
CaseOpen == (CASE x < 0 -> 1 [] x < -1 -> 2) = 2
CaseBoolOpen == ~(CASE x < 0 -> TRUE [] x < -1 -> TRUE)
OverlapOpen == (CASE x >= 0 -> 1 [] x < 5 -> 2) = 1
OverlapBoolOpen == CASE x >= 0 -> FALSE [] x < 5 -> TRUE
Apart == (CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 3) = 2
TailOpen == Tail(q) = <<>>
CutOpen == SubSeq(q, 1, 2) = <<>>
\* It is certain after two steps, and before only for some values.
Later == x = 2 \/ f[x + 5] = 7
Next1 == x' = 1
====
