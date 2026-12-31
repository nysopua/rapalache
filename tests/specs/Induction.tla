---- MODULE Induction ----
\* For --inductive-invariant. x and y grow without a limit, so no number of steps reaches all states.
EXTENDS Integers

VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y

Init == x = 0 /\ y = 0
Next == x' = x + 1 /\ y' = y + 2

Ind == x \in Nat /\ y = 2 * x
\* It holds in all states that Init and Next reach, but a step from x = -1 and y = 5 breaks it.
Loose == x \in Int /\ y \in Int /\ (x >= 0 => y >= x)
\* True at the start, and it does not say enough for Inv.
Types == x \in Int /\ y \in Int
\* The first four states satisfy it, and the fifth does not.
Four == x \in 0..3 /\ y = 2 * x
Later == x \in Nat /\ y = 2 * x /\ x > 0
\* It does not say which values x can have.
Relation == y = 2 * x
Primed == x \in Nat /\ y = 2 * x /\ x' = x + 1

Inv == y >= x
\* Action invariants. The first step breaks Far.
Grows == x' > x /\ y' >= 2
Far == y' > 2

\* No state that satisfies Ind has a next one.
Stuck == x < 0 /\ x' = x /\ y' = y
\* The set has at most one element, whatever TLA+ takes for the function outside of its domain. So x stays the same.
Same == LET S == {i \in 1..3: i = [j \in {1} |-> j][2]} IN \E a, b \in S: x' = x + a - b /\ y' = y
Zero == x = 0
\* No state at all
Never == x \in {} /\ y = 0
====
