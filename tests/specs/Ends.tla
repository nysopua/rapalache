---- MODULE Ends ----
\* Executions that stop while others go on. The results are in expected/Ends.txt.
EXTENDS Integers
VARIABLES
    \* @type: Int;
    x,
    \* @type: Int;
    n

\* Stops at once from x = 0. From x = 5, one step leads to 6, which is the end.
Init == x \in {0, 5} /\ n = 0
Next == x = 5 /\ x' = 6 /\ n' = n + 1
Only5 == x = 5 /\ n = 0
Near5 == x \in {4, 5} /\ n = 0
\* From x = 5, it goes on forever, and n makes each state new.
Count == x >= 5 /\ x' = 6 /\ n' = n + 1
\* The same with a way back
Back == x >= 5 /\ x' = 11 - x /\ UNCHANGED n
\* Possible from 5, but not from 0. This depends on a value that the step chooses, and that it reads again.
Jump == \E k \in 1..2: x' = x + k /\ x' = 7 /\ n' \in {i \in 0..9: i = x'}
JumpIn == x' \in {i \in 1..9: i = x + 2} /\ x' = 7 /\ n' = n
\* Possible from 5. From 0, there is nothing to choose.
None == n' = n + 1 /\ x' \in {i \in {7}: i = x + 2}
Second == (x = 9 /\ x' = 1 /\ n' = n) \/ (x = 5 /\ x' = 6 /\ n' = n)
\* Each value will do, so it does not matter that there are so many.
Free == x = 5 /\ x' = 6 /\ n' \in Int
Pick == x = 5 /\ x' = 6 /\ \E k \in Int: LET next == k + 1 IN n' = next
Sets == SUBSET (1..20)
PickNamed == x = 5 /\ x' = 6 /\ \E s \in Sets: n' = IF 1 \in s THEN n ELSE n + 1
\* Possible from 5. From 0, there is nothing to choose, and nothing reads the value.
PickNone == x' = 7 /\ \E k \in {i \in {7}: i = x + 2}: n' = n + 1
\* The same with sets that look as if they always had an element
PickFun == n' = n + 1 /\ \E f \in [1..2 -> 1..x]: x' = 7
PickUnion == n' = n + 1 /\ \E k \in (1..x) \cup {}: x' = 7
PickEmpty == n' = n + 1 /\ ((x = 5 /\ x' = 7) \/ (\E k \in {}: x' = 7) \/ (x = 7 /\ x' = 7))
PickRange == n' = n + 1 /\ ((x = 5 /\ x' = 7) \/ (\E k \in 1..0: x' = 7) \/ (x = 7 /\ x' = 7))
\* Too many choices to try all of them
Many == x < 6 /\ x' = 6 /\ \E i, j \in 1..300: i + j = x /\ n' = i
\* Not many choices, but much work for each
Work == x < 6 /\ x' = 6 /\ (\E i, j \in 1..100: {k \in 1..300: k * i = j + x} /= {}) /\ n' = n
Any == x = 5 /\ x' \in Int /\ x' > 5 /\ n' = n + 1
Gets6 == <>(x = 6)
Gets6OrNone == x = 5 => <>(x = 6)
Gets7 == <>(x = 7)
Moves == <>(x > 5)
====
