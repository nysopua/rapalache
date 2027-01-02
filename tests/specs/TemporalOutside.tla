---- MODULE TemporalOutside ----
\* Temporal properties, and values that TLA+ does not specify
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x

Sets == [i \in {0} |-> {1}]
Ints == [i \in {0} |-> 1]
Init == x = 0
\* 0, 1, 0, 1, ...
Next == x' = (x + 1) % 2
\* x never becomes 5, because 1 is in a range that goes further than 1000. But rapalache does not have all of this range.
Range == IF Ints[5] > 1000 /\ 1..Ints[5] = {} THEN x' = 5 ELSE x' = 0

\* Only for some values of Ints[5], the execution comes back.
Maybe == x' = IF Ints[5] > 3 THEN x ELSE x + 1
\* These do not matter. Each of them gives 0, 1, 0, 1, ...
Anyway == x' = 1 - x /\ (Ints[5] > 3 \/ x < 2)
Arms == x' = CASE x = 0 -> 1 [] x < 5 -> 0
Leader == CHOOSE i \in {1, 2}: TRUE
Turn == x' = IF x = Leader THEN 0 ELSE Leader

Low == []<>(x < 9)
Again == []<>(x = 0)
Never == []<>(x = 7)
Not5 == [](x /= 5)
\* If Sets[5] has four elements, this is wrong.
Four == \A i \in Sets[5]: \A j \in Sets[5]: \A k \in Sets[5]: \A l \in Sets[5]:
    (i < j /\ j < k /\ k < l) => [](x = 9)
Nested == LET y == x + 1 IN LET z == y + 1 IN [](z < 3)
====
