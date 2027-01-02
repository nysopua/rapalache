---- MODULE Same ----
\* The same expression has the same value each time, also where TLA+ leaves a choice open
EXTENDS Integers, Apalache

VARIABLE
    \* @type: Int;
    x

Init == x \in 1..2
Next == x' = 3 - x

\* @type: Int => Int -> Int;
Pairs(y) == SetAsFun({<<y, 1>>, <<y, 2>>})

SameFunction == Pairs(x)[x] = Pairs(x)[x]
SameInDomain == Pairs(x)[x] \in {1, 2}
====
