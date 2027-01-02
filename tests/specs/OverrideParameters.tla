---- MODULE OverrideParameters ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
Ok == x = 0
\* @type: (Int) => Int;
F(i) == i
\* @type: (Int, Int) => Int;
OVERRIDE_F(i, j) == i
====
