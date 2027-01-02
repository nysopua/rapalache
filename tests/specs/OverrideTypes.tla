---- MODULE OverrideTypes ----
EXTENDS Integers
CONSTANT
    \* @type: Int;
    N
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
Ok == x = 0
OVERRIDE_N == "a"
====
