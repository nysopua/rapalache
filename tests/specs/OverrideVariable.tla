---- MODULE OverrideVariable ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
Ok == x = 0
OVERRIDE_x == 3
====
