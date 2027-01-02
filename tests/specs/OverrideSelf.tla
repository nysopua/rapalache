---- MODULE OverrideSelf ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
Ok == x = 0
F == 1
OVERRIDE_F == F + 1
SelfOk == F = 2
====
