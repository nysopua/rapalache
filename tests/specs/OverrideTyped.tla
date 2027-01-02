---- MODULE OverrideTyped ----
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
S == {1}
OVERRIDE_S == {"a"}
Ok == S /= {}
====
