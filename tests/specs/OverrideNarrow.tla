---- MODULE OverrideNarrow ----
(* OVERRIDE_F has a narrower type than F, which is used at another one. *)
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
\* @type: (a) => Bool;
F(i) == i = i
\* @type: (Int) => Bool;
OVERRIDE_F(i) == i = 1
Ok == ~F("a")
All(s) == \A i \in s: F(i)
AllBad == All({"a"})
====
