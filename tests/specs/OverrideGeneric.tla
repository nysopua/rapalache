---- MODULE OverrideGeneric ----
(* OVERRIDE_N where the types have variables *)
EXTENDS Integers
VARIABLE
    \* @type: Int;
    x
Init == x = 0
Next == x' = x
S == {1}
OVERRIDE_S == {}
Single(a) == {a}
OVERRIDE_Single(b) == {b, b}
Same(s) == s
OVERRIDE_Same(s) == s \union {1}
Unused == 1
OVERRIDE_Unused == "a"
\* @type: (a) => Bool;
One(i) == i = i
\* @type: (Int) => Bool;
OVERRIDE_One(i) == i = 1
OneOk == ~One(2)
EmptyOk == S = {}
SingleOk == Single(1) = {1} /\ Single("a") = {"a"}
SingleBad == Single(1) = {2}
SameOk == Same({2}) = {1, 2}
SameBad == Same({2}) = {2}
====
