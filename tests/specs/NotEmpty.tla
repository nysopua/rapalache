------------------------------ MODULE NotEmpty ------------------------------
\* None of these sets is empty, and the pairs make a function. So each step is possible.
EXTENDS Integers, Apalache
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Go == x' = x + 1
\* @type: () => Set(Set(Bool));
Sets == IF x < 9 THEN SUBSET {TRUE} ELSE {{FALSE}}
Powerset == \E s \in Sets: Go
\* @type: () => Set(Int -> Int);
Functions == IF x < 9 THEN [{2} -> {2}] ELSE {[y \in {4} |-> 0]}
FunctionSet == \E f \in Functions: Go
\* The function without arguments
EmptyFunction == LET S == {y \in {x}: y < 0} IN \E f \in [S -> S]: Go
\* The same pair twice
\* @type: () => Str -> Int;
F == SetAsFun({<<"u", 5>> : z \in {1, 2}})
SamePair == F["u"] = 5 /\ Go
Small == x < 2
=============================================================================
