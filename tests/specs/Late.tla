---- MODULE Late ----
EXTENDS Integers
VARIABLE
  \* @type: Int;
  x
Init == x = 0
Next == /\ x < 6
        /\ \/ x' = x + 1
           \/ /\ \E a \in Int: \E b \in Int: \E c \in Int: a*a*a + b*b*b + c*c*c = 42
              /\ x' = x + 1
====
