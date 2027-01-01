---- MODULE Hard ----
EXTENDS Integers
VARIABLES
  \* @type: Int;
  x,
  \* @type: Int;
  y,
  \* @type: Int;
  z
Init == /\ x \in Int /\ y \in Int /\ z \in Int
        /\ x*x*x + y*y*y + z*z*z = 42
Next == x' = x /\ y' = y /\ z' = z
Inv == FALSE
Init1 == x = 0 /\ y = 0 /\ z = 0
Init2 == Init \/ Init1
====
