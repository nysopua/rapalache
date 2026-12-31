------------------------------- MODULE Cases -------------------------------
\* Each case of --cinit gives other values to the constants, and a definition that uses them has another value in each.
EXTENDS Integers
CONSTANTS
  \* @type: Int;
  N,
  \* @type: Int;
  M
VARIABLE
  \* @type: Int;
  x
Plus == N + 1
CInit == (N = 1 \/ N = 2) /\ M = Plus
Init == x = M
Next == UNCHANGED x
Bad == x /= 3
Ok == M = N + 1
=============================================================================
