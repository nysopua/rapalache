---- MODULE TemporalConst ----
\* Which elements the set of a quantifier has depends on a constant.
EXTENDS Integers
CONSTANT
    \* @type: Int;
    N
VARIABLE
    \* @type: Int;
    x

CInit == N \in {1, 2}
Init == x = 1
\* 1, 2, 1, 2, ...
Next == x' = 3 - x

Each == \A i \in {j \in 0..2: j >= N}: []<>(x = i)
NotEach == \A i \in {j \in 0..2: j < N}: []<>(x = i)
Some == \E i \in {j \in 0..2: j >= N}: []<>(x = i)
NotSome == \E i \in {j \in 0..2: j < N - 1}: []<>(x = i)
\* The same without quantifiers, for Apalache
EachToo == \/ N = 1 /\ []<>(x = 1) /\ []<>(x = 2)
           \/ N = 2 /\ []<>(x = 2)
NotEachToo == \/ N = 1 /\ []<>(x = 0)
              \/ N = 2 /\ []<>(x = 0) /\ []<>(x = 1)
SomeToo == \/ N = 1 /\ ([]<>(x = 1) \/ []<>(x = 2))
           \/ N = 2 /\ []<>(x = 2)
NotSomeToo == N = 2 /\ []<>(x = 0)
====
