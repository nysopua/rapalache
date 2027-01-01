---- MODULE Views ----
(* Several violations, which differ in the value of a view *)
EXTENDS Integers, Sequences, Apalache, Variants
CONSTANT
    \* @type: Int;
    N
VARIABLES
    \* @typeAlias: state = { x: Int, s: Set(Int), on: Bool };
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Bool;
    on
CInit == N \in 1..2
Init == x = 0 /\ s = {} /\ on \in BOOLEAN
Next == \/ x < 3 /\ x' = x + 1 /\ s' = s \union {x} /\ UNCHANGED on
        \/ x > -2 /\ x' = x - 1 /\ UNCHANGED <<s, on>>
        \/ UNCHANGED <<x, s>> /\ on' = ~on
\* It ends after two steps.
Up == x < 2 /\ x' = x + 1 /\ UNCHANGED <<s, on>>

Small == x < 1
Nothing == FALSE
Never == x < 10
Start == on
StepUp == x' <= x
Both == x > -1 /\ Small
Small2 == x < 2
WithN == x < N
\* @type: Seq($state) => Bool;
Back(h) == \A i \in DOMAIN h: i > 1 => h[i].x >= h[i - 1].x
Later == [](x < 1)
Comes == <>(x = 1)

VInt == x
VBool == x > 0
VOne == TRUE
VStr == IF x > 0 THEN "up" ELSE IF x = 0 THEN "zero" ELSE "down"
VTup == <<x, on>>
VRec == [a |-> x, b |-> s]
VSet == s
VSets == {s, {x}}
VFun == [i \in 0..1 |-> x + i]
VPart == [i \in s |-> i = x]
VSeq == IF on THEN Append(<<>>, x) ELSE Append(Append(<<>>, x), 1)
\* @type: () => Seq(Set(Int));
VSeqs == Append(Append(<<>>, s), {x})
\* @type: () => A(Int) | B(Bool);
VVar == IF on THEN Variant("A", x) ELSE Variant("B", x > 0)
VPow == SUBSET {x}
VFunSet == [{x} -> {1, 2}]
VInf == Int
VOutside == [i \in 1..2 |-> i][x]
\* A view that the condition on the states has computed before
D == [i \in {0} |-> 5][1]
InitD == Init /\ D /= 9
InitApp == x = 0 /\ s = {} /\ on \in BOOLEAN /\ [i \in {5} |-> i][x] /= 9
VD == D
VApp == [i \in {5} |-> i][x]
VBig == x * 100000000000000000000
VN == x + N
VNext == x'
VGen == \E g \in {Gen(1)}: g = x
\* @type: Int => Int;
VParameter(i) == i
====
