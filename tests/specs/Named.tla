---- MODULE Named ----
(* A set gives the same answers where it is written, with a name, as an argument, and as the value of a variable. *)
EXTENDS Integers, Sequences, FiniteSets
VARIABLES
    \* @type: Int;
    x,
    \* @type: Set(Int);
    s,
    \* @type: Seq(Int);
    q,
    \* @type: Int -> Int;
    f
Init == x = 1 /\ s = {-1, 2} /\ q = <<1, 2>> /\ f = [i \in {1, 2} |-> i]
Next == x' = x + 1 /\ s' = {i + 1: i \in s} /\ q' = Append(q, x - 2) /\ UNCHANGED f
\* A choice from a set with a name
Take ==
    LET S == {i \in Int: i > x} IN LET T == {2 * i: i \in S} IN
    \E i \in S \ {3}: \E j \in T: x' = i + j /\ UNCHANGED <<s, q, f>>
TakeOf(S) == \E i \in S: x' = i
TakeArg == TakeOf((Nat \ {0, 1}) \union {-5}) /\ UNCHANGED <<s, q, f>>
TakeIf == TakeOf(IF x > 1 THEN Nat ELSE {i \in Int: i < 0}) /\ UNCHANGED <<s, q, f>>
Set == [a: Nat \ {x}, b: {7}]
TakeRecord == \E r \in Set: x' = r.a + r.b /\ UNCHANGED <<s, q, f>>
TakeUnion == TakeOf(UNION {{10}, {i \in Nat: i > 20}, {}}) /\ UNCHANGED <<s, q, f>>

\* @type: (Int, Set(Int)) => Bool;
In(a, S) == a \in S
\* @type: (Seq(Int), Set(Seq(Int))) => Bool;
InSeq(a, S) == a \in S
\* @type: (Set(Int), Set(Int)) => Bool;
Within(S, T) == S \subseteq T

ArgOk == In(x, Nat \ {0}) /\ In(x, {i \in Int: i >= 1})
ArgBad == In(x, Nat \ {2})
WhereOk == LET S == {i \in Int: i > 0} IN x \in S /\ x + 1 \in S /\ 0 \notin S
WhereBad == LET S == {i \in Int: i > 0} IN \A y \in s: y \in S
WhereBad2 == LET S == {i \in Int: i > 0} IN x \in S /\ x - 2 \notin S
SeqOk == InSeq(q, Seq(Int)) /\ LET S == Seq(Int) IN q \in S
SeqBad == InSeq(q, Seq(Nat))
SeqBad2 == LET S == Seq(Nat \ {0}) IN q \in S
RecOk == LET S == [a: Nat, b: BOOLEAN] IN [a |-> x, b |-> TRUE] \in S
RecBad == LET S == [a: Nat \ {3}, b: BOOLEAN] IN [a |-> x, b |-> TRUE] \in S
TupOk == LET S == Nat \X {x} IN <<x, x>> \in S
TupBad == LET S == (Nat \ {3}) \X Int IN <<x, x>> \in S
IfOk == x \in (IF x > 1 THEN Int ELSE Nat)
IfBad == x - 1 \in (IF x > 1 THEN Nat \ {0} ELSE Nat \ {1, 0})
GuardOk == x \notin (IF x > 5 THEN {i \in Int: i <= 5} ELSE {i \in Int: i > 5})
GuardBad == x \in (IF x > 5 THEN {i \in Int: i > 6} ELSE {i \in Int: i <= 5})
UnionOk == x \in UNION {{1}, Int \ {1}}
UnionBad == x \in UNION {{1}, Int \ {1, 2}}
Union2Bad == LET S == {1} \union {i \in Int: i > 2} IN x \in S
FiniteOk == ~IsFiniteSet(Int) /\ ~IsFiniteSet(Nat \ {x}) /\ IsFiniteSet(s) /\ IsFiniteSet(SUBSET (1..30)) /\ IsFiniteSet({x} \intersect Nat)
FiniteBad == IsFiniteSet(Nat) \/ x < 2
WithinOk == Within(Nat, Int) /\ Within(Nat \ {2}, Nat) /\ ~Within(Int, Nat) /\ Within({x}, Nat)
WithinBad == Within(s, Nat)
WithinBad2 == Within({x}, Nat \ {2})
EqualOk == Nat /= Int /\ Nat \ {1} /= s /\ Int \in {Int, Nat}
EqualBad == LET S == Nat \ {x} IN Nat \ {2} /= s /\ x + 1 \in S /\ x - 1 \in S \ {1}
FunOk == SUBSET s \subseteq SUBSET Int /\ [{1, 2} -> {1}] \subseteq [{1, 2} -> Nat]
FunBad == [{1, 2} -> {x}] \subseteq [{1, 2} -> Nat \ {2}]
FunEmptyOk == [{i \in {1}: i > x} -> {x}] \subseteq [{i \in {1}: i > x} -> Nat \ {2}]
FunEmptyOk2 == LET D == {i \in {1}: i > x} IN [D -> {x}] \subseteq [D -> Nat \ {2}]
PowBad == s \in SUBSET (Nat \union {-1}) /\ s \in SUBSET (Int \ {3})
PowOk == LET S == SUBSET (-1..30) IN s \in S
BigOk == LET S == (0..9000) \X (0..9000) IN <<x, x>> \in S
BigBad == LET S == (0..9000) \X (3..9000) IN <<x, x>> \in S \/ x < 2
\* The CHOOSE has one value, so S is one set. But each place could compute it again.
OnceOk == LET S == {i \in {1, 2}: i = CHOOSE j \in {1, 2}: j > 0} IN Cardinality(S) = 1
OnceOk2 == LET S == {i \in {1, 2}: i = CHOOSE j \in {1, 2}: j > 0} IN \A i \in S: \A j \in S: i = j
StepOk == LET S == {i \in Int: \E j \in s: i = j + 3} IN 2 - x \notin S \/ x = 0
StepBad == LET S == {i \in Int: \E j \in s: i = j + 3} IN x + 1 \notin S
NestedBad == LET S == <<{i \in Int: i > x}, x>> IN S[2] + 1 \in S[1] /\ 2 \in S[1]
OnceNested == LET S == <<{i \in Int: i = CHOOSE j \in {1, 2}: j > 0}, 1>> IN ~(1 \in S[1] /\ 2 \in S[1])
OnceInfinite == LET S == {i \in Int: i = CHOOSE j \in {1, 2}: j > 0} IN ~(1 \in S /\ 2 \in S)
\* f[3] is any number, but it does not matter for a negative number.
VagueOk == -x \notin Nat \ {f[3]}
VagueBad == LET S == Nat \ {f[3]} IN x \in S
====
