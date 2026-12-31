------------------------------ MODULE Outside ------------------------------
\* A set, a function or a sequence that TLA+ does not specify can have any number of elements. rapalache tries a few of them.
\* If it finds no violation and the result can depend on the others, it refuses the spec, and never says that there is no error.
EXTENDS Integers, Sequences, FiniteSets, Apalache, Variants
VARIABLES
  \* @type: Int;
  x,
  \* @type: Set(Int);
  s,
  \* @type: Int -> Set(Int);
  f,
  \* @type: Int -> Set(Int);
  empty,
  \* @type: Int -> (Int -> Int);
  g,
  \* @type: Int -> Seq(Int);
  q,
  \* @type: Int -> Int;
  h
\* @type: () => <<Int -> Set(Int), Int -> Set(Int), Int -> (Int -> Int), Int -> Seq(Int), Int -> Int>>;
rest == <<f, empty, g, q, h>>
\* @type: () => Seq(Set(Int));
NoSets == <<>>
\* @type: () => Seq(Int);
NoInts == <<>>

Init ==
  /\ x = 0 /\ s = {}
  /\ f = [i \in {1, 2} |-> {i}] /\ empty = [i \in {1, 2} |-> {}]
  /\ g = [i \in {1, 2} |-> [j \in {i} |-> j]]
  /\ q = [i \in {1, 2} |-> <<i>>] /\ h = [i \in {1, 2} |-> i]
\* 3 is not in the domains.
Next == x' \in 1..3 /\ UNCHANGED <<s, rest>>
Take == x' \in 1..3 /\ s' = (IF x = 0 THEN s ELSE f[x]) /\ UNCHANGED rest
TakeInside == x' \in 1..3 /\ s' = (IF x \in DOMAIN f THEN f[x] ELSE {}) /\ UNCHANGED rest
\* After x = 3, there is a step only if f[3] has four elements. It can have them, so there is no deadlock in all cases.
Stuck ==
  \/ x = 0 /\ x' = 3 /\ UNCHANGED <<s, rest>>
  \/ x = 3 /\ Cardinality(f[x]) = 4 /\ UNCHANGED <<x, s, rest>>

\* The condition on s' is false for all sets that rapalache tries, but f[3] can have five elements.
TakeBig == x' = 3 /\ s' = (IF x = 0 THEN s ELSE f[x]) /\ (x = 0 \/ Cardinality(s') = 5) /\ UNCHANGED rest
TakeBigIn == x' = 3 /\ s' \in (IF x = 0 THEN {s} ELSE {f[x]}) /\ (x = 0 \/ Cardinality(s') = 5) /\ UNCHANGED rest
TakeBigPick == x' = 3 /\ (\E c \in SUBSET (IF x = 0 THEN s ELSE f[x]): s' = c) /\ (x = 0 \/ Cardinality(s') = 5) /\ UNCHANGED rest
\* The same in the first state, where s has its value behind the parameter n
FirstBig(n) == x \in {0, 3} /\ s = (IF x = 0 THEN {} ELSE Head(NoSets)) /\ (x = 0 \/ n = 5)
InitBig ==
  /\ f = [i \in {1, 2} |-> {i}] /\ empty = [i \in {1, 2} |-> {}]
  /\ g = [i \in {1, 2} |-> [j \in {i} |-> j]]
  /\ q = [i \in {1, 2} |-> <<i>>] /\ h = [i \in {1, 2} |-> i]
  /\ FirstBig(Cardinality(s))
Stay == UNCHANGED <<x, s, rest>>
\* The condition comes after f[x], but it does not depend on it.
TakeLate == x' \in 1..3 /\ s' = (IF x = 0 THEN s ELSE f[x]) /\ (x = 0 \/ x \in DOMAIN f) /\ UNCHANGED rest
\* The condition reads s' only where s' is known.
TakeKnown == x' \in 1..3 /\ s' = (IF x = 0 THEN s ELSE f[x]) /\ (x = 0 \/ (x \in DOMAIN f /\ s' = {x})) /\ UNCHANGED rest
\* x' is known, and s' is not.
TakeOther == (\E i \in 1..3: s' = f[i] /\ x' = i) /\ x' \in DOMAIN f /\ UNCHANGED rest

\* The condition is in the action, and f[x] is only used inside of the domain.
Guarded == x' \in 1..3 /\ (x \in DOMAIN f => s' = f[x]) /\ s' \in SUBSET {1, 2} /\ UNCHANGED rest
\* Each step reads and writes f, so the possible elements of f must not double each time.
Grow == \E i \in {1, 2}, v \in {1, 2}: f' = [f EXCEPT ![i] = f[i] \union {v}] /\ x' = i /\ UNCHANGED <<s, empty, g, q, h>>

\* These functions look the same, but only the type of the second allows the tag C.
\* @type: () => (Int -> (A(Int) | B(Int)));
AB == [i \in {1, 2} |-> Variant("A", 1)]
\* @type: () => (Int -> (A(Int) | C(Int)));
AC == [i \in {1, 2} |-> Variant("A", 1)]
\* @type: () => (Int -> Set(Str));
NoNames == [i \in {1, 2} |-> {}]
\* @type: (a -> b, a) => b;
Get(m, k) == m[k]
Tagged ==
  \/ x = 0 /\ x' = 3 /\ UNCHANGED <<s, rest>>
  \/ x = 3 /\ VariantTag(AB[x]) /= "D" /\ VariantTag(AC[x]) = "C" /\ UNCHANGED <<x, s, rest>>

SetBad == x = 0 \/ 7 \notin f[x]
EmptyBad == x = 0 \/ 7 \notin empty[x]
FunBad == x = 0 \/ 7 \notin DOMAIN g[x]
SeqBad == x = 0 \/ Len(q[x]) = 0 \/ q[x][1] /= 7
ChooseBad == x = 0 \/ 7 \notin (CHOOSE c \in {{x}, {x + 1}}: x > 5)
TakeBad == 7 \notin s
\* Two unknown elements in a set that has one inside of the domain
TwoBad == x = 0 \/ ~({7, 8} \subseteq f[x])
TagBad == x = 0 \/ (VariantTag(AB[x]) /= "D" /\ VariantTag(AC[x]) /= "C")
NamesBad == x = 0 \/ (Cardinality(empty[x]) < 9 /\ "a" \notin NoNames[x])
\* These need more elements than rapalache tries.
CardBad == x = 0 \/ Cardinality(f[x]) /= 5
LenBad == x = 0 \/ Len(q[x]) /= 7
FunCardBad == x = 0 \/ Cardinality(DOMAIN g[x]) /= 5
ChooseCardBad == x = 0 \/ Cardinality(CHOOSE c \in {{x}, {x + 1}}: x > 5) /= 5
HeadBad == x = 0 \/ Cardinality(Head(NoSets)) /= 5
RangeBad == x = 0 \/ Cardinality(1..h[x]) /= 7
LetBad == LET y == f[x] IN x = 0 \/ Cardinality(y) /= 5
TakeCardBad == Cardinality(s) /= 5
\* The first use is guarded, and the second is not.
TwiceBad == (x \in DOMAIN f => Cardinality(f[x]) = 1) = (x = 0 \/ Cardinality(f[x]) /= 5)
OrBad == {i \in {3}: i = 5 \/ Cardinality(f[i]) = 5} = {}
FarRangeBad == Cardinality(1..h[5]) /= 7
\* The range does not matter, but it is never complete.
DeadCutBad == (x = 5 => Cardinality(h[5]..(h[5] + 1)) = 3) /\ x < 3
CutBad == ~(x = 3 /\ (x = 3 \/ Cardinality(h[5]..(h[5] + 1)) = 0))
\* This is true, but the range can have more numbers than rapalache tries. This must not look like a violation.
RangeCardOk == h[x] > 0 => Cardinality(1..h[x]) = h[x]
\* Here, the value does not matter.
InOk == x \in DOMAIN f => Cardinality(f[x]) = 1
OrderOk == Cardinality(f[x]) = 1 \/ x \notin DOMAIN f
IfOk == Cardinality(IF x \in DOMAIN f THEN f[x] ELSE {1}) = 1
CaseOk == Cardinality(CASE x \in DOMAIN f -> f[x] [] OTHER -> {1}) = 1
AllOk == \A i \in 0..3: i \in DOMAIN f => Cardinality(f[i]) = 1
FilterOk == Cardinality({i \in 0..3: i \in DOMAIN f /\ Cardinality(f[i]) = 1}) = 2
MapOk == Cardinality({f[i]: i \in DOMAIN f}) = 2
LetOk == LET y == f[x] IN x \in DOMAIN f => Cardinality(y) = 1
ExceptOk == DOMAIN [f EXCEPT ![x] = f[x] \union {3}] = {1, 2}
RangeOk == x \in DOMAIN h => Cardinality(1..h[x]) = x
PolyOk == x = 0 \/ Get(h, x) = h[x]
PolySetOk == x = 0 \/ Get(f, x) = f[x]
PolyTwiceOk == (x = 0 \/ Cardinality(Get(f, x)) >= 0) /\ (x = 0 \/ Get(f, x) = f[x])
GrowOk == x = 0 \/ Cardinality(f[x]) <= 2
GuardedOk == s \subseteq {1, 2}
TakeOk == Cardinality(s) <= 1
\* Both sequences are empty, but their elements have different types.
HeadOk == Head(NoInts) = Head(NoInts) /\ (x > 5 => Head(NoSets) = {})
=============================================================================
