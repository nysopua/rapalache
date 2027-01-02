---- MODULE Steps ----
\* What people say about steps, with values of each kind. The results are in expected/Steps.txt.
EXTENDS Integers, Sequences, FiniteSets, Variants
VARIABLES
  \* @type: Int;
  x,
  \* @type: Set(Int);
  s,
  \* @type: Int -> Int;
  f,
  \* @type: Seq(Int);
  q,
  \* @type: { phase: Str, n: Int };
  r,
  \* @type: A(Int) | B(Bool);
  v
Init == x = 0 /\ s = {} /\ f = [i \in 1..2 |-> 0] /\ q = <<>> /\ r = [phase |-> "a", n |-> 0] /\ v = Variant("A", 0)
Next == /\ x' = x + 1 /\ s' = s \union {x} /\ f' = [f EXCEPT ![1] = @ + 1] /\ q' = Append(q, x)
        /\ r' = [phase |-> IF r.phase = "a" THEN "b" ELSE "a", n |-> r.n + 1] /\ v' = Variant("A", x + 1)

\* True in every step: never refused.
N1 == x' = x + 1
N2 == x' > x
N3 == s \subseteq s'
N4 == Cardinality(s') = Cardinality(s) + 1
N5 == x \in s'
N6 == s' # s
N7 == f'[1] = f[1] + 1
N8 == \A i \in DOMAIN f: f'[i] >= f[i]
N9 == \E i \in DOMAIN f: f'[i] > f[i]
N10 == f' = [f EXCEPT ![1] = @ + 1]
N11 == Len(q') = Len(q) + 1
N12 == q' = Append(q, x)
N13 == q'[Len(q')] = x
N14 == r'.n = r.n + 1
N15 == r.phase = "a" => r'.phase = "b"
N16 == \E i \in s': i = x
N17 == \A i \in s': i <= x
N18 == x' + f'[1] = x + f[1] + 2
N19 == x' >= x /\ x' - x <= 1
N20 == x' * 2 = 2 * x + 2
N21 == s' \ s = {x}
N22 == VariantTag(v') = "A"
N23 == x' % 2 # x % 2
N24 == x' > x + 0 /\ Cardinality(s') > Cardinality(s)
N25 == (x = 1) => (x' = 2 /\ s' = {0, 1})
N26 == DOMAIN f' = DOMAIN f
\* q is <<0, 1, ...>>, and its first place is 1.
N27 == Len(q) = 2 => [q EXCEPT ![1] = 7] = <<7, 1>>
N28 == Len(q) = 2 => [q EXCEPT ![1] = 7] = <<0, 7>>
====
