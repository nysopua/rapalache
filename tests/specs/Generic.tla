---- MODULE Generic ----
(* Operators with type variables. Each of them is used for values of several types. *)
EXTENDS Integers, Sequences, FiniteSets, Apalache, Variants

CONSTANT
    \* @type: N;
    n
VARIABLES
    \* @type: Int;
    x,
    \* @type: Seq(Str);
    s,
    \* @type: Int -> Set(Str);
    f

CInit == n = "1_OF_N"

\* @type: (Set(a), a) => a;
PickOr(S, d) == IF S = {} THEN d ELSE CHOOSE e \in S: TRUE
\* @type: (a -> Set(b), a) => Set(b);
At(g, k) == IF k \in DOMAIN g THEN g[k] ELSE {}
\* @type: ((a => b), (b => c), a) => c;
Compose(F(_), G(_), v) == G(F(v))
\* @type: (a, Seq(b)) => b;
Second(v, q) == q[2]
\* @type: a => <<a, a>>;
Twice(v) == <<v, v>>
\* @type: { one: a, c } => a;
One(r) == r.one
\* @type: (Seq(a), a) => Bool;
Has(q, v) == \E i \in DOMAIN q: q[i] = v
\* @type: Some(a) | None(UNIT) => Set(a);
Content(o) == IF VariantTag(o) = "Some" THEN { VariantGetUnsafe("Some", o) } ELSE {}
\* @type: () => a;
NoHead == Head(<<>>)
\* @type: () => Set(a);
Empty == {}

Init == x = 0 /\ s = <<>> /\ f = [i \in {} |-> {}]
Next ==
    /\ x < 4
    /\ x' = x + 1
    /\ s' = Append(s, "a")
    /\ f' = SetAsFun({ <<i, At(f, i) \union { "b" }>>: i \in DOMAIN f \union {x} })

Ok ==
    /\ PickOr({ x }, 7) = x /\ PickOr(At(f, 9), "z") = "z"
    /\ \A i \in DOMAIN f: PickOr(At(f, i), "z") = "b"
    /\ At([t \in {"q"} |-> {x}], "q") = {x}
    /\ LET
         \* @type: a => Set(a);
         Single(v) == { v }
         Inc(i) == i + 1
       IN /\ Compose(LAMBDA v: Single(v), LAMBDA S: Cardinality(S), x) = 1
          /\ Compose(Inc, LAMBDA v: Single(v), x) = { x + 1 }
          /\ Compose(LAMBDA q: Len(q), LAMBDA i: Twice(i), s) = Twice(x)
          /\ Single(s) = { s }
          /\ Single(n) = { n }
    /\ One([one |-> x, two |-> s]) = x
    /\ One([one |-> s]) = s
    /\ Twice(n)[1] = n /\ Twice(x)[2] = x
    /\ Content(Variant("Some", x)) = {x}
    /\ Content(Variant("Some", s)) = {s}
    /\ Has(s, "a") <=> x > 0
    /\ Empty \union {x} = {x} /\ Empty \union {s} = {s}
Heads == (NoHead = 1 \/ NoHead # 1) /\ (NoHead = "a" \/ NoHead # "a")

Bad == One([one |-> s, two |-> x]) # <<"a", "a">>
PickBad == PickOr(At(f, 2), "z") = "z"
HeadBad == NoHead # 3
\* s has no second element at the start, so it can be anything.
SecondBad == x > 0 \/ Second(x, s) # "c"
\* Nothing says what is in the first E[x], so it has a type variable. But both are the same.
LeftOk == LET E == [i \in {} |-> {}] IN Cardinality(E[x]) = 0 => E[x] \union {x} = {x}
NoSets == [i \in {} |-> {}]
Size == Cardinality(NoSets[x])
LeftTwiceOk == (x = 0 \/ Size >= 0) /\ (x = 0 \/ Size # 0 \/ NoSets[x] \union {x} = {x})
ContentBad == Content(Variant("Some", x)) # {2}
====
