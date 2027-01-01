---- MODULE TracesConstant ----
(* Apalache 0.62.3 crashes for a trace invariant if the spec has a CONSTANT: "key not found: N" *)
EXTENDS Integers, Sequences
CONSTANT
    \* @type: Int;
    N
VARIABLE
    \* @type: Int;
    x
CInit == N \in {2, 3}
Init == x = 0
Next == x' = x + N
\* @type: Seq({ x: Int }) => Bool;
Bad(h) == Len(h) /= N + 1
\* @type: Seq({ x: Int }) => Bool;
Ok(h) == h[Len(h)].x = N * (Len(h) - 1)
====
