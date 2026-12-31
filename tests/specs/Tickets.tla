---- MODULE Tickets ----
EXTENDS Integers, FiniteSets
\* A mutual exclusion with tickets and messages, without functions
VARIABLES
  \* @type: Set({src: Int, kind: Str, n: Int});
  msgs,
  \* @type: Set(<<Int, Int>>);
  waiting,
  \* @type: Set(Int);
  cs,
  \* @type: Int;
  next,
  \* @type: Int;
  serving
P == 1..4
Init == msgs = {} /\ waiting = {} /\ cs = {} /\ next = 0 /\ serving = 0
Req(p) == /\ \A m \in msgs: m.src /= p
          /\ msgs' = msgs \union {[src |-> p, kind |-> "req", n |-> next]}
          /\ UNCHANGED <<waiting, cs, next, serving>>
Take == \E m \in msgs:
   /\ m.kind = "req" /\ m.src \notin cs /\ \A w \in waiting: w[1] /= m.src
   /\ waiting' = waiting \union {<<m.src, next>>}
   /\ next' = next + 1 /\ msgs' = msgs \ {m} /\ UNCHANGED <<cs, serving>>
Enter == \E w \in waiting: w[2] = serving /\ cs' = cs \union {w[1]} /\ waiting' = waiting \ {w} /\ UNCHANGED <<msgs, next, serving>>
Leave == \E p \in cs: cs' = cs \ {p} /\ serving' = serving + 1 /\ UNCHANGED <<msgs, waiting, next>>
Next == (\E p \in P: Req(p)) \/ Take \/ Enter \/ Leave
Mutex == Cardinality(cs) <= 1
Bad == serving < 3
====
