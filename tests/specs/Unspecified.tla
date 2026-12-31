---------------------------- MODULE Unspecified ----------------------------
\* Where TLA+ does not say what a value is, any value has to be possible. Else a violation can be missed.
\* And a choice from an empty set must only disable its own action, not the whole state.
EXTENDS Integers, Sequences, Apalache, Variants
VARIABLES
  \* @type: Int;
  x,
  \* @type: Bool;
  b,
  \* @type: Str;
  pc
\* @type: (Bool, Str) => Bool;
Keep(acc, e) == acc
\* @type: () => Seq(Str);
Vals == <<"a", "b">>
\* @type: (Int) => A(Int) | B(Int) | C(Int);
One(i) == Variant("A", i)

Init == x = 0 /\ b = FALSE /\ pc = "a"
Write == x = 0 /\ (\E c \in 1..(2 - x): x' = c) /\ UNCHANGED <<b, pc>>
WriteIn == x = 0 /\ x' \in 1..(2 - x) /\ UNCHANGED <<b, pc>>
WriteFun == (\E f \in [{1} -> {y \in {1, 2}: y <= 2 - x}]: x = 0 /\ x' = f[1]) /\ UNCHANGED <<b, pc>>
Start == pc = "a" /\ pc' = (IF x >= 1 THEN "b" ELSE "c") /\ UNCHANGED <<x, b>>
NextRange == Write \/ Start
NextIn == WriteIn \/ Start
NextFun == WriteFun \/ Start
RangeBad == ~(x = 2 /\ pc = "b")

Count == x' = x + 1 /\ b' = ApaFoldSet(Keep, b, {"u", "v"}) /\ UNCHANGED pc
\* The solver does not know x, so that conditions about it stay.
Any == x' \in 0..2 /\ UNCHANGED <<b, pc>>
Set3 == x' = 3 /\ UNCHANGED <<b, pc>>
SeqBad == ~(x = 3 /\ Vals[x] = "c")
ChooseBad == ~(x = 1 /\ (CHOOSE c \in {FALSE, b}: FALSE))
ChooseEmptyBad == ~(CHOOSE c \in {b}: FALSE)
\* The candidates have only one tag, but the result can have the others.
ChooseTagBad == VariantTag(CHOOSE v \in {One(x), One(x + 1)}: VariantTag(v) = "B") /= "C"
GetBad == VariantGetUnsafe("B", One(x)) /= 7
\* The same, if the conditions depend on the state (in the first state, x is a constant).
ChooseTagBad2 == x = 0 \/ VariantTag(CHOOSE v \in {One(x), One(x + 1)}: VariantGetOrElse("A", v, 0) > 5) /= "C"
GetBad2 == x = 0 \/ VariantGetUnsafe("B", IF x > 5 THEN Variant("B", 1) ELSE One(x)) /= 7
\* It is still one value, and one of its type.
ChooseOk == LET w == CHOOSE v \in {One(x), One(x + 1)}: VariantTag(v) = "B" IN
  /\ w = w
  /\ VariantTag(w) \in {"A", "B", "C"}
===========================================================================
