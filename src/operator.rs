//! The operators of an expression. Another one does not exist, so a misspelled one does not compile.

/// An operator of TLA+ or of Apalache, or one that is only known here. The arguments are in the order of Apalache.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Op {
    // Logic
    And,
    Or,
    Not,
    Implies,
    Equiv,
    If,
    /// guard, value, guard, value, ...
    Case,
    /// The value of OTHER first, and then as `Case`
    CaseOther,
    /// name, set, body. So do `Forall`, `Choose` and `Filter`.
    Exists,
    Forall,
    Choose,
    /// The same without a set
    ExistsAny,
    ForallAny,
    ChooseAny,
    Eq,
    Ne,
    Distinct,

    // Numbers
    Arith(Arith),
    Compare(Compare),
    Negate,
    /// `a..b`
    Interval,

    // Sets
    Set,
    In,
    NotIn,
    SubsetEq,
    Union,
    BigUnion,
    Intersect,
    SetMinus,
    Filter,
    /// body, name, set, name, set, ... So does `FunCtor`.
    Map,
    Times,
    Powerset,
    Cardinality,
    IsFinite,

    // Functions, tuples, records, variants
    Apply,
    Domain,
    Except,
    FunCtor,
    FunSet,
    SetAsFun,
    Tuple,
    Record,
    RecordSet,
    Variant,
    VariantTag,
    VariantGetUnsafe,
    VariantGetOrElse,
    VariantFilter,

    // Sequences
    Seqs,
    Append,
    Concat,
    Head,
    Tail,
    SubSeq,
    Len,
    Capacity,
    Select,
    MkSeq,

    /// Before the preprocessing: operator, start, set or sequence (for `Repeat`: operator, number, start).
    /// After it: the names of the operator, its body, start, set or sequence or number.
    Fold(Fold),

    // Steps
    Prime,
    Unchanged,
    Enabled,
    /// `x' := e`
    Assign,
    /// `[A]_v` and `<A>_v`. After the preprocessing, they are only in a temporal property, where it matters that it has this form.
    /// Then the only argument is what they mean.
    KeepOr,
    MustChange,
    Temporal(Temporal),

    // Of Apalache
    /// The first argument is an operator, and the others are its arguments.
    OperApp,
    Guess,
    /// `Gen(n)` is some value of its type, a new one for each place where it is written.
    Gen,
    /// These only say something about their first argument.
    Label,
    Skolem,
    Expand,
    ConstCardinality,
    TypeHint,

    // Only known here
    /// `any { a, b }` of Quint: like `Or`, but each of them can be the first one that is evaluated.
    Any,
    /// `assert(x)` of Quint. It has the value of x, and it is a mistake in the spec if this is false.
    Assert,
    /// Like `Except`, `SubSeq` and `Tail`, for the operators of Quint. There, it is a mistake if the place does not exist.
    Replace,
    Slice,
    Rest,
    /// Like `Div` and `Mod`, for `/` and `%` of Quint. Its checkers do not agree on them if a number is negative.
    Quotient,
    Remainder,
    /// `range(a, b)` of Quint: whether a <= b, and the sequence
    Range,
    Put,
    /// tag, variant: the value of a variant, where a condition around it says that it has the tag
    Payload,
    /// A value that is the same in all states
    Constant,
    /// Always true. It has the guards of the CASE of an action, and says where TLA+ does not specify which of its arms is taken.
    OneArm,
    /// The body of a definition that could not be read. Its only argument says why.
    Unreadable,
    /// Another operator of Apalache. The first argument is its name, and the others are its arguments.
    Unknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Arith {
    Plus,
    Minus,
    Mult,
    Div,
    Mod,
    Pow,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Compare {
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Fold {
    Set,
    Left,
    /// `foldr` of Quint, which Apalache does not have: the operator takes the element first.
    Right,
    Repeat,
}

/// An operator about more than one step
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Temporal {
    Always,
    Eventually,
    LeadsTo,
    Guarantees,
    WeakFairness,
    StrongFairness,
    Exists,
    Forall,
}

macro_rules! names {
    ($($op:ident $(($family:ident::$member:ident))? = $name:literal,)*) => {
        impl Op {
            /// The name in the JSON of Apalache. It has no name with `rapalache!`, but `checks` makes specs with them.
            pub fn name(self) -> &'static str {
                match self {
                    $(Op::$op $(($family::$member))? => $name,)*
                }
            }

            pub fn read(name: &str) -> Option<Op> {
                match name {
                    $($name => Some(Op::$op $(($family::$member))?),)*
                    _ => None,
                }
            }
        }
    };
}

names! {
    And = "AND",
    Or = "OR",
    Not = "NOT",
    Implies = "IMPLIES",
    Equiv = "EQUIV",
    If = "IF_THEN_ELSE",
    Case = "CASE",
    CaseOther = "CASE_OTHER",
    Exists = "EXISTS3",
    Forall = "FORALL3",
    Choose = "CHOOSE3",
    ExistsAny = "EXISTS2",
    ForallAny = "FORALL2",
    ChooseAny = "CHOOSE2",
    Eq = "EQ",
    Ne = "NE",
    Distinct = "Apalache!Distinct",
    Arith(Arith::Plus) = "PLUS",
    Arith(Arith::Minus) = "MINUS",
    Arith(Arith::Mult) = "MULT",
    Arith(Arith::Div) = "DIV",
    Arith(Arith::Mod) = "MOD",
    Arith(Arith::Pow) = "POW",
    Compare(Compare::Lt) = "LT",
    Compare(Compare::Le) = "LE",
    Compare(Compare::Gt) = "GT",
    Compare(Compare::Ge) = "GE",
    Negate = "UNARY_MINUS",
    Interval = "INT_RANGE",
    Set = "SET_ENUM",
    In = "SET_IN",
    NotIn = "SET_NOT_IN",
    SubsetEq = "SET_SUBSET_EQ",
    Union = "SET_UNION2",
    BigUnion = "SET_UNARY_UNION",
    Intersect = "SET_INTERSECT",
    SetMinus = "SET_MINUS",
    Filter = "SET_FILTER",
    Map = "SET_MAP",
    Times = "SET_TIMES",
    Powerset = "SET_POWERSET",
    Cardinality = "FiniteSets!Cardinality",
    IsFinite = "FiniteSets!IsFiniteSet",
    Apply = "FUN_APP",
    Domain = "DOMAIN",
    Except = "EXCEPT",
    FunCtor = "FUN_CTOR",
    FunSet = "FUN_SET",
    SetAsFun = "Apalache!SetAsFun",
    Tuple = "TUPLE",
    Record = "RECORD",
    RecordSet = "RECORD_SET",
    Variant = "Variants!Variant",
    VariantTag = "Variants!VariantTag",
    VariantGetUnsafe = "Variants!VariantGetUnsafe",
    VariantGetOrElse = "Variants!VariantGetOrElse",
    VariantFilter = "Variants!VariantFilter",
    Seqs = "Sequences!Seq",
    Append = "Sequences!Append",
    Concat = "Sequences!Concat",
    Head = "Sequences!Head",
    Tail = "Sequences!Tail",
    SubSeq = "Sequences!SubSeq",
    Len = "Sequences!Len",
    Capacity = "ApalacheInternal!__ApalacheSeqCapacity",
    Select = "Sequences!SelectSeq",
    MkSeq = "Apalache!MkSeq",
    Fold(Fold::Set) = "Apalache!ApaFoldSet",
    Fold(Fold::Left) = "Apalache!ApaFoldSeqLeft",
    Fold(Fold::Right) = "rapalache!FoldRight",
    Fold(Fold::Repeat) = "Apalache!Repeat",
    Prime = "PRIME",
    Unchanged = "UNCHANGED",
    Enabled = "ENABLED",
    Assign = "Apalache!:=",
    KeepOr = "STUTTER",
    MustChange = "NO_STUTTER",
    Temporal(Temporal::Always) = "GLOBALLY",
    Temporal(Temporal::Eventually) = "EVENTUALLY",
    Temporal(Temporal::LeadsTo) = "LEADS_TO",
    Temporal(Temporal::Guarantees) = "GUARANTEES",
    Temporal(Temporal::WeakFairness) = "WEAK_FAIRNESS",
    Temporal(Temporal::StrongFairness) = "STRONG_FAIRNESS",
    Temporal(Temporal::Exists) = "TEMPORAL_EXISTS",
    Temporal(Temporal::Forall) = "TEMPORAL_FORALL",
    OperApp = "OPER_APP",
    Guess = "Apalache!Guess",
    Gen = "Apalache!Gen",
    Label = "LABEL",
    Skolem = "Apalache!Skolem",
    Expand = "Apalache!Expand",
    ConstCardinality = "Apalache!ConstCardinality",
    TypeHint = "Apalache!<:",
    Any = "rapalache!Any",
    Assert = "rapalache!Assert",
    Replace = "rapalache!Replace",
    Slice = "rapalache!Slice",
    Rest = "rapalache!Tail",
    Quotient = "rapalache!Quotient",
    Remainder = "rapalache!Remainder",
    Range = "rapalache!Range",
    Put = "rapalache!Put",
    Payload = "rapalache!Payload",
    Constant = "rapalache!Constant",
    OneArm = "rapalache!OneArm",
    Unreadable = "rapalache!Unreadable",
    Unknown = "rapalache!Unknown",
}

impl std::fmt::Display for Op {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.name())
    }
}
