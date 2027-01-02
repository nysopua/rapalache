//! The operators of an expression. Another one does not exist, so a misspelled one does not compile.
//!
//! An `Op` takes values. Its arguments are expressions like any other, and it is the same before and after the preprocessing.
//! A `Form` has arguments of its own kinds, such as the name that a quantifier binds, or an operator. The preprocessing has a case
//! for each, and nothing after it sees one (see `prepared`).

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
    Times,
    Powerset,
    Cardinality,
    IsFinite,

    // Functions, tuples, records, variants
    Apply,
    Domain,
    Except,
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

    // Steps
    /// `x' := e`
    Assign,
    Temporal(Temporal),

    // Of Apalache
    Guess,
    /// `Gen(n)` is some value of its type, a new one for each place where it is written.
    Gen,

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
    /// Always true. It has the guards of the CASE of an action, and says where TLA+ does not specify which of its arms is taken.
    OneArm,
    /// Another operator of Apalache. The first argument is its name, and the others are its arguments.
    Unknown,
}

/// What the preprocessing turns into something else
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Form {
    /// The first argument is an operator, and the others are its arguments.
    OperApp,
    /// These only say something about their first argument.
    Label,
    Skolem,
    Expand,
    ConstCardinality,
    TypeHint,
    /// name, set, body
    Each(Each),
    /// The same without a set: name, body
    ExistsAny,
    ForallAny,
    ChooseAny,
    /// body, name, set, name, set, ...
    Build(Build),
    /// operator, start, set or sequence (for `Repeat`: operator, number, start)
    Fold(Fold),
    /// number, operator
    MkSeq,
    /// sequence, operator
    Select,
    Prime,
    Unchanged,
    Enabled,
    /// action, variables
    Bracket(Bracket),
    /// The body of a definition that could not be read. Its only argument says why.
    Unreadable,
}

/// An operator as it is written
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Syntax {
    Op(Op),
    Form(Form),
}

impl From<Op> for Syntax {
    fn from(o: Op) -> Syntax {
        Syntax::Op(o)
    }
}
impl From<Form> for Syntax {
    fn from(f: Form) -> Syntax {
        Syntax::Form(f)
    }
}

/// What looks at a condition for each element of a set
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Each {
    Exists,
    Forall,
    Choose,
    Filter,
}

/// What makes a value for each element of a set
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Build {
    /// `{ e: x \in S, y \in T }`
    Map,
    /// `[x \in S, y \in T |-> e]`
    Fun,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Bracket {
    /// `[A]_v`
    KeepOr,
    /// `<A>_v`
    MustChange,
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
    (
        Op { $($op:ident $(($family:ident::$member:ident))? = $name:literal,)* }
        Form { $($form:ident $(($form_family:ident::$form_member:ident))? = $form_name:literal,)* }
    ) => {
        impl Op {
            /// The name in the JSON of Apalache. It has no name with `rapalache!`, but `checks` makes specs with them.
            pub fn name(self) -> &'static str {
                match self {
                    $(Op::$op $(($family::$member))? => $name,)*
                }
            }
        }

        impl Syntax {
            pub fn read(name: &str) -> Option<Syntax> {
                Some(match name {
                    $($name => Op::$op $(($family::$member))?.into(),)*
                    $($form_name => Form::$form $(($form_family::$form_member))?.into(),)*
                    _ => return None,
                })
            }
        }
    };
}

names! {
    Op {
        And = "AND",
        Or = "OR",
        Not = "NOT",
        Implies = "IMPLIES",
        Equiv = "EQUIV",
        If = "IF_THEN_ELSE",
        Case = "CASE",
        CaseOther = "CASE_OTHER",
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
        Times = "SET_TIMES",
        Powerset = "SET_POWERSET",
        Cardinality = "FiniteSets!Cardinality",
        IsFinite = "FiniteSets!IsFiniteSet",
        Apply = "FUN_APP",
        Domain = "DOMAIN",
        Except = "EXCEPT",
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
        Assign = "Apalache!:=",
        Temporal(Temporal::Always) = "GLOBALLY",
        Temporal(Temporal::Eventually) = "EVENTUALLY",
        Temporal(Temporal::LeadsTo) = "LEADS_TO",
        Temporal(Temporal::Guarantees) = "GUARANTEES",
        Temporal(Temporal::WeakFairness) = "WEAK_FAIRNESS",
        Temporal(Temporal::StrongFairness) = "STRONG_FAIRNESS",
        Temporal(Temporal::Exists) = "TEMPORAL_EXISTS",
        Temporal(Temporal::Forall) = "TEMPORAL_FORALL",
        Guess = "Apalache!Guess",
        Gen = "Apalache!Gen",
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
        OneArm = "rapalache!OneArm",
        Unknown = "rapalache!Unknown",
    }
    Form {
        Each(Each::Exists) = "EXISTS3",
        Each(Each::Forall) = "FORALL3",
        Each(Each::Choose) = "CHOOSE3",
        ExistsAny = "EXISTS2",
        ForallAny = "FORALL2",
        ChooseAny = "CHOOSE2",
        Each(Each::Filter) = "SET_FILTER",
        Build(Build::Map) = "SET_MAP",
        Build(Build::Fun) = "FUN_CTOR",
        Select = "Sequences!SelectSeq",
        MkSeq = "Apalache!MkSeq",
        Fold(Fold::Set) = "Apalache!ApaFoldSet",
        Fold(Fold::Left) = "Apalache!ApaFoldSeqLeft",
        Fold(Fold::Right) = "rapalache!FoldRight",
        Fold(Fold::Repeat) = "Apalache!Repeat",
        Prime = "PRIME",
        Unchanged = "UNCHANGED",
        Enabled = "ENABLED",
        Bracket(Bracket::KeepOr) = "STUTTER",
        Bracket(Bracket::MustChange) = "NO_STUTTER",
        OperApp = "OPER_APP",
        Label = "LABEL",
        Skolem = "Apalache!Skolem",
        Expand = "Apalache!Expand",
        ConstCardinality = "Apalache!ConstCardinality",
        TypeHint = "Apalache!<:",
    }
}

impl Op {
    /// Can it have `n` arguments?
    pub fn takes(self, n: usize) -> bool {
        match self {
            Op::And | Op::Or | Op::Any | Op::Distinct | Op::OneArm | Op::Set | Op::Times | Op::Tuple => true,
            Op::Not | Op::Negate | Op::BigUnion | Op::Powerset | Op::Cardinality | Op::IsFinite | Op::Domain | Op::SetAsFun | Op::VariantTag => n == 1,
            Op::Seqs | Op::Head | Op::Tail | Op::Rest | Op::Len | Op::Capacity | Op::Guess | Op::Gen | Op::Assert => n == 1,
            Op::Temporal(Temporal::Always | Temporal::Eventually) => n == 1,
            Op::Temporal(_) | Op::Implies | Op::Equiv | Op::Eq | Op::Ne | Op::Arith(_) | Op::Compare(_) | Op::Quotient | Op::Remainder => n == 2,
            Op::Interval | Op::In | Op::NotIn | Op::SubsetEq | Op::Union | Op::Intersect | Op::SetMinus | Op::Apply | Op::FunSet => n == 2,
            Op::Variant | Op::VariantGetUnsafe | Op::VariantFilter | Op::Payload | Op::Append | Op::Concat | Op::Range | Op::Assign => n == 2,
            Op::If | Op::VariantGetOrElse | Op::SubSeq | Op::Slice | Op::Put => n == 3,
            Op::Case => n > 0 && n.is_multiple_of(2),
            Op::Record | Op::RecordSet => n.is_multiple_of(2),
            // The value of OTHER, or the function, comes before the pairs.
            Op::CaseOther | Op::Except | Op::Replace => !n.is_multiple_of(2),
            Op::Unknown => n > 0,
        }
    }
}

impl std::fmt::Display for Op {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str(self.name())
    }
}
