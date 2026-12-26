use std::rc::Rc;
use std::sync::LazyLock;

pub static NARROW: LazyLock<bool> = LazyLock::new(|| std::env::var_os("DREAMFUZZ_NARROW").is_some());

#[derive(Clone, Copy, PartialEq, Eq, Debug, PartialOrd, Ord, Hash)]
pub enum IntTy {
    I64,
    U8,
    I32,
    U32,
    Usize,
    U64,
    I8,
    I16,
    U16,
    Isize,
}
impl IntTy {
    pub const ALL: [IntTy; 10] = [IntTy::I64, IntTy::U8, IntTy::I32, IntTy::U32, IntTy::Usize, IntTy::U64, IntTy::I8, IntTy::I16, IntTy::U16, IntTy::Isize];
    pub fn bits(self) -> u32 {
        match self {
            IntTy::I8 | IntTy::U8 => 8,
            IntTy::I16 | IntTy::U16 => 16,
            IntTy::I32 | IntTy::U32 => 32,
            IntTy::Usize | IntTy::Isize if *NARROW => 32,
            _ => 64,
        }
    }
    pub fn signed(self) -> bool {
        matches!(self, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::Isize)
    }
    pub fn min(self) -> i128 {
        if self.signed() { -(1 << (self.bits() - 1)) } else { 0 }
    }
    pub fn max(self) -> i128 {
        (1 << (self.bits() - self.signed() as u32)) - 1
    }
    pub fn holds(self, x: i128) -> bool {
        (self.min()..=self.max()).contains(&x)
    }
    pub fn wrap(self, x: i128) -> i128 {
        let low = x & ((1 << self.bits()) - 1);
        if self.signed() && low > self.max() { low - (1 << self.bits()) } else { low }
    }
    pub fn name(self) -> &'static str {
        match self {
            IntTy::I8 => "i8",
            IntTy::I16 => "i16",
            IntTy::I32 => "i32",
            IntTy::I64 => "i64",
            IntTy::Isize => "isize",
            IntTy::U8 => "u8",
            IntTy::U16 => "u16",
            IntTy::U32 => "u32",
            IntTy::U64 => "u64",
            IntTy::Usize => "usize",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Memory {
    Arena(usize),
    Growing,
    Heap,
    Shared,
    SharedHeap,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ty {
    Int(IntTy),
    Bool,
    Char,
    Float,
    Single,
    Str,
    Text,
    Unit,
    Tuple(Vec<Ty>),
    Array(Box<Ty>, usize),
    Vec(Box<Ty>),
    Slice(Box<Ty>),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Named(usize, Vec<Ty>),
    Param(usize),
    This,
    Callback(Vec<Ty>, Box<Ty>),
}
impl Ty {
    pub const I64: Ty = Ty::Int(IntTy::I64);
    pub const USIZE: Ty = Ty::Int(IntTy::Usize);
    pub const U32: Ty = Ty::Int(IntTy::U32);
    pub const U64: Ty = Ty::Int(IntTy::U64);
    pub fn floats(&self) -> bool {
        matches!(self, Ty::Float | Ty::Single)
    }
    pub fn option(self) -> Ty {
        Ty::Option(Box::new(self))
    }
    pub fn vec(self) -> Ty {
        Ty::Vec(Box::new(self))
    }
    pub fn with_this(self, this: Option<&Ty>) -> Ty {
        let Some(this) = this else { return self };
        self.mapped(&|t| if *t == Ty::This { Some(this.clone()) } else { None })
    }
    pub fn substitute(&self, args: &[Ty]) -> Ty {
        self.mapped(&|t| if let Ty::Param(i) = t { args.get(*i).cloned() } else { None })
    }
    fn mapped(&self, change: &dyn Fn(&Ty) -> Option<Ty>) -> Ty {
        if let Some(new) = change(self) {
            return new;
        }
        let one = |t: &Ty| Box::new(t.mapped(change));
        let all = |ts: &[Ty]| ts.iter().map(|t| t.mapped(change)).collect();
        match self {
            Ty::Tuple(ts) => Ty::Tuple(all(ts)),
            Ty::Array(t, n) => Ty::Array(one(t), *n),
            Ty::Vec(t) => Ty::Vec(one(t)),
            Ty::Slice(t) => Ty::Slice(one(t)),
            Ty::Option(t) => Ty::Option(one(t)),
            Ty::Result(t, e) => Ty::Result(one(t), one(e)),
            Ty::Map(k, v) => Ty::Map(one(k), one(v)),
            Ty::Named(n, ts) => Ty::Named(*n, all(ts)),
            Ty::Callback(ps, r) => Ty::Callback(all(ps), one(r)),
            _ => self.clone(),
        }
    }
}

#[derive(Clone)]
pub struct Field {
    pub ty: Ty,
    pub default: Option<Expr>,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Unit,
    Tuple,
    Record,
}
#[derive(Clone)]
pub struct Variant {
    pub shape: Shape,
    pub fields: Vec<Ty>,
}
#[derive(Clone)]
pub enum Body {
    Struct(Vec<Field>),
    Enum(Vec<Variant>),
}
#[derive(Clone)]
pub struct TypeDef {
    pub generics: usize,
    pub body: Body,
    pub ordered: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Read,
    Mut,
    Move,
}
#[derive(Clone)]
pub struct ParamDef {
    pub local: usize,
    pub mode: Mode,
    pub ty: Ty,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Bounds {
    pub traits: u32,
    pub ordered: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    pub alloc: bool,
    pub out: bool,
    pub io: bool,
    pub services: Vec<usize>,
    pub fails: Option<usize>,
}

#[derive(Clone)]
pub struct Function {
    pub generics: Vec<Bounds>,
    pub params: Vec<ParamDef>,
    pub ret: Ty,
    pub yields: bool,
    pub effects: Effects,
    pub locals: usize,
    pub body: Block,
    pub attribute: Option<&'static str>,
    pub method: bool,
    pub requires: Option<Expr>,
    pub ensures: Option<i128>,
}

#[derive(Clone)]
pub struct TraitDef {
    pub methods: Vec<TraitMethod>,
}
#[derive(Clone)]
pub struct TraitMethod {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub default: Option<Function>,
}
#[derive(Clone)]
pub struct ImplDef {
    pub of: usize,
    pub ty: Ty,
    pub methods: Vec<Option<Function>>,
}

#[derive(Clone)]
pub struct FromDef {
    pub from: usize,
    pub to: usize,
    pub body: Function,
}

#[derive(Clone)]
pub struct ServiceDef {
    pub methods: Vec<ServiceMethod>,
}
#[derive(Clone)]
pub struct ServiceMethod {
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub alloc: bool,
    pub fails: Option<usize>,
}
#[derive(Clone)]
pub struct HandlerDef {
    pub of: usize,
    pub fields: Vec<Ty>,
    pub borrows: Option<Ty>,
    pub methods: Vec<Function>,
}

#[derive(Clone)]
pub struct ConstDef {
    pub ty: Ty,
    pub value: Expr,
    pub locals: usize,
    pub comptime: bool,
}

#[derive(Clone)]
pub struct OperatorDef {
    pub op: BinOp,
    pub assigns: bool,
    pub left: Ty,
    pub right: Ty,
    pub body: Function,
}
#[derive(Default, Clone)]
pub struct Program {
    pub types: Vec<TypeDef>,
    pub consts: Vec<ConstDef>,
    pub traits: Vec<TraitDef>,
    pub impls: Vec<ImplDef>,
    pub froms: Vec<FromDef>,
    pub operators: Vec<OperatorDef>,
    pub services: Vec<ServiceDef>,
    pub handlers: Vec<HandlerDef>,
    pub functions: Vec<Function>,
    pub helpers: Vec<usize>,
    pub main: usize,
}

#[derive(Default, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub tail: Option<Box<Expr>>,
}

#[derive(Clone)]
pub enum Stmt {
    Let { pat: Pat, ty: Option<Ty>, init: Expr, mutable: bool, otherwise: Option<Block> },
    Assign { place: Expr, op: Option<BinOp>, value: Expr },
    Expr(Expr),
    While { cond: Expr, body: Block, label: Option<usize> },
    Loop { body: Block, label: Option<usize> },
    For { pat: Pat, over: Over, body: Block, label: Option<usize> },
    Return(Option<Expr>),
    Break(Option<usize>),
    Give(Option<usize>, Expr),
    AssignParts(Vec<Expr>, Expr),
    Continue(Option<usize>),
    Fail(Expr),
    Yield(Expr),
    Defer(Expr),
    Assert(Expr),
    Provide { handler: usize, fields: Vec<Expr>, borrowed: Option<Expr> },
    ProvideMemory(Memory),
    Pause,
    Print(Vec<Piece>),
    Scope(Block),
}

#[derive(Clone)]
pub enum Over {
    Range(Expr, Expr, bool),
    Elements(Expr),
    Exclusive(Expr),
    Chain(Chain),
    Stepped(Chain),
}

#[derive(Clone)]
pub enum Piece {
    Lit(String),
    Show(Expr, Spec),
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spec {
    Plain,
    Debug,
    Hex,
    Width(u8, bool),
    ZeroWidth(u8),
}

#[derive(Clone)]
pub enum Pat {
    Wild,
    Bind(usize),
    Mut(usize),
    Int(i128),
    Range(i128, i128),
    Bool(bool),
    Char(u32),
    Str(String),
    Tuple(Vec<Pat>),
    Struct(usize, Vec<(usize, Pat)>),
    Variant(usize, usize, Vec<Pat>),
    Some(Box<Pat>),
    None,
    Ok(Box<Pat>),
    Err(Box<Pat>),
    Or(Vec<Pat>),
    At(usize, Box<Pat>),
    Sequence(Vec<Pat>, Option<Option<usize>>, Vec<Pat>),
}

#[derive(Clone)]
pub struct Arm {
    pub pat: Pat,
    pub guard: Option<Expr>,
    pub body: Block,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnOp {
    Neg,
    Not,
    BitNot,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    WrapAdd,
    WrapSub,
    WrapMul,
    SatAdd,
    SatSub,
    MaskShl,
    MaskShr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Both,
    Either,
}
impl BinOp {
    pub fn text(self) -> &'static str {
        use BinOp::*;
        match self {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            And => "&",
            Or => "|",
            Xor => "^",
            Shl => "<<",
            Shr => ">>",
            WrapAdd => "+%",
            WrapSub => "-%",
            WrapMul => "*%",
            SatAdd => "+|",
            SatSub => "-|",
            MaskShl => "<<%",
            MaskShr => ">>%",
            Eq => "==",
            Ne => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            Both => "&&",
            Either => "||",
        }
    }
    pub fn level(self) -> u8 {
        use BinOp::*;
        match self {
            Mul | Div | Rem | WrapMul => 11,
            Add | Sub | WrapAdd | WrapSub | SatAdd | SatSub => 10,
            Shl | Shr | MaskShl | MaskShr => 9,
            And => 8,
            Xor => 7,
            Or => 6,
            Eq | Ne | Lt | Le | Gt | Ge => 4,
            Both => 3,
            Either => 2,
        }
    }
}

#[derive(Clone)]
pub enum Arg {
    Read(Expr),
    Mut(Expr),
    Move(Expr),
    Lambda(Rc<Lambda>),
}
#[derive(Clone)]
pub struct Lambda {
    pub params: Vec<(Mode, usize, Ty)>,
    pub body: Block,
    pub annotated: bool,
}

#[derive(Clone)]
pub enum Handle {
    Plain,
    Question,
    Convert(usize),
    Else(Block),
    Catch(Vec<Arm>),
    CatchAll(usize, Block),
    Try,
}

#[derive(Clone)]
pub enum Callee {
    Function(usize, Vec<Ty>),
    Local(usize),
    Method(usize, usize),
    Operator(usize),
    Service(usize, usize),
    Helper(usize),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Std {
    Len,
    IsEmpty,
    VecPush,
    VecPop,
    VecInsert,
    VecRemove,
    VecSwapRemove,
    VecClear,
    VecTruncate,
    VecExtend,
    VecDedup,
    VecReserve,
    Swap,
    Reverse,
    Sort,
    Fill,
    Contains,
    Find,
    ToVec,
    First,
    Last,
    At,
    RotateLeft,
    PushStr,
    PushChar,
    PopChar,
    TextClear,
    ToText,
    AsStr,
    Upper,
    Repeat,
    StrFind,
    StrContains,
    StartsWith,
    Trim,
    CharCount,
    ParseInt,
    MapGet,
    MapContains,
    MapInsert,
    MapRemove,
    IsSome,
    IsNone,
    Unwrap,
    Or,
    Take,
    Replace,
    MinOf,
    MaxOf,
    Abs,
    CheckedAdd,
    CheckedSub,
    CheckedMul,
    CountOnes,
    LeadingZeros,
    TrailingZeros,
    SwapBytes,
    RotateBits,
    Pow,
    FloatBits,
    Sqrt,
    Compare,
}

#[derive(Clone)]
pub struct Chain {
    pub source: Source,
    pub adapters: Vec<Adapter>,
}
#[derive(Clone)]
pub enum Source {
    Range(Box<Expr>, Box<Expr>, bool),
    Reversed(Box<Expr>, Box<Expr>),
    Elements(Box<Expr>),
    Backwards(Box<Expr>),
    Characters(Box<Expr>),
    Bytes(Box<Expr>),
    Generator(Box<Expr>),
    Windows(Box<Expr>, usize),
}
#[derive(Clone)]
pub enum Adapter {
    Map(Rc<Lambda>),
    Filter(Rc<Lambda>),
    FilterMap(Rc<Lambda>),
    FlatMap(Rc<Lambda>, Rc<Chain>),
    TakeWhile(Rc<Lambda>),
    SkipWhile(Rc<Lambda>),
    Take(Expr),
    Skip(Expr),
    StepBy(usize),
    Enumerate,
    Append(Chain),
    Zip(Chain),
    Dedup,
    Scan(Expr, Rc<Lambda>),
}
#[derive(Clone)]
pub enum Sink {
    Count,
    Sum,
    Product,
    Min,
    Max,
    First,
    Last,
    Nth(Expr),
    Any(Rc<Lambda>),
    All(Rc<Lambda>),
    Find(Rc<Lambda>),
    Position(Rc<Lambda>),
    Fold(Expr, Rc<Lambda>),
    Collect,
    Each(Rc<Lambda>),
}

#[derive(Clone)]
pub struct Expr {
    pub ty: Ty,
    pub kind: Kind,
}
#[derive(Clone)]
pub enum Kind {
    Int(i128, bool),
    Bool(bool),
    Char(u32),
    Float(u64),
    Str(String),
    Text(Vec<Piece>),
    Unit,
    Local(usize),
    Moved(usize),
    Const(usize),
    Field(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>, bool),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Cast(Box<Expr>),
    If(Box<Expr>, Block, Option<Block>),
    Match(Box<Expr>, Vec<Arm>),
    MatchMut(Box<Expr>, Vec<Arm>),
    Block(Block),
    Is(Box<Expr>, Pat),
    Tuple(Vec<Expr>),
    List(Vec<Expr>),
    Repeated(Box<Expr>, usize),
    VecRepeated(Box<Expr>, Box<Expr>),
    LoopValue(Block, Option<usize>),
    Items(Box<Chain>, Vec<Pat>),
    Struct(Vec<(usize, Expr)>, Option<Box<Expr>>),
    Variant(usize, Vec<Expr>),
    Some(Box<Expr>),
    None,
    Ok(Box<Expr>),
    Err(Box<Expr>),
    EmptyMap,
    Clone(Box<Expr>),
    Call(Callee, Vec<Arg>, Handle),
    Std(Std, Vec<Arg>),
    ElseValue(Box<Expr>, Block),
    Propagate(Box<Expr>),
    Both(Rc<Lambda>, Rc<Lambda>),
    Called { moves: bool, varies: bool, held: Rc<Lambda>, takes: Vec<usize> },
    Spawned(Rc<Lambda>, Block),
    MapTasks(Box<Expr>, usize, Rc<Lambda>),
    Chain(Box<Chain>, Box<Sink>),
}
