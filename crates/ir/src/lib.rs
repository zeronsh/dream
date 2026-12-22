//! The Dream mid-level IR: typed SSA with block parameters, explicit fallible calls
//! (`invoke`), and ownership/contract facts carried as attributes and `assume`s.
//! See `docs/ir.md` for the semantics; this crate is the contract between
//! lowering, the optimizer, the interpreter and both backends.

pub mod build;
pub mod cfg;
pub mod parse;
pub mod print;
pub mod verify;

pub use build::Builder;
use dream_base::{IndexVec, List, Pool, Span, newtype_index};

newtype_index!(pub struct FuncId, "@");
newtype_index!(pub struct GlobalId, "g");
newtype_index!(pub struct SigId, "sig");
newtype_index!(pub struct Block, "b");
newtype_index!(pub struct Value, "v");
newtype_index!(pub struct InstId, "i");
newtype_index!(pub struct Slot, "s");
newtype_index!(pub struct AliasId, "a");
newtype_index!(pub struct ConstId, "c");

/// Scalar kind in the low nibble, log2(lanes) in the high nibble.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Type(pub u8);
impl Type {
    pub const B1: Type = Type(0);
    pub const I8: Type = Type(1);
    pub const I16: Type = Type(2);
    pub const I32: Type = Type(3);
    pub const I64: Type = Type(4);
    pub const F32: Type = Type(5);
    pub const F64: Type = Type(6);
    pub const PTR: Type = Type(7);

    #[inline]
    pub const fn scalar(self) -> Type {
        Type(self.0 & 15)
    }
    #[inline]
    pub const fn lanes(self) -> u32 {
        1 << (self.0 >> 4)
    }
    #[inline]
    pub const fn is_vector(self) -> bool {
        self.0 >> 4 != 0
    }
    pub const fn vec(self, lanes: u32) -> Type {
        Type(self.0 & 15 | (lanes.trailing_zeros() as u8) << 4)
    }
    #[inline]
    pub const fn scalar_bytes(self) -> u32 {
        [1, 1, 2, 4, 8, 4, 8, 8][(self.0 & 7) as usize]
    }
    #[inline]
    pub const fn bytes(self) -> u32 {
        self.scalar_bytes() * self.lanes()
    }
    /// Value bits of one lane (`b1` is 1 bit in a register, one 0/1 byte in memory).
    pub const fn scalar_bits(self) -> u32 {
        if self.0 & 15 == 0 { 1 } else { self.scalar_bytes() * 8 }
    }
    /// b1, i8..i64 (scalar or vector); `ptr` is not an int.
    #[inline]
    pub const fn is_int(self) -> bool {
        self.0 & 15 <= 4
    }
    #[inline]
    pub const fn is_float(self) -> bool {
        matches!(self.0 & 15, 5 | 6)
    }
    #[inline]
    pub const fn is_ptr(self) -> bool {
        self.0 == 7
    }
    /// Lives in a general-purpose register.
    #[inline]
    pub const fn is_gpr(self) -> bool {
        !self.is_vector() && !self.is_float()
    }
    pub const fn int_of_bytes(n: u32) -> Type {
        match n {
            1 => Type::I8,
            2 => Type::I16,
            4 => Type::I32,
            _ => Type::I64,
        }
    }
}

macro_rules! ops {
    ($(#[$m:meta])* $v:vis enum $name:ident { $($(#[$vm:meta])* $var:ident = $text:expr),* $(,)? }) => {
        $(#[$m])* #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)] #[repr(u8)]
        $v enum $name { $($(#[$vm])* $var),* }
        impl $name {
            pub const ALL: &'static [$name] = &[$($name::$var),*];
            pub fn name(self) -> &'static str { match self { $($name::$var => $text),* } }
            pub fn from_name(s: &str) -> Option<$name> { match s { $($text => Some($name::$var),)* _ => None } }
        }
        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str(self.name()) }
        }
    };
}

ops! {
    /// Integer ops wrap. Shift counts are masked to the lane width. `udiv/sdiv/urem/srem` by zero
    /// and `sdiv/srem` MIN/-1 are undefined: lowering emits `check`s unless the prover removed them.
    pub enum BinOp {
        Add = "add", Sub = "sub", Mul = "mul", UDiv = "udiv", SDiv = "sdiv", URem = "urem", SRem = "srem",
        And = "and", Or = "or", Xor = "xor", Shl = "shl", LShr = "lshr", AShr = "ashr", Rotl = "rotl", Rotr = "rotr",
        SMin = "smin", SMax = "smax", UMin = "umin", UMax = "umax",
        SAddSat = "saddsat", SSubSat = "ssubsat", UAddSat = "uaddsat", USubSat = "usubsat",
        /// High half of the double-width product.
        SMulHi = "smulhi", UMulHi = "umulhi",
        FAdd = "fadd", FSub = "fsub", FMul = "fmul", FDiv = "fdiv",
        /// minsd/maxsd semantics: if either operand is NaN, or both are zero, returns `b`.
        FMin = "fmin", FMax = "fmax", FCopysign = "fcopysign",
        /// Clears the bits of `b` out of `a`: `a & !b`.
        AndNot = "andnot",
    }
}
impl BinOp {
    pub fn is_float(self) -> bool {
        matches!(self, BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv | BinOp::FMin | BinOp::FMax | BinOp::FCopysign)
    }
    pub fn commutative(self) -> bool {
        use BinOp::*;
        matches!(self, Add | Mul | And | Or | Xor | SMin | SMax | UMin | UMax | SAddSat | UAddSat | SMulHi | UMulHi | FAdd | FMul)
    }
    pub fn associative(self) -> bool {
        use BinOp::*;
        matches!(self, Add | Mul | And | Or | Xor | SMin | SMax | UMin | UMax)
    }
    pub fn is_div(self) -> bool {
        matches!(self, BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem)
    }
}
ops! {
    /// `ctz`/`clz` of zero return the bit width.
    pub enum UnOp {
        Neg = "neg", Not = "not", Abs = "abs", Clz = "clz", Ctz = "ctz", Popcnt = "popcnt", Bswap = "bswap", Bitrev = "bitrev",
        FNeg = "fneg", FAbs = "fabs", FSqrt = "fsqrt", FFloor = "ffloor", FCeil = "fceil", FTrunc = "ftrunc", FRound = "fround",
        /// All-ones-lane masks to an i32 bit mask (vector operand, bit k = sign of lane k).
        MoveMask = "movemask",
    }
}
ops! {
    /// `fptosi/fptoui` saturate and map NaN to 0. All work lane-wise on vectors of equal lane count.
    pub enum CastOp {
        Zext = "zext", Sext = "sext", Trunc = "trunc", FpToSi = "fptosi", FpToUi = "fptoui", SiToFp = "sitofp", UiToFp = "uitofp",
        FpExt = "fpext", FpTrunc = "fptrunc", Bitcast = "bitcast", PtrToInt = "ptrtoint", IntToPtr = "inttoptr",
    }
}
ops! {
    pub enum Cc { Eq = "eq", Ne = "ne", Slt = "slt", Sle = "sle", Sgt = "sgt", Sge = "sge", Ult = "ult", Ule = "ule", Ugt = "ugt", Uge = "uge" }
}
impl Cc {
    pub fn negate(self) -> Cc {
        use Cc::*;
        match self { Eq => Ne, Ne => Eq, Slt => Sge, Sge => Slt, Sle => Sgt, Sgt => Sle, Ult => Uge, Uge => Ult, Ule => Ugt, Ugt => Ule }
    }
    /// Condition after swapping operands.
    pub fn swap(self) -> Cc {
        use Cc::*;
        match self { Eq => Eq, Ne => Ne, Slt => Sgt, Sgt => Slt, Sle => Sge, Sge => Sle, Ult => Ugt, Ugt => Ult, Ule => Uge, Uge => Ule }
    }
}
ops! {
    /// Float compares: `ne` is true on NaN, all others false. `uno` tests for NaN.
    pub enum Fcc { Eq = "oeq", Ne = "une", Lt = "olt", Le = "ole", Gt = "ogt", Ge = "oge", Ord = "ord", Uno = "uno" }
}
ops! {
    /// Overflow-aware arithmetic, used by `ck` (trap) and `ovf` (value + flag).
    pub enum CkOp { SAdd = "sadd", UAdd = "uadd", SSub = "ssub", USub = "usub", SMul = "smul", UMul = "umul" }
}
impl CkOp {
    pub fn wrapping(self) -> BinOp {
        match self {
            CkOp::SAdd | CkOp::UAdd => BinOp::Add,
            CkOp::SSub | CkOp::USub => BinOp::Sub,
            CkOp::SMul | CkOp::UMul => BinOp::Mul,
        }
    }
}
ops! { pub enum RedOp { Add = "add", Mul = "mul", And = "and", Or = "or", Xor = "xor", SMin = "smin", SMax = "smax", UMin = "umin", UMax = "umax", FAdd = "fadd", FMin = "fmin", FMax = "fmax" } }
ops! { pub enum RmwOp { Add = "add", Sub = "sub", And = "and", Or = "or", Xor = "xor", Xchg = "xchg" } }
ops! { pub enum Order { Relaxed = "relaxed", Acquire = "acquire", Release = "release", AcqRel = "acqrel", SeqCst = "seqcst" } }
ops! {
    pub enum TrapCode {
        Bounds = "bounds", Overflow = "overflow", DivZero = "divzero", Assert = "assert", Unreachable = "unreachable",
        Shift = "shift", Cast = "cast", StackOverflow = "stackoverflow", OutOfMemory = "oom", Expect = "expect", Panic = "panic",
    }
}
ops! { pub enum Hint { None = "", Likely = "likely", Unlikely = "unlikely" } }

/// Memory access attributes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Mem {
    pub align_log2: u8,
    pub flags: u8,
    /// `NONE` = may alias anything. See `Function::alias`.
    pub alias: AliasId,
}
impl Mem {
    pub const VOLATILE: u8 = 1;
    /// The location never changes while the function runs: loads may move freely past any store.
    pub const INVARIANT: u8 = 2;
    /// Address is known valid on every path of the function: the load may be speculated.
    pub const DEREF: u8 = 4;
    pub const NONTEMPORAL: u8 = 8;
    pub const fn align(bytes: u32) -> Mem {
        Mem { align_log2: bytes.trailing_zeros() as u8, flags: 0, alias: AliasId::NONE }
    }
    pub fn natural(ty: Type) -> Mem {
        Mem::align(ty.bytes())
    }
    pub fn with(mut self, flags: u8) -> Mem {
        self.flags |= flags;
        self
    }
    pub fn alias(mut self, a: AliasId) -> Mem {
        self.alias = a;
        self
    }
    pub fn has(self, f: u8) -> bool {
        self.flags & f != 0
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Callee {
    Func(FuncId),
    Indirect(Value, SigId),
}

/// One instruction. `Copy`; variable-length operands live in `Function::vals`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Inst {
    /// b1/i8..i64/ptr. Stored sign-extended from the type's width (b1 is 0 or 1).
    Iconst(Type, i64),
    /// Raw bits; f32 in the low 32.
    Fconst(Type, u64),
    /// Vector literal: `ty.bytes()` bytes in `Function::consts`.
    Vconst(Type, ConstId),
    GlobalAddr(GlobalId, i32),
    FuncAddr(FuncId),
    SlotAddr(Slot, i32),
    /// Pointer to the per-thread runtime block.
    ThreadPtr,
    Bin(BinOp, Value, Value),
    Un(UnOp, Value),
    Cast(CastOp, Type, Value),
    /// Scalar ints/ptrs give `b1`; vectors give an all-ones/zero integer mask of the same shape.
    Cmp(Cc, Value, Value),
    /// Vectors give an integer mask vector with lanes of the same width.
    Fcmp(Fcc, Value, Value),
    /// `c ? a : b`. `c` is b1, or for vectors an integer mask vector of the same lane count and width.
    Select(Value, Value, Value),
    /// a * b + c, fused.
    Fma(Value, Value, Value),
    /// Traps with `Overflow` if the exact result does not fit.
    Ck(CkOp, Value, Value),
    /// Results: wrapped value, b1 overflow flag.
    Ovf(CkOp, Value, Value),
    /// Results: low, high 64 bits. `true` = signed.
    MulWide(bool, Value, Value),
    /// Traps unless the b1 operand is true.
    Check(Value, TrapCode),
    /// A proven fact; undefined behaviour if false. Never emits code.
    Assume(Value),
    /// base + index * scale + disp. `index` is i64 or NONE; scale is any positive u32.
    Addr { base: Value, index: Value, scale: u32, disp: i32 },
    Load(Type, Value, i32, Mem),
    /// value, ptr, offset
    Store(Value, Value, i32, Mem),
    /// dst, src, len(i64). Regions must not overlap.
    MemCopy(Value, Value, Value, u8),
    MemMove(Value, Value, Value, u8),
    /// dst, byte(i8), len(i64)
    MemSet(Value, Value, Value, u8),
    /// a, b, len -> b1 (bytes equal)
    MemEq(Value, Value, Value),
    /// a, b, len -> i32 (<0, 0, >0; unsigned bytes)
    MemCmp(Value, Value, Value),
    /// Infallible call. Fallible callees need the `Invoke` terminator.
    Call(Callee, List<Value>),
    Splat(Type, Value),
    Extract(Value, u8),
    Insert(Value, Value, u8),
    /// Lane indices (u8 each) in `consts`; index >= lanes selects from the second operand.
    /// The result has as many lanes as the mask has bytes.
    Shuffle(Value, Value, ConstId),
    /// pshufb: per 16-byte half, byte i = idx[i] & 0x80 ? 0 : a[idx[i] & 15].
    ShuffleBytes(Value, Value),
    Reduce(RedOp, Value),
    AtomicLoad(Type, Value, Order),
    AtomicStore(Value, Value, Order),
    AtomicRmw(RmwOp, Value, Value, Order),
    /// ptr, expected, new -> old, b1 success
    CmpXchg(Value, Value, Value, Order),
    Fence(Order),
    /// nr, up to 6 args; result i64.
    Syscall(List<Value>),
    Prefetch(Value),
    CycleCount,
    /// Opaque identity: blocks optimization (benchmarks).
    BlackBox(Value),
    /// Saves the callee-saved state and rsp to `*save`, switches rsp to `to`, passes `arg`.
    /// Returns the `arg` of whichever switch comes back.
    SwitchStack { save: Value, to: Value, arg: Value },
    /// Deleted; skipped by everything, removed by `Function::compact`.
    Nop,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Target {
    pub block: Block,
    pub args: List<Value>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    /// Block still under construction.
    None,
    Jump(Target),
    Br { cond: Value, then: Target, els: Target, hint: Hint },
    /// Integer switch; `cases` index `Function::cases`.
    Switch { val: Value, cases: List<(i64, Target)>, default: Target },
    Ret(List<Value>),
    /// Return on the error path (carry flag set, payload in return registers).
    Fail(List<Value>),
    /// Fallible call. `ok`'s block parameters are the callee's results followed by `ok.args`;
    /// `err`'s are the callee's error values followed by `err.args`.
    Invoke { callee: Callee, args: List<Value>, ok: Target, err: Target },
    /// Same signature (rets and errs) as the current function.
    TailCall(Callee, List<Value>),
    Trap(TrapCode),
    Unreachable,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Param {
    pub ty: Type,
    pub flags: u8,
    pub align_log2: u8,
    /// Bytes known dereferenceable for the whole call.
    pub deref: u32,
}
impl Param {
    /// No other pointer accesses this memory during the call (`mut`, `move`).
    pub const NOALIAS: u8 = 1;
    /// The pointee is not written during the call by anyone (plain borrows).
    pub const READONLY: u8 = 2;
    pub const NONNULL: u8 = 4;
    /// The service context pointer: pinned register, at most one per function.
    pub const CTX: u8 = 8;
    pub fn new(ty: Type) -> Param {
        Param { ty, flags: 0, align_log2: 0, deref: 0 }
    }
    pub fn has(self, f: u8) -> bool {
        self.flags & f != 0
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Sig {
    pub params: Vec<Param>,
    pub rets: Vec<Type>,
    /// `Some` = fallible; the error payload's registers.
    pub errs: Option<Vec<Type>>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValueData {
    pub ty: Type,
    pub def: Def,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Def {
    /// (instruction, result index)
    Inst(InstId, u32),
    /// (block, parameter index)
    Param(Block, u32),
}
#[derive(Clone, Copy, Debug)]
pub struct InstNode {
    pub op: Inst,
    /// Results are the contiguous values `first..first + count`.
    pub first: Value,
    pub count: u32,
}
impl InstNode {
    pub fn results(&self) -> impl Iterator<Item = Value> + use<> {
        (self.first.0..self.first.0.wrapping_add(self.count)).map(Value)
    }
}
#[derive(Clone, Debug)]
pub struct BlockData {
    pub params: Vec<Value>,
    pub insts: Vec<InstId>,
    pub term: Term,
    pub term_span: Span,
    pub cold: bool,
}
impl Default for BlockData {
    fn default() -> Self {
        BlockData { params: vec![], insts: vec![], term: Term::None, term_span: Span::NONE, cold: false }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotData {
    pub size: u32,
    pub align_log2: u8,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FuncAttrs {
    pub inline: Inline,
    /// No memory writes, no I/O, may still trap or diverge. From an empty `needs` clause and no `mut`.
    pub pure_: bool,
    pub cold: bool,
    /// Entry of a stack-switched task: codegen reports exact stack need.
    pub task_entry: bool,
    /// Keep even if unreferenced (entry point, runtime hooks).
    pub export: bool,
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Inline {
    #[default]
    Auto,
    Always,
    Never,
}

/// A function body. Everything it owns is local, so bodies are optimized and compiled in parallel.
#[derive(Clone, Debug, Default)]
pub struct Function {
    pub sig: Sig,
    pub attrs: FuncAttrs,
    /// Block 0 is the entry; its parameters are the function's parameters.
    pub blocks: IndexVec<Block, BlockData>,
    pub insts: IndexVec<InstId, InstNode>,
    pub spans: IndexVec<InstId, Span>,
    pub values: IndexVec<Value, ValueData>,
    pub vals: Pool<Value>,
    pub cases: Pool<(i64, Target)>,
    pub consts: IndexVec<ConstId, Box<[u8]>>,
    pub slots: IndexVec<Slot, SlotData>,
    /// Alias classes. `alias[a]` is the class's domain. Accesses whose classes share a domain
    /// but differ never overlap; anything else is unknown. The inliner re-bases domains.
    pub alias: IndexVec<AliasId, u32>,
}

#[derive(Clone, Debug)]
pub struct FuncDecl {
    pub name: String,
    pub sig: Sig,
    pub attrs: FuncAttrs,
    pub span: Span,
}
#[derive(Clone, Debug, Default)]
pub struct Global {
    pub name: String,
    pub data: Vec<u8>,
    /// Zero-filled bytes after `data`.
    pub zeroed: u64,
    pub align_log2: u8,
    /// Runtime-internal state only; user globals are always read-only.
    pub writable: bool,
    /// (offset, target, addend): 8-byte absolute addresses.
    pub relocs: Vec<(u32, Sym, i64)>,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Sym {
    Func(FuncId),
    Global(GlobalId),
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    pub decls: IndexVec<FuncId, FuncDecl>,
    /// Parallel to `decls`. `None` once dropped as unreachable.
    pub bodies: IndexVec<FuncId, Option<Function>>,
    pub globals: IndexVec<GlobalId, Global>,
    pub sigs: IndexVec<SigId, Sig>,
    /// Called by the runtime start stub with the initial stack pointer; must not return.
    pub entry: Option<FuncId>,
}

impl Module {
    pub fn declare(&mut self, name: impl Into<String>, sig: Sig, attrs: FuncAttrs) -> FuncId {
        self.bodies.push(None);
        self.decls.push(FuncDecl { name: name.into(), sig, attrs, span: Span::NONE })
    }
    pub fn define(&mut self, id: FuncId, f: Function) {
        self.decls[id].attrs = f.attrs;
        self.bodies[id] = Some(f);
    }
    pub fn callee_sig(&self, c: Callee) -> &Sig {
        match c {
            Callee::Func(f) => &self.decls[f].sig,
            Callee::Indirect(_, s) => &self.sigs[s],
        }
    }
    pub fn find(&self, name: &str) -> Option<FuncId> {
        self.decls.iter_enumerated().find(|(_, d)| d.name == name).map(|(i, _)| i)
    }
}

impl Inst {
    pub fn is_const(&self) -> bool {
        matches!(self, Inst::Iconst(..) | Inst::Fconst(..) | Inst::Vconst(..))
    }
    /// Must stay even if its results are unused.
    pub fn has_effect(&self) -> bool {
        use Inst::*;
        match self {
            Store(..) | MemCopy(..) | MemMove(..) | MemSet(..) | Call(..) | AtomicLoad(..) | AtomicStore(..)
            | AtomicRmw(..) | CmpXchg(..) | Fence(_) | Syscall(_) | Prefetch(_) | BlackBox(_) | SwitchStack { .. }
            | Check(..) | Ck(..) | Assume(_) | CycleCount => true,
            Load(_, _, _, m) => m.has(Mem::VOLATILE),
            _ => false,
        }
    }
    /// A pure function of its operands: may be CSE'd, hoisted (unless `may_ub`) and deleted.
    pub fn is_pure(&self) -> bool {
        use Inst::*;
        !self.has_effect() && !matches!(self, Load(..) | MemEq(..) | MemCmp(..) | Nop)
    }
    pub fn may_trap(&self) -> bool {
        matches!(self, Inst::Check(..) | Inst::Ck(..))
    }
    /// Undefined for some operands, so it must not be speculated without proof.
    pub fn may_ub(&self) -> bool {
        matches!(self, Inst::Bin(op, ..) if op.is_div()) || matches!(self, Inst::Load(_, _, _, m) if !m.has(Mem::DEREF)) || matches!(self, Inst::MemEq(..) | Inst::MemCmp(..))
    }
    pub fn reads_mem(&self) -> bool {
        use Inst::*;
        matches!(self, Load(..) | MemCopy(..) | MemMove(..) | MemEq(..) | MemCmp(..) | Call(..) | AtomicLoad(..) | AtomicRmw(..) | CmpXchg(..) | Syscall(_) | SwitchStack { .. } | Fence(_))
    }
    pub fn writes_mem(&self) -> bool {
        use Inst::*;
        matches!(self, Store(..) | MemCopy(..) | MemMove(..) | MemSet(..) | Call(..) | AtomicLoad(..) | AtomicStore(..) | AtomicRmw(..) | CmpXchg(..) | Syscall(_) | SwitchStack { .. } | Fence(_))
    }
}

impl Function {
    pub const ENTRY: Block = Block(0);
    #[inline]
    pub fn ty(&self, v: Value) -> Type {
        self.values[v].ty
    }
    #[inline]
    pub fn def_inst(&self, v: Value) -> Option<Inst> {
        match self.values[v].def {
            Def::Inst(i, _) => Some(self.insts[i].op),
            _ => None,
        }
    }
    pub fn as_iconst(&self, v: Value) -> Option<i64> {
        match self.def_inst(v) {
            Some(Inst::Iconst(_, c)) => Some(c),
            _ => None,
        }
    }
    pub fn add_block(&mut self) -> Block {
        self.blocks.push(BlockData::default())
    }
    pub fn add_param(&mut self, b: Block, ty: Type) -> Value {
        let n = self.blocks[b].params.len() as u32;
        let v = self.values.push(ValueData { ty, def: Def::Param(b, n) });
        self.blocks[b].params.push(v);
        v
    }
    /// Creates an instruction (not yet placed in a block) with results of the given types.
    pub fn make_inst(&mut self, op: Inst, results: &[Type], span: Span) -> InstId {
        let id = self.insts.next_id();
        let first = if results.is_empty() { Value::NONE } else { self.values.next_id() };
        for (n, &ty) in results.iter().enumerate() {
            self.values.push(ValueData { ty, def: Def::Inst(id, n as u32) });
        }
        self.insts.push(InstNode { op, first, count: results.len() as u32 });
        self.spans.push(span);
        id
    }
    /// The result types of `op`, or `None` for calls (which need the module's signatures).
    pub fn result_types(&self, op: &Inst) -> Option<ResultTys> {
        use Inst::*;
        let t = |v: Value| self.values[v].ty;
        Some(match *op {
            Iconst(ty, _) | Fconst(ty, _) | Vconst(ty, _) | Load(ty, ..) | Cast(_, ty, _) | Splat(ty, _) | AtomicLoad(ty, ..) => ResultTys::one(ty),
            GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | ThreadPtr | Addr { .. } => ResultTys::one(Type::PTR),
            Un(UnOp::MoveMask, _) | MemCmp(..) => ResultTys::one(Type::I32),
            Bin(_, a, _) | Un(_, a) | Fma(a, ..) | Ck(_, a, _) | Insert(a, ..) | ShuffleBytes(a, _) | BlackBox(a) => ResultTys::one(t(a)),
            Select(_, a, _) => ResultTys::one(t(a)),
            Cmp(_, a, _) | Fcmp(_, a, _) => {
                let a = t(a);
                ResultTys::one(if a.is_vector() { Type::int_of_bytes(a.scalar_bytes()).vec(a.lanes()) } else { Type::B1 })
            }
            Ovf(_, a, _) => ResultTys::two(t(a), Type::B1),
            MulWide(..) => ResultTys::two(Type::I64, Type::I64),
            MemEq(..) => ResultTys::one(Type::B1),
            Extract(a, _) | Reduce(_, a) => ResultTys::one(t(a).scalar()),
            Shuffle(a, _, m) => ResultTys::one(t(a).scalar().vec(self.consts[m].len() as u32)),
            AtomicRmw(_, _, v, _) => ResultTys::one(t(v)),
            CmpXchg(_, e, ..) => ResultTys::two(t(e), Type::B1),
            Syscall(_) | CycleCount | SwitchStack { .. } => ResultTys::one(Type::I64),
            Check(..) | Assume(_) | Store(..) | MemCopy(..) | MemMove(..) | MemSet(..) | AtomicStore(..) | Fence(_) | Prefetch(_) | Nop => ResultTys::none(),
            Call(..) => return None,
        })
    }
    pub fn operands(&self, op: &Inst, mut f: impl FnMut(Value)) {
        let mut op = *op;
        // `visit_direct` needs `&mut`; `op` is a copy so nothing is changed.
        let list = visit_direct(&mut op, |v| f(*v));
        if let Some(l) = list {
            self.vals[l].iter().for_each(|v| f(*v));
        }
    }
    pub fn term_operands(&self, t: &Term, mut f: impl FnMut(Value)) {
        let l = |l: List<Value>, f: &mut dyn FnMut(Value)| self.vals[l].iter().for_each(|v| f(*v));
        match *t {
            Term::Jump(t) => l(t.args, &mut f),
            Term::Br { cond, then, els, .. } => {
                f(cond);
                l(then.args, &mut f);
                l(els.args, &mut f);
            }
            Term::Switch { val, cases, default } => {
                f(val);
                for (_, t) in &self.cases[cases] {
                    l(t.args, &mut f);
                }
                l(default.args, &mut f);
            }
            Term::Ret(a) | Term::Fail(a) => l(a, &mut f),
            Term::Invoke { callee, args, ok, err } => {
                if let Callee::Indirect(v, _) = callee {
                    f(v);
                }
                l(args, &mut f);
                l(ok.args, &mut f);
                l(err.args, &mut f);
            }
            Term::TailCall(c, a) => {
                if let Callee::Indirect(v, _) = c {
                    f(v);
                }
                l(a, &mut f);
            }
            Term::None | Term::Trap(_) | Term::Unreachable => {}
        }
    }
    /// Rewrites every operand of instruction `i` in place. Operand lists are owned by exactly
    /// one instruction or terminator, so in-place mutation is safe; keep that invariant.
    pub fn map_operands(&mut self, i: InstId, mut f: impl FnMut(Value) -> Value) {
        let list = visit_direct(&mut self.insts[i].op, |v| *v = f(*v));
        if let Some(l) = list {
            self.vals[l].iter_mut().for_each(|v| *v = f(*v));
        }
    }
    pub fn map_term_operands(&mut self, b: Block, mut f: impl FnMut(Value) -> Value) {
        let Function { blocks, vals, cases, .. } = self;
        let mut l = |l: List<Value>, f: &mut dyn FnMut(Value) -> Value| vals[l].iter_mut().for_each(|v| *v = f(*v));
        match &mut blocks[b].term {
            Term::Jump(t) => l(t.args, &mut f),
            Term::Br { cond, then, els, .. } => {
                *cond = f(*cond);
                l(then.args, &mut f);
                l(els.args, &mut f);
            }
            Term::Switch { val, cases: c, default } => {
                *val = f(*val);
                for (_, t) in &cases[*c] {
                    l(t.args, &mut f);
                }
                l(default.args, &mut f);
            }
            Term::Ret(a) | Term::Fail(a) => l(*a, &mut f),
            Term::Invoke { callee, args, ok, err } => {
                if let Callee::Indirect(v, _) = callee {
                    *v = f(*v);
                }
                l(*args, &mut f);
                l(ok.args, &mut f);
                l(err.args, &mut f);
            }
            Term::TailCall(c, a) => {
                if let Callee::Indirect(v, _) = c {
                    *v = f(*v);
                }
                l(*a, &mut f);
            }
            Term::None | Term::Trap(_) | Term::Unreachable => {}
        }
    }
    pub fn successors(&self, b: Block, mut f: impl FnMut(Target)) {
        match self.blocks[b].term {
            Term::Jump(t) => f(t),
            Term::Br { then, els, .. } => {
                f(then);
                f(els);
            }
            Term::Switch { cases, default, .. } => {
                self.cases[cases].iter().for_each(|(_, t)| f(*t));
                f(default);
            }
            Term::Invoke { ok, err, .. } => {
                f(ok);
                f(err);
            }
            _ => {}
        }
    }
}

/// Applies `f` to every inline operand; returns the out-of-line operand list, if any.
fn visit_direct(op: &mut Inst, mut f: impl FnMut(&mut Value)) -> Option<List<Value>> {
    use Inst::*;
    match op {
        Iconst(..) | Fconst(..) | Vconst(..) | GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | ThreadPtr | Fence(_) | CycleCount | Nop => {}
        Bin(_, a, b) | Cmp(_, a, b) | Fcmp(_, a, b) | Ck(_, a, b) | Ovf(_, a, b) | MulWide(_, a, b) | Store(a, b, ..)
        | Insert(a, b, _) | Shuffle(a, b, _) | ShuffleBytes(a, b) | AtomicStore(a, b, _) | AtomicRmw(_, a, b, _) => {
            f(a);
            f(b);
        }
        Un(_, a) | Cast(_, _, a) | Check(a, _) | Assume(a) | Load(_, a, ..) | Splat(_, a) | Extract(a, _) | Reduce(_, a)
        | AtomicLoad(_, a, _) | Prefetch(a) | BlackBox(a) => f(a),
        Select(a, b, c) | Fma(a, b, c) | MemCopy(a, b, c, _) | MemMove(a, b, c, _) | MemSet(a, b, c, _) | MemEq(a, b, c)
        | MemCmp(a, b, c) | CmpXchg(a, b, c, _) | SwitchStack { save: a, to: b, arg: c } => {
            f(a);
            f(b);
            f(c);
        }
        Addr { base, index, .. } => {
            f(base);
            if index.is_some() {
                f(index);
            }
        }
        Call(c, l) => {
            if let Callee::Indirect(v, _) = c {
                f(v);
            }
            return Some(*l);
        }
        Syscall(l) => return Some(*l),
    }
    None
}

#[derive(Clone, Copy)]
pub struct ResultTys([Type; 2], u8);
impl ResultTys {
    fn none() -> Self {
        ResultTys([Type::B1; 2], 0)
    }
    fn one(a: Type) -> Self {
        ResultTys([a, Type::B1], 1)
    }
    fn two(a: Type, b: Type) -> Self {
        ResultTys([a, b], 2)
    }
    pub fn as_slice(&self) -> &[Type] {
        &self.0[..self.1 as usize]
    }
}

#[cfg(test)]
mod tests;
