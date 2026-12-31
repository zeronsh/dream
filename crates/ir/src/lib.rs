
pub mod blocks;
pub mod build;
pub mod chosen;
pub mod cfg;
pub mod claims;
pub mod compact;
pub mod describe;
pub mod edit;
pub mod entries;
pub mod floats;
pub mod foreign;
pub mod legalize;
pub mod nest;
pub mod parse;
pub mod passed;
pub mod print;
pub mod scalar;
pub mod verify;

pub use build::Builder;
pub use legalize::ByMask;
use dream_base::{BitSet, IndexVec, List, Pool, Span, newtype_index};

pub const THREAD_BLOCK_WORDS: usize = 256;
pub const WRITE_WORD: i32 = 1;
pub const END_WORD: i32 = 2;
pub const OTHER_WORD: i32 = 3;
pub const MIDDLE_WORD: i32 = 4;
pub const CURRENT_WORD: i32 = 6;
pub const SCRATCH_START_WORD: i32 = 11;
pub const STACK_WORD: i32 = 17;
pub const RESUMED: &str = ".resumed";
pub const FOR_SIZE: &str = "rt.for_size";
pub const FIRST_CALL: &str = "called.first";
pub const ENTERED_BY_C: &str = "rt.entered_by_c";
pub const TOLD_AT_THE_END: [&str; 2] = [FOR_SIZE, ENTERED_BY_C];

newtype_index!(pub struct FuncId, "@");
newtype_index!(pub struct GlobalId, "g");
newtype_index!(pub struct SigId, "sig");
newtype_index!(pub struct Block, "b");
newtype_index!(pub struct Value, "v");
newtype_index!(pub struct InstId, "i");
newtype_index!(pub struct Slot, "s");
newtype_index!(pub struct AliasId, "a");
newtype_index!(pub struct ConstId, "c");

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
    pub const PTR32: Type = Type(8);
    pub const NAMES: [&'static str; 9] = ["b1", "i8", "i16", "i32", "i64", "f32", "f64", "ptr", "ptr32"];
    pub const MAX_BYTES: u32 = 64;
    pub const MAX_PASSED_BYTES: u32 = 32;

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
    #[inline]
    pub const fn vec(self, lanes: u32) -> Type {
        Type(self.0 & 15 | (lanes.trailing_zeros() as u8) << 4)
    }
    #[inline]
    pub const fn scalar_bytes(self) -> u32 {
        (0x8000_0004_8848_4211u64 >> ((self.0 & 15) * 4) & 15) as u32
    }
    #[inline]
    pub const fn bytes(self) -> u32 {
        self.scalar_bytes() << (self.0 >> 4)
    }
    #[inline]
    pub const fn scalar_bits(self) -> u32 {
        if self.0 & 15 == 0 { 1 } else { self.scalar_bytes() * 8 }
    }
    #[inline]
    pub const fn mask(self) -> Type {
        Type(Type::int_of_bytes(self.scalar_bytes()).0 | self.0 & 0xf0)
    }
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
        self.0 == 7 || self.0 == 8
    }
    #[inline]
    pub const fn is_gpr(self) -> bool {
        self.0 < 9 && 0b1_1001_1111 >> self.0 & 1 != 0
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
    pub enum BinOp {
        Add = "add", Sub = "sub", Mul = "mul", UDiv = "udiv", SDiv = "sdiv", URem = "urem", SRem = "srem",
        And = "and", Or = "or", Xor = "xor", Shl = "shl", LShr = "lshr", AShr = "ashr", Rotl = "rotl", Rotr = "rotr",
        SMin = "smin", SMax = "smax", UMin = "umin", UMax = "umax",
        SAddSat = "saddsat", SSubSat = "ssubsat", UAddSat = "uaddsat", USubSat = "usubsat",
        SMulHi = "smulhi", UMulHi = "umulhi",
        FAdd = "fadd", FSub = "fsub", FMul = "fmul", FDiv = "fdiv",
        FMin = "fmin", FMax = "fmax", FCopysign = "fcopysign",
        AndNot = "andnot",
    }
}
ops! {
    pub enum BlockOp { Copy = "copy", Move = "move", Fill = "fill", Same = "same", Order = "order" }
}
impl BinOp {
    #[inline]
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
    #[inline]
    pub fn is_div(self) -> bool {
        matches!(self, BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem)
    }
}
ops! {
    pub enum UnOp {
        Neg = "neg", Not = "not", Abs = "abs", Clz = "clz", Ctz = "ctz", Popcnt = "popcnt", Bswap = "bswap", Bitrev = "bitrev",
        FNeg = "fneg", FAbs = "fabs", FSqrt = "fsqrt", FFloor = "ffloor", FCeil = "fceil", FTrunc = "ftrunc", FRound = "fround",
        MoveMask = "movemask",
    }
}
ops! {
    pub enum CastOp {
        Zext = "zext", Sext = "sext", Trunc = "trunc", FpToSi = "fptosi", FpToUi = "fptoui", SiToFp = "sitofp", UiToFp = "uitofp",
        FpExt = "fpext", FpTrunc = "fptrunc", Bitcast = "bitcast", PtrToInt = "ptrtoint", IntToPtr = "inttoptr",
        Exact = "exact",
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
    pub fn unsigned(self) -> Cc {
        use Cc::*;
        match self { Slt => Ult, Sle => Ule, Sgt => Ugt, Sge => Uge, cc => cc }
    }
    pub fn swap(self) -> Cc {
        use Cc::*;
        match self { Eq => Eq, Ne => Ne, Slt => Sgt, Sgt => Slt, Sle => Sge, Sge => Sle, Ult => Ugt, Ugt => Ult, Ule => Uge, Uge => Ule }
    }
    pub fn holds(self, a: i64, b: i64) -> bool {
        use Cc::*;
        let (x, y) = (a as u64, b as u64);
        match self { Eq => a == b, Ne => a != b, Slt => a < b, Sle => a <= b, Sgt => a > b, Sge => a >= b, Ult => x < y, Ule => x <= y, Ugt => x > y, Uge => x >= y }
    }
    pub fn other_sign(self) -> Cc {
        use Cc::*;
        match self { Eq => Eq, Ne => Ne, Slt => Ult, Ult => Slt, Sle => Ule, Ule => Sle, Sgt => Ugt, Ugt => Sgt, Sge => Uge, Uge => Sge }
    }
}
ops! {
    pub enum Fcc { Eq = "oeq", Ne = "une", Lt = "olt", Le = "ole", Gt = "ogt", Ge = "oge", Ord = "ord", Uno = "uno" }
}
ops! {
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
ops! {
    pub enum DigestOp {
        ClmulLow = "clmullow", ClmulHigh = "clmulhigh", Crc32c = "crc32c", ShaMsg1 = "shamsg1", ShaMsg2 = "shamsg2",
        AesEnc = "aesenc", AesEncLast = "aesenclast", AesDec = "aesdec", AesDecLast = "aesdeclast",
        AesKeyed = "aeskeyed", AesKeyedLast = "aeskeyedlast", AesUnkeyed = "aesunkeyed", AesUnkeyedLast = "aesunkeyedlast",
        ExtractBits = "extractbits", DepositBits = "depositbits", MulLow52 = "mullow52", MulHigh52 = "mulhigh52",
        Sha512Msg1 = "sha512msg1", PackLanes = "packlanes",
    }
}
ops! { pub enum ShaOp { Rounds = "rounds", Hash = "hash", HashSecond = "hashsecond", Schedule = "schedule", Hash512 = "hash512", HashSecond512 = "hashsecond512", Schedule512 = "schedule512" } }
impl ShaOp {
    pub fn words(self) -> Type {
        match self {
            ShaOp::Rounds | ShaOp::Hash | ShaOp::HashSecond | ShaOp::Schedule => Type::I32.vec(4),
            ShaOp::Hash512 | ShaOp::HashSecond512 | ShaOp::Schedule512 => Type::I64.vec(2),
        }
    }
}
impl DigestOp {
    pub fn takes(self, ty: Type) -> bool {
        use DigestOp::*;
        match self {
            Crc32c => ty == Type::I64,
            ExtractBits | DepositBits => ty == Type::I64 || ty == Type::I32,
            PackLanes => ty.is_vector() && matches!(ty.scalar(), Type::I32 | Type::I64 | Type::F32 | Type::F64),
            ClmulLow | ClmulHigh | MulLow52 | MulHigh52 => [2, 4, 8].iter().any(|n| ty == Type::I64.vec(*n)),
            ShaMsg1 | ShaMsg2 => ty == Type::I32.vec(4),
            Sha512Msg1 => ty == Type::I64.vec(2),
            AesEnc | AesEncLast | AesDec | AesDecLast => [16, 32, 64].iter().any(|n| ty == Type::I8.vec(*n)),
            AesKeyed | AesKeyedLast | AesUnkeyed | AesUnkeyedLast => ty == Type::I8.vec(16),
        }
    }
    pub fn second(self, ty: Type) -> Type {
        if self == DigestOp::PackLanes { ty.mask() } else { ty }
    }
}
impl RedOp {
    pub fn bin(self) -> BinOp {
        match self {
            RedOp::Add => BinOp::Add,
            RedOp::Mul => BinOp::Mul,
            RedOp::And => BinOp::And,
            RedOp::Or => BinOp::Or,
            RedOp::Xor => BinOp::Xor,
            RedOp::SMin => BinOp::SMin,
            RedOp::SMax => BinOp::SMax,
            RedOp::UMin => BinOp::UMin,
            RedOp::UMax => BinOp::UMax,
            RedOp::FAdd => BinOp::FAdd,
            RedOp::FMin => BinOp::FMin,
            RedOp::FMax => BinOp::FMax,
        }
    }
}
ops! {
    pub enum RmwOp {
        Add = "add", Sub = "sub", And = "and", Or = "or", Xor = "xor", Xchg = "xchg",
        SMin = "smin", SMax = "smax", UMin = "umin", UMax = "umax",
    }
}
impl RmwOp {
    pub const OF_PROCESSORS: &'static [RmwOp] = &[RmwOp::Add, RmwOp::Sub, RmwOp::And, RmwOp::Or, RmwOp::Xor, RmwOp::Xchg];
    pub fn chooses(self) -> Option<BinOp> {
        Some(match self {
            RmwOp::SMin => BinOp::SMin,
            RmwOp::SMax => BinOp::SMax,
            RmwOp::UMin => BinOp::UMin,
            RmwOp::UMax => BinOp::UMax,
            _ => return None,
        })
    }
}
ops! { pub enum Order { Relaxed = "relaxed", Acquire = "acquire", Release = "release", AcqRel = "acqrel", SeqCst = "seqcst" } }
ops! {
    pub enum TrapCode {
        Bounds = "bounds", Overflow = "overflow", DivZero = "divzero", Assert = "assert", Unreachable = "unreachable",
        Shift = "shift", Cast = "cast", StackOverflow = "stackoverflow", OutOfMemory = "oom", Expect = "expect", Panic = "panic", Unfit = "unfit",
    }
}
impl TrapCode {
    pub fn tells_its_place(self) -> bool {
        matches!(self, TrapCode::Assert | TrapCode::Unreachable | TrapCode::Expect | TrapCode::Panic)
    }
    pub fn reason(self) -> &'static str {
        match self {
            TrapCode::Bounds => "index out of bounds",
            TrapCode::Overflow => "integer overflow",
            TrapCode::DivZero => "division by zero",
            TrapCode::Assert => "assertion failed",
            TrapCode::Unreachable => "entered unreachable code",
            TrapCode::Shift => "shift amount out of range",
            TrapCode::Cast => "value does not fit the target type",
            TrapCode::StackOverflow => "stack overflow",
            TrapCode::OutOfMemory => "out of memory",
            TrapCode::Expect => "expected a value",
            TrapCode::Panic => "explicit panic",
            TrapCode::Unfit => "this processor has no fused multiply-add, which the program was compiled for",
        }
    }
}
ops! { pub enum Conv { Dream = "dream", SysV = "sysv", Win64 = "win64", Aapcs = "aapcs", Apple = "apple", Lp64d = "lp64d", System = "system", Wasm = "wasm", Chain = "chain", Interrupt = "interrupt" } }
impl Conv {
    pub const CHAIN_STACK: u32 = 256;
    pub const CHAIN_WORDS: usize = 11;
    pub const CHAIN_VECTORS: usize = 8;
    pub fn is_own(self) -> bool {
        matches!(self, Conv::Dream | Conv::Chain)
    }
    pub fn chains(params: &[Param]) -> bool {
        let (mut words, mut vectors, mut stack) = (0, 0, 0u32);
        for p in params {
            let (n, most) = if p.ty.is_gpr() { (&mut words, Conv::CHAIN_WORDS) } else { (&mut vectors, Conv::CHAIN_VECTORS) };
            *n += 1;
            if *n > most {
                let size = if p.ty.bytes() > 8 { 32 } else { 8 };
                stack = stack.next_multiple_of(size) + size;
            }
        }
        stack <= Conv::CHAIN_STACK
    }
}
impl Default for Conv {
    fn default() -> Conv {
        Conv::Dream
    }
}
pub const BLOCK_OF_INTERRUPTS_WORD: usize = 249;
pub const INTERRUPT_WORDS: usize = 250;
pub const HANDLERS_WORD: usize = 253;
pub fn gets_code_on_x86(line: u32) -> bool {
    matches!(line, 8 | 10..=14 | 17 | 21 | 29 | 30)
}
ops! {
    pub enum PrivilegedOp {
        In8 = "in8", In16 = "in16", In32 = "in32", Out8 = "out8", Out16 = "out16", Out32 = "out32",
        ReadControl = "readcr", WriteControl = "writecr", ReadSpecific = "rdmsr", WriteSpecific = "wrmsr",
        LoadInterrupts = "lidt", LoadSegments = "lgdt", LoadTask = "ltr", ForgetPage = "invlpg", CpuId = "cpuid",
        Allow = "sti", Forbid = "cli", ReadFlags = "pushf", Halt = "hlt", AllowAndHalt = "stihlt",
        ReadSystem = "mrs", WriteSystem = "msr", System = "sys", AllowOnArm = "daifclr", ForbidOnArm = "daifset",
        Wait = "wfi", SyncData = "dsb", OrderData = "dmb", SyncInstructions = "isb", CallHypervisor = "hvc", CallMonitor = "smc",
    }
}
impl PrivilegedOp {
    pub fn is_of_arm(self) -> bool {
        self >= PrivilegedOp::ReadSystem
    }
    pub fn takes(self) -> usize {
        use PrivilegedOp::*;
        match self {
            Out8 | Out16 | Out32 | WriteSpecific | CpuId | CallHypervisor | CallMonitor => 2,
            In8 | In16 | In32 | WriteControl | ReadSpecific | LoadInterrupts | LoadSegments | LoadTask | ForgetPage | WriteSystem | System => 1,
            ReadControl | Allow | Forbid | ReadFlags | Halt | AllowAndHalt | ReadSystem | AllowOnArm | ForbidOnArm | Wait | SyncData | OrderData | SyncInstructions => 0,
        }
    }
    pub fn gives(self) -> bool {
        use PrivilegedOp::*;
        matches!(self, In8 | In16 | In32 | ReadControl | ReadSpecific | CpuId | ReadFlags | ReadSystem | CallHypervisor | CallMonitor)
    }
}
ops! { pub enum Hint { None = "", Likely = "likely", Unlikely = "unlikely" } }

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(packed)]
pub struct Mem {
    pub align_log2: u8,
    pub flags: u16,
    pub alias: AliasId,
}
impl Mem {
    pub const VOLATILE: u16 = 1;
    pub const INVARIANT: u16 = 2;
    pub const DEREF: u16 = 4;
    pub const NONTEMPORAL: u16 = 8;
    pub const APART: u16 = 16;
    pub const AHEAD: u16 = 32;
    pub const HEADER: u16 = 64;
    pub const PLAIN: u16 = 128;
    pub const ONCE: u16 = 256;
    pub const ASKS: u16 = 512;
    pub const IS_WRITTEN: u16 = Mem::VOLATILE | Mem::ASKS;
    pub const IN_PAGE: u16 = Mem::AHEAD | Mem::PLAIN;
    pub const fn align(bytes: u32) -> Mem {
        Mem { align_log2: bytes.trailing_zeros() as u8, flags: 0, alias: AliasId::NONE }
    }
    pub fn natural(ty: Type) -> Mem {
        Mem::align(ty.bytes())
    }
    pub fn with(mut self, flags: u16) -> Mem {
        self.flags |= flags;
        self
    }
    pub fn alias(mut self, a: AliasId) -> Mem {
        self.alias = a;
        self
    }
    #[inline]
    pub fn has(self, f: u16) -> bool {
        self.flags & f != 0
    }
    pub fn claims_of_both(a: u16, b: u16) -> u16 {
        a & b | (a | b) & Mem::ONCE
    }
    #[inline]
    pub fn reads_beyond_in_page(self) -> bool {
        self.flags == Mem::IN_PAGE
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Callee {
    Func(FuncId),
    Indirect(Value, SigId),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Inst {
    Iconst(Type, i64),
    Fconst(Type, u64),
    Vconst(Type, ConstId),
    GlobalAddr(GlobalId, i32),
    FuncAddr(FuncId),
    SlotAddr(Slot, i32),
    ThreadPtr,
    Bin(BinOp, Value, Value),
    Un(UnOp, Value),
    Cast(CastOp, Type, Value),
    Cmp(Cc, Value, Value),
    Fcmp(Fcc, Value, Value),
    Select(Value, Value, Value),
    Fma(Value, Value, Value),
    Ck(CkOp, Value, Value),
    Ovf(CkOp, Value, Value),
    MulWide(bool, Value, Value),
    Carry(bool, Value, Value, Value),
    Check(Value, TrapCode),
    Assume(Value),
    Valid(Value, Value, u32),
    Addr { base: Value, index: Value, scale: u32, disp: i32 },
    Load(Type, Value, i32, Mem),
    Store(Value, Value, i32, Mem),
    MaskLoad(Type, Value, Value, i32, Mem),
    MaskStore(Value, Value, Value, i32, Mem),
    MemCopy(Value, Value, Value, u8),
    MemMove(Value, Value, Value, u8),
    MemSet(Value, Value, Value, u8),
    MemEq(Value, Value, Value),
    MemCmp(Value, Value, Value),
    Call(Callee, List<Value>),
    Splat(Type, Value),
    Extract(Value, u8),
    Insert(Value, Value, u8),
    Shuffle(Value, Value, ConstId),
    ShuffleBytes(Value, Value),
    Reduce(RedOp, Value),
    Digest(DigestOp, Value, Value),
    Sha(ShaOp, Value, Value, Value),
    AtomicLoad(Type, Value, Order),
    AtomicStore(Value, Value, Order),
    AtomicRmw(RmwOp, Value, Value, Order),
    CmpXchg(Value, Value, Value, Order),
    Fence(Order),
    Syscall(List<Value>),
    Privileged(PrivilegedOp, u32, Value, Value),
    Prefetch(Value),
    Pause,
    CycleCount,
    BlackBox(Value),
    SwitchStack { save: Value, to: Value, arg: Value, block: Value },
    Nop,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Target {
    pub block: Block,
    pub args: List<Value>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    None,
    Jump(Target),
    Br { cond: Value, then: Target, els: Target, hint: Hint },
    Switch { val: Value, cases: List<(i64, Target)>, default: Target },
    Ret(List<Value>),
    Fail(List<Value>),
    Invoke { callee: Callee, args: List<Value>, ok: Target, err: Target },
    TailCall(Callee, List<Value>),
    Trap(TrapCode),
    Unreachable,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Param {
    pub ty: Type,
    pub flags: u8,
    pub align_log2: u8,
    pub deref: u32,
    pub floats: u32,
}
impl Param {
    pub const NOALIAS: u8 = 1;
    pub const READONLY: u8 = 2;
    pub const NONNULL: u8 = 4;
    pub const CTX: u8 = 8;
    pub const UNSHARED: u8 = 16;
    pub const ON_STACK: u8 = 32;
    pub const EVEN_REGISTER: u8 = 4;
    pub const RESULT_ADDRESS: u8 = 64;
    pub const VECTOR_COUNT: u8 = 128;
    pub fn pointer_align_log2(self) -> u32 {
        if self.has(Param::ON_STACK) { 0 } else { self.align_log2 as u32 }
    }
    pub fn align_on_stack(self) -> u32 {
        if self.has(Param::ON_STACK) { 1 << self.align_log2 } else { 1 }
    }
    pub fn new(ty: Type) -> Param {
        Param { ty, flags: 0, align_log2: 0, deref: 0, floats: 0 }
    }
    pub fn floats_of(all: impl Iterator<Item = (u32, Type)>) -> u32 {
        all.fold(0, |set, (off, ty)| {
            let (first, size) = if ty == Type::F64 { (16, 8) } else { (0, 4) };
            set | if (ty == Type::F32 || ty == Type::F64) && off % size == 0 && off / size < 16 { 1 << (first + off / size) } else { 0 }
        })
    }
    pub fn known_floats(self) -> impl Iterator<Item = (u32, Type)> {
        (0..32).filter(move |k| self.floats >> k & 1 != 0).map(|k| if k < 16 { (4 * k, Type::F32) } else { (8 * (k - 16), Type::F64) })
    }
    #[inline]
    pub fn has(self, f: u8) -> bool {
        self.flags & f != 0
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
pub struct Sig {
    pub params: Vec<Param>,
    pub rets: Vec<Type>,
    pub errs: Option<Vec<Type>>,
    pub conv: Conv,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValueData {
    pub ty: Type,
    pub def: Def,
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Def {
    Inst(InstId, u32),
    Param(Block, u32),
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct InstNode {
    pub op: Inst,
    pub first: Value,
    pub count: u32,
}
impl InstNode {
    pub fn results(&self) -> impl Iterator<Item = Value> + use<> {
        (self.first.0..self.first.0.wrapping_add(self.count)).map(Value)
    }
}
#[derive(Clone, PartialEq, Debug)]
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
    pub lent: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AliasClass {
    pub domain: u32,
    pub class: u32,
    pub depth: u32,
    pub parent: AliasId,
    pub owned: bool,
    pub mapped: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FuncAttrs {
    pub inline: Inline,
    pub insists: bool,
    pub pure_: bool,
    pub cold: bool,
    pub task_entry: bool,
    pub own_stack: bool,
    pub newer: bool,
    pub scalar: bool,
    pub small: bool,
    pub export: bool,
    pub narrow: bool,
    pub near: bool,
    pub is_told_apart: bool,
    pub grows: u32,
    pub align_log2: u8,
    pub block: Option<BlockOp>,
    pub laws: Laws,
}
impl FuncAttrs {
    pub fn is_small(&self) -> bool {
        self.small || self.cold
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Laws {
    pub hold: u8,
    pub defined_alike: u8,
    pub identity: &'static [i64],
    pub name: u32,
    pub undoes: u32,
}
impl Laws {
    pub const NONE: Laws = Laws { hold: 0, defined_alike: 0, identity: &[], name: 0, undoes: 0 };
    pub const ASSOCIATIVE: u8 = 1;
    pub const COMMUTATIVE: u8 = 2;
    pub const IDEMPOTENT: u8 = 4;
    pub const LEFT_IDENTITY: u8 = 8;
    pub const RIGHT_IDENTITY: u8 = 16;
    pub const UNDOES: u8 = 32;
    pub const NAMES: [(u8, &'static str); 6] = [
        (Laws::ASSOCIATIVE, "associative"),
        (Laws::COMMUTATIVE, "commutative"),
        (Laws::IDEMPOTENT, "idempotent"),
        (Laws::LEFT_IDENTITY, "left_identity"),
        (Laws::RIGHT_IDENTITY, "right_identity"),
        (Laws::UNDOES, "undoes"),
    ];
    pub fn usable(self, wanted: u8, traps: bool) -> bool {
        wanted & !if traps { self.hold & self.defined_alike } else { self.hold } == 0
    }
}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Inline {
    #[default]
    Auto,
    Always,
    Never,
}

#[derive(Clone, PartialEq, Debug, Default)]
pub struct Function {
    pub sig: Sig,
    pub attrs: FuncAttrs,
    pub blocks: IndexVec<Block, BlockData>,
    pub insts: IndexVec<InstId, InstNode>,
    pub spans: IndexVec<InstId, Span>,
    pub values: IndexVec<Value, ValueData>,
    pub vals: Pool<Value>,
    pub cases: Pool<(i64, Target)>,
    pub consts: IndexVec<ConstId, Box<[u8]>>,
    pub slots: IndexVec<Slot, SlotData>,
    pub alias: IndexVec<AliasId, AliasClass>,
}

#[derive(Clone, Debug)]
pub struct FuncDecl {
    pub name: String,
    pub sig: Sig,
    pub attrs: FuncAttrs,
    pub span: Span,
    pub given: Vec<u8>,
}
impl FuncDecl {
    pub const BY_ORDER: u8 = u8::MAX;
}
#[derive(Clone, Debug, Default)]
pub struct Global {
    pub name: String,
    pub data: Vec<u8>,
    pub zeroed: u64,
    pub align_log2: u8,
    pub writable: bool,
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
    pub bodies: IndexVec<FuncId, Option<Function>>,
    pub globals: IndexVec<GlobalId, Global>,
    pub sigs: IndexVec<SigId, Sig>,
    pub entry: Option<FuncId>,
    pub narrow: bool,
    pub homes: Vec<FuncId>,
    pub image: Option<ImageShape>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InterruptAnswer {
    pub target: FuncId,
    pub code: bool,
    pub line: Option<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ImageShape {
    pub base: u64,
    pub stack: u64,
    pub interrupt_stack: u64,
    pub texts: u64,
    pub reports: bool,
}

pub const fn pointer(narrow: bool) -> Type {
    if narrow { Type::PTR32 } else { Type::PTR }
}

impl Module {
    pub fn pointer(&self) -> Type {
        pointer(self.narrow)
    }
    pub fn home(&self, f: FuncId) -> FuncId {
        self.homes.get(f.0 as usize).copied().unwrap_or(f)
    }
    pub fn declare(&mut self, name: impl Into<String>, sig: Sig, attrs: FuncAttrs) -> FuncId {
        let attrs = FuncAttrs { narrow: self.narrow, ..attrs };
        self.bodies.push(None);
        self.decls.push(FuncDecl { name: name.into(), sig, attrs, span: Span::NONE, given: vec![] })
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
    pub fn asks_a_mask(&self) -> bool {
        matches!(self, Inst::MaskLoad(..) | Inst::MaskStore(..) | Inst::Digest(DigestOp::PackLanes, ..))
    }
    pub fn has_effect(&self) -> bool {
        use Inst::*;
        match self {
            Store(..) | MaskStore(..) | MemCopy(..) | MemMove(..) | MemSet(..) | Call(..) | AtomicLoad(..) | AtomicStore(..)
            | AtomicRmw(..) | CmpXchg(..) | Fence(_) | Syscall(_) | Privileged(..) | Prefetch(_) | Pause | BlackBox(_) | SwitchStack { .. }
            | Check(..) | Ck(..) | Assume(_) | Valid(..) | CycleCount => true,
            Load(_, _, _, m) => m.has(Mem::VOLATILE),
            _ => false,
        }
    }
    pub fn is_pure(&self) -> bool {
        use Inst::*;
        !self.has_effect() && !matches!(self, Load(..) | MaskLoad(..) | MemEq(..) | MemCmp(..) | Nop)
    }
    pub fn may_trap(&self) -> bool {
        matches!(self, Inst::Check(..) | Inst::Ck(..))
    }
    pub fn may_ub(&self) -> bool {
        matches!(self, Inst::Bin(op, ..) if op.is_div()) || matches!(self, Inst::Cast(CastOp::Exact, ..)) || matches!(self, Inst::Load(.., m) | Inst::MaskLoad(.., m) if !m.has(Mem::DEREF)) || matches!(self, Inst::MemEq(..) | Inst::MemCmp(..) | Inst::Digest(..) | Inst::Sha(..))
    }
    pub fn reads_mem(&self) -> bool {
        use Inst::*;
        matches!(self, Load(..) | MaskLoad(..) | MemCopy(..) | MemMove(..) | MemEq(..) | MemCmp(..) | Call(..) | AtomicLoad(..) | AtomicRmw(..) | CmpXchg(..) | Syscall(_) | Privileged(..) | SwitchStack { .. } | Fence(_))
    }
    pub fn writes_mem(&self) -> bool {
        use Inst::*;
        matches!(self, Store(..) | MaskStore(..) | MemCopy(..) | MemMove(..) | MemSet(..) | Call(..) | AtomicLoad(..) | AtomicStore(..) | AtomicRmw(..) | CmpXchg(..) | Syscall(_) | Privileged(..) | SwitchStack { .. } | Fence(_))
    }
}

fn chain(classes: &IndexVec<AliasId, AliasClass>, a: AliasId) -> impl Iterator<Item = AliasClass> + '_ {
    std::iter::successors(classes.get(a).copied(), |c| classes.get(c.parent).copied())
}
pub fn classes_disjoint(classes: &IndexVec<AliasId, AliasClass>, a: AliasId, b: AliasId, loop_depth: u32) -> bool {
    let usable = |c: &AliasClass| c.depth < loop_depth.max(1);
    a != b && chain(classes, a).filter(usable).any(|x| chain(classes, b).any(|y| x.domain == y.domain && x.class != y.class))
}

impl Function {
    pub const ENTRY: Block = Block(0);
    pub const LARGEST_FRAME: u64 = (1 << 30) - (1 << 26);
    pub fn answers_interrupt(&self) -> Option<InterruptAnswer> {
        let [b] = &self.blocks.raw[..] else { return None };
        let (i, line) = match b.insts[..] {
            [i] => (i, None),
            [line, i] => match self.insts[line].op {
                Inst::Iconst(Type::I64, n) => (i, Some((self.insts[line].first, u32::try_from(n).ok()?))),
                _ => return None,
            },
            _ => return None,
        };
        let Inst::Call(Callee::Func(target), given) = self.insts[i].op else { return None };
        let word = |k: usize| self.sig.params.get(k).is_none_or(|p| p.ty == Type::I64 && p.flags == 0);
        let is_plain = (1..=2).contains(&b.params.len()) && word(0) && word(1) && self.sig.rets.is_empty();
        let gives = self.vals[given].iter().eq(b.params.iter().chain(line.iter().map(|l| &l.0)));
        let returns = match b.term {
            Term::Ret(l) if l.is_empty() => true,
            Term::Unreachable => false,
            _ => return None,
        };
        (is_plain && gives && line.is_some() != returns).then_some(InterruptAnswer { target, code: b.params.len() > 1, line: line.map(|l| l.1) })
    }
    pub fn frame_never_fits(&self) -> bool {
        self.slots.iter().map(|s| s.size as u64 + (1 << s.align_log2)).sum::<u64>() > Self::LARGEST_FRAME
    }
    pub fn overflowing(&self) -> Function {
        let mut f = Function { sig: self.sig.clone(), attrs: self.attrs.clone(), ..Function::default() };
        let entry = &self.blocks[Self::ENTRY];
        let b = f.add_block();
        for &p in &entry.params {
            f.add_param(b, self.ty(p));
        }
        f.blocks[b].term = Term::Trap(TrapCode::StackOverflow);
        f.blocks[b].term_span = entry.term_span;
        f
    }
    pub fn pointer(&self) -> Type {
        pointer(self.attrs.narrow)
    }
    pub fn wrapped(&self, distance: i64) -> i64 {
        if self.attrs.narrow { distance as i32 as i64 } else { distance }
    }
    pub fn counts_in_words(&self) -> bool {
        self.attrs.narrow || self.attrs.near
    }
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
    pub fn holds_whole_lanes(&self, v: Value, most: u32) -> bool {
        let ty = self.ty(v);
        most > 0
            && ty.scalar() != Type::B1
            && match self.def_inst(v) {
                Some(Inst::Cmp(..) | Inst::Fcmp(..)) => true,
                Some(Inst::Vconst(_, c)) => self.consts[c].chunks(ty.scalar_bytes() as usize).all(|lane| lane.iter().all(|b| *b == 0) || lane.iter().all(|b| *b == 255)),
                Some(Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot, x, y)) => self.holds_whole_lanes(x, most - 1) && self.holds_whole_lanes(y, most - 1),
                Some(Inst::Un(UnOp::Not, x) | Inst::Cast(CastOp::Sext | CastOp::Trunc, _, x)) => self.holds_whole_lanes(x, most - 1),
                Some(Inst::Cast(CastOp::Bitcast, _, x)) => self.ty(x).lanes() <= ty.lanes() && self.holds_whole_lanes(x, most - 1),
                Some(Inst::Shuffle(x, y, _)) => self.holds_whole_lanes(x, most - 1) && (x == y || self.holds_whole_lanes(y, most - 1)),
                Some(Inst::Select(c, x, y)) => self.ty(c).is_vector() && self.holds_whole_lanes(x, most - 1) && self.holds_whole_lanes(y, most - 1),
                _ => false,
            }
    }
    pub fn as_iconst(&self, v: Value) -> Option<i64> {
        match self.def_inst(v) {
            Some(Inst::Iconst(_, c)) => Some(c),
            _ => None,
        }
    }
    pub fn add_alias(&mut self, domain: u32) -> AliasId {
        let class = self.alias.len() as u32;
        self.alias.push(AliasClass { domain, class, depth: 0, parent: AliasId::NONE, owned: false, mapped: false })
    }
    pub fn alias_chain(&self, a: AliasId) -> impl Iterator<Item = AliasClass> + '_ {
        chain(&self.alias, a)
    }
    pub fn shared_alias(&self, a: AliasId, b: AliasId) -> AliasId {
        let of_both = |x: AliasId| self.alias_chain(x).all(|c| self.alias_chain(b).any(|d| AliasClass { parent: AliasId::NONE, ..c } == AliasClass { parent: AliasId::NONE, ..d }));
        if a == b { a } else { std::iter::successors(Some(a), |x| self.alias.get(*x).map(|c| c.parent)).find(|x| of_both(*x)).unwrap_or(AliasId::NONE) }
    }
    pub fn alias_disjoint(&self, a: AliasId, b: AliasId, loop_depth: u32) -> bool {
        classes_disjoint(&self.alias, a, b, loop_depth)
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
    pub fn result_types(&self, op: &Inst) -> Option<ResultTys> {
        use Inst::*;
        let t = |v: Value| self.values[v].ty;
        Some(match *op {
            Iconst(ty, _) | Fconst(ty, _) | Vconst(ty, _) | Load(ty, ..) | MaskLoad(ty, ..) | Cast(_, ty, _) | Splat(ty, _) | AtomicLoad(ty, ..) => ResultTys::one(ty),
            GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | ThreadPtr | Addr { .. } => ResultTys::one(self.pointer()),
            Un(UnOp::MoveMask, a) => ResultTys::one(if t(a).lanes() > 32 { Type::I64 } else { Type::I32 }),
            MemCmp(..) => ResultTys::one(Type::I32),
            Bin(_, a, _) | Un(_, a) | Fma(a, ..) | Ck(_, a, _) | Insert(a, ..) | ShuffleBytes(a, _) | Digest(_, a, _) | Sha(_, a, ..) | BlackBox(a) => ResultTys::one(t(a)),
            Select(_, a, _) => ResultTys::one(t(a)),
            Cmp(_, a, _) | Fcmp(_, a, _) => {
                let a = t(a);
                ResultTys::one(if a.is_vector() { a.mask() } else { Type::B1 })
            }
            Ovf(_, a, _) => ResultTys::two(t(a), Type::B1),
            MulWide(..) => ResultTys::two(Type::I64, Type::I64),
            Carry(..) => ResultTys::two(Type::I64, Type::B1),
            MemEq(..) => ResultTys::one(Type::B1),
            Extract(a, _) | Reduce(_, a) => ResultTys::one(t(a).scalar()),
            Shuffle(a, _, m) => ResultTys::one(t(a).scalar().vec(self.consts[m].len() as u32)),
            AtomicRmw(_, _, v, _) => ResultTys::one(t(v)),
            CmpXchg(_, e, ..) => ResultTys::two(t(e), Type::B1),
            Syscall(_) | Privileged(..) | CycleCount | SwitchStack { .. } => ResultTys::one(Type::I64),
            Check(..) | Assume(_) | Valid(..) | Store(..) | MaskStore(..) | MemCopy(..) | MemMove(..) | MemSet(..) | AtomicStore(..) | Fence(_) | Prefetch(_) | Pause | Nop => ResultTys::none(),
            Call(..) => return None,
        })
    }
    #[inline(always)]
    pub fn operands(&self, op: &Inst, mut f: impl FnMut(Value)) {
        let mut op = *op;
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
    pub fn makes_wide(&self, b: Block) -> bool {
        let is_wide = |v: Value| self.values[v].ty.bytes() > 16;
        let b = &self.blocks[b];
        b.params.iter().any(|v| is_wide(*v))
            || b.insts.iter().map(|i| &self.insts[*i]).any(|i| {
                matches!(i.op, Inst::MemCopy(..) | Inst::MemMove(..) | Inst::MemSet(..) | Inst::MemEq(..) | Inst::MemCmp(..) | Inst::SwitchStack { .. }) || i.results().any(is_wide)
            })
    }
    fn calls_wide(&self, m: &Module, b: Block) -> bool {
        let is_own = |c: Callee| m.callee_sig(c).conv.is_own();
        let b = &self.blocks[b];
        matches!(b.term, Term::Invoke { callee, .. } | Term::TailCall(callee, _) if is_own(callee))
            || b.insts.iter().any(|i| matches!(self.insts[*i].op, Inst::Call(c, _) if is_own(c)))
    }
    pub fn may_leave_wide(&self, m: &Module, also: &[Block]) -> BitSet {
        let mut wide = BitSet::new(self.blocks.len());
        let mut left: Vec<Block> = self.blocks.ids().filter(|b| self.makes_wide(*b) || self.calls_wide(m, *b)).chain(also.iter().copied()).collect();
        for b in &left {
            wide.insert(b.0 as usize);
        }
        while let Some(b) = left.pop() {
            self.successors(b, |t| {
                if wide.insert(t.block.0 as usize) {
                    left.push(t.block);
                }
            });
        }
        wide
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

#[inline(always)]
pub fn visit_direct(op: &mut Inst, mut f: impl FnMut(&mut Value)) -> Option<List<Value>> {
    use Inst::*;
    match op {
        Iconst(..) | Fconst(..) | Vconst(..) | GlobalAddr(..) | FuncAddr(_) | SlotAddr(..) | ThreadPtr | Fence(_) | CycleCount | Pause | Nop => {}
        Bin(_, a, b) | Cmp(_, a, b) | Fcmp(_, a, b) | Ck(_, a, b) | Ovf(_, a, b) | MulWide(_, a, b) | Store(a, b, ..) | MaskLoad(_, a, b, ..)
        | Insert(a, b, _) | Shuffle(a, b, _) | ShuffleBytes(a, b) | Digest(_, a, b) | AtomicStore(a, b, _) | AtomicRmw(_, a, b, _) | Valid(a, b, _) | Privileged(_, _, a, b) => {
            f(a);
            f(b);
        }
        Un(_, a) | Cast(_, _, a) | Check(a, _) | Assume(a) | Load(_, a, ..) | Splat(_, a) | Extract(a, _) | Reduce(_, a)
        | AtomicLoad(_, a, _) | Prefetch(a) | BlackBox(a) => f(a),
        Select(a, b, c) | Fma(a, b, c) | Carry(_, a, b, c) | Sha(_, a, b, c) | MaskStore(a, b, c, ..) | MemCopy(a, b, c, _) | MemMove(a, b, c, _) | MemSet(a, b, c, _) | MemEq(a, b, c)
        | MemCmp(a, b, c) | CmpXchg(a, b, c, _) => {
            f(a);
            f(b);
            f(c);
        }
        SwitchStack { save, to, arg, block } => {
            f(save);
            f(to);
            f(arg);
            if block.is_some() {
                f(block);
            }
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
