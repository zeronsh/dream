use dream_ir::{Conv, Param, Sig, Type};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Reg(pub u8);
macro_rules! regs { ($($n:ident = $v:expr),*) => { impl Reg { $(pub const $n: Reg = Reg($v);)* } } }
regs!(
    X0 = 0, X1 = 1, X2 = 2, X3 = 3, X4 = 4, X5 = 5, X6 = 6, X7 = 7, X8 = 8, X9 = 9, X10 = 10, X11 = 11, X12 = 12, X13 = 13, X14 = 14, X15 = 15,
    X16 = 16, X17 = 17, X18 = 18, X19 = 19, X20 = 20, X21 = 21, X22 = 22, X23 = 23, X24 = 24, X25 = 25, X26 = 26, X27 = 27, X28 = 28, FP = 29, LR = 30,
    ZR = 31, SP = 31
);
impl Reg {
    pub const fn v(n: u8) -> Reg {
        Reg(32 + n)
    }
    pub const fn is_vec(self) -> bool {
        self.0 >= 32
    }
    pub const fn enc(self) -> u32 {
        self.0 as u32 & 31
    }
}
impl std::fmt::Debug for Reg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match (self.is_vec(), self.enc()) {
            (true, n) => write!(f, "v{n}"),
            (false, 31) => f.write_str("sp"),
            (false, n) => write!(f, "x{n}"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
pub struct RegSet(pub u64);
impl RegSet {
    pub const fn of(rs: &[Reg]) -> RegSet {
        let mut b = 0;
        let mut i = 0;
        while i < rs.len() {
            b |= 1 << rs[i].0;
            i += 1;
        }
        RegSet(b)
    }
    pub const fn has(self, r: Reg) -> bool {
        self.0 >> r.0 & 1 != 0
    }
    pub const fn union(self, o: RegSet) -> RegSet {
        RegSet(self.0 | o.0)
    }
    pub const fn minus(self, o: RegSet) -> RegSet {
        RegSet(self.0 & !o.0)
    }
}

const fn vecs<const N: usize>(numbers: [u8; N]) -> [Reg; N] {
    let mut out = [Reg(0); N];
    let mut i = 0;
    while i < N {
        out[i] = Reg::v(numbers[i]);
        i += 1;
    }
    out
}

pub const INT_ARGS: [Reg; 8] = [Reg::X0, Reg::X1, Reg::X2, Reg::X3, Reg::X4, Reg::X5, Reg::X6, Reg::X7];
pub const CHAIN_INT_ARGS: [Reg; Conv::CHAIN_WORDS] = [Reg::X19, Reg::X20, Reg::X21, Reg::X22, Reg::X23, Reg::X24, Reg::X25, Reg::X26, Reg::X0, Reg::X1, Reg::X2];
pub const VEC_ARGS: [Reg; 16] = vecs([0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23]);
pub const CTX: Reg = Reg::X28;
pub const THREAD: Reg = Reg::X27;
pub const SCRATCH: [Reg; 2] = [Reg::X16, Reg::X17];
pub const SAVED_PAIRS: [(Reg, Reg); 9] = [
    (Reg::X19, Reg::X20),
    (Reg::X21, Reg::X22),
    (Reg::X23, Reg::X24),
    (Reg::X25, Reg::X26),
    (THREAD, CTX),
    (Reg::v(8), Reg::v(9)),
    (Reg::v(10), Reg::v(11)),
    (Reg::v(12), Reg::v(13)),
    (Reg::v(14), Reg::v(15)),
];
pub const CALLEE_SAVED_INTS: RegSet = RegSet(0x3ff << 19 | 1 << 29);
pub const VECTORS: RegSet = RegSet(!0 << 32);
pub const CALLEE_SAVED_LOW_HALVES: RegSet = RegSet(0xff << (32 + 8));
pub const PRESERVED: RegSet = CALLEE_SAVED_INTS.union(CALLEE_SAVED_LOW_HALVES);
pub const CALLER_SAVED: RegSet = RegSet(!(CALLEE_SAVED_INTS.0 | 1 << 18 | 1 << 31));
pub const CHAINED: RegSet = RegSet(0xff << 19 | 1 << 28);
pub const fn clobbers(conv: Conv) -> RegSet {
    if matches!(conv, Conv::Chain) { RegSet(CALLER_SAVED.0 | CHAINED.0) } else { CALLER_SAVED }
}
pub const fn is_entered_by_c(conv: Conv) -> bool {
    matches!(conv, Conv::Aapcs | Conv::Apple)
}
pub const STACK_PAGE: u32 = 4096;
pub const TRAP: u32 = 0xd000;
pub const SWITCH_IMAGE: i32 = 16;

pub const UNWIND_FRAME: u32 = 0x0400_0000;
pub const UNWIND_FRAMELESS: u32 = 0x0200_0000;
pub const UNWIND_PAIRS: [u32; 9] = [1, 2, 4, 8, 0x10, 0x100, 0x200, 0x400, 0x800];

pub const PART: u32 = 16;
pub const fn parts(ty: Type) -> u32 {
    if ty.bytes() > PART { ty.bytes() / PART } else { 1 }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Reg(Reg),
    Stack(u32),
}

#[derive(Clone, Copy, Default)]
pub struct Assigner {
    ints: usize,
    vecs: usize,
    pub stack: u32,
    conv: Conv,
}
impl Assigner {
    #[inline]
    pub fn of(conv: Conv) -> Assigner {
        Assigner { conv, ..Assigner::default() }
    }
    #[inline]
    pub fn part(&mut self, ty: Type) -> Place {
        self.part_in(ty, &INT_ARGS)
    }
    #[inline]
    fn part_in(&mut self, ty: Type, ints: &[Reg]) -> Place {
        debug_assert!(ty.bytes() <= PART);
        let (pool, n): (&[Reg], _) = if ty.is_gpr() { (ints, &mut self.ints) } else { (&VEC_ARGS, &mut self.vecs) };
        if *n < pool.len() {
            *n += 1;
            return Place::Reg(pool[*n - 1]);
        }
        let size = if ty.bytes() > 8 { 16 } else { 8 };
        self.stack = self.stack.next_multiple_of(size) + size;
        Place::Stack(self.stack - size)
    }
    #[inline]
    pub fn arg(&mut self, p: &Param) -> Place {
        if p.has(Param::CTX) {
            Place::Reg(CTX)
        } else if self.conv == Conv::Dream {
            self.part(p.ty)
        } else if self.conv == Conv::Chain {
            self.part_in(p.ty, &CHAIN_INT_ARGS)
        } else {
            self.arg_of_c(p)
        }
    }
    #[cold]
    fn arg_of_c(&mut self, p: &Param) -> Place {
        if p.has(Param::RESULT_ADDRESS) {
            return Place::Reg(Reg::X8);
        }
        let (pool, n) = if p.ty.is_gpr() { (&INT_ARGS[..], &mut self.ints) } else { (&VEC_ARGS[..8], &mut self.vecs) };
        if p.ty == Type::I64 && !p.has(Param::ON_STACK) && p.align_log2 == Param::EVEN_REGISTER {
            *n = n.next_multiple_of(2);
        }
        if !p.has(Param::ON_STACK)
            && let Some(&r) = pool.get(*n)
        {
            *n += 1;
            return Place::Reg(r);
        }
        let own = p.ty.bytes().max(p.align_on_stack());
        let size = if self.conv == Conv::Apple { own } else { own.max(8) };
        self.stack = self.stack.next_multiple_of(size) + p.ty.bytes().max(if self.conv == Conv::Apple { 1 } else { 8 });
        Place::Stack(self.stack - p.ty.bytes().max(if self.conv == Conv::Apple { 1 } else { 8 }))
    }
    #[inline]
    pub fn ret(&mut self, ty: Type) -> Place {
        self.part(ty)
    }
    pub fn stack_bytes(&self) -> u32 {
        self.stack.next_multiple_of(16)
    }
}
pub fn part_type(ty: Type) -> Type {
    if ty.bytes() > PART { ty.scalar().vec(PART / ty.scalar_bytes()) } else { ty }
}
pub fn fallible(s: &Sig) -> bool {
    s.errs.is_some()
}
