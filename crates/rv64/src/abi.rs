use dream_ir::{Conv, Param, Type};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Reg(pub u8);
macro_rules! regs { ($($n:ident = $v:expr),*) => { impl Reg { $(pub const $n: Reg = Reg($v);)* } } }
regs!(
    ZERO = 0, RA = 1, SP = 2, GP = 3, TP = 4, T0 = 5, T1 = 6, T2 = 7, S0 = 8, S1 = 9, A0 = 10, A1 = 11, A2 = 12, A3 = 13, A4 = 14, A5 = 15,
    A6 = 16, A7 = 17, S2 = 18, S3 = 19, S4 = 20, S5 = 21, S6 = 22, S7 = 23, S8 = 24, S9 = 25, S10 = 26, S11 = 27, T3 = 28, T4 = 29, T5 = 30, T6 = 31
);
impl Reg {
    pub const fn f(n: u8) -> Reg {
        Reg(32 + n)
    }
    pub const fn v(n: u8) -> Reg {
        Reg(64 + n)
    }
    pub const fn is_float(self) -> bool {
        self.0 >> 5 == 1
    }
    pub const fn is_vector(self) -> bool {
        self.0 >= 64
    }
    pub const fn enc(self) -> u32 {
        self.0 as u32 & 31
    }
}
impl std::fmt::Debug for Reg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{}", ['x', 'f', 'v'][self.0 as usize / 32], self.enc())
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

const fn floats<const N: usize>(numbers: [u8; N]) -> [Reg; N] {
    let mut out = [Reg(0); N];
    let mut i = 0;
    while i < N {
        out[i] = Reg::f(numbers[i]);
        i += 1;
    }
    out
}
const fn vectors() -> [Reg; 16] {
    let mut out = [Reg(0); 16];
    let mut i = 0;
    while i < 16 {
        out[i] = Reg::v(8 + i as u8);
        i += 1;
    }
    out
}

pub const FAILED: Reg = Reg::A5;
pub const INT_ARGS: [Reg; 8] = [Reg::A0, Reg::A1, Reg::A2, Reg::A3, Reg::A4, Reg::A6, Reg::A7, Reg::A5];
pub const INT_RESULTS: [Reg; 8] = [Reg::A0, Reg::A1, Reg::A2, Reg::A3, Reg::A4, Reg::A6, Reg::A7, Reg::T1];
pub const C_INT_ARGS: [Reg; 8] = [Reg::A0, Reg::A1, Reg::A2, Reg::A3, Reg::A4, Reg::A5, Reg::A6, Reg::A7];
pub const CHAIN_STACK: u32 = (Conv::CHAIN_STACK + 32 * Conv::CHAIN_VECTORS as u32 + 8).next_multiple_of(16);
pub const CHAIN_INT_ARGS: [Reg; Conv::CHAIN_WORDS] = [Reg::S1, Reg::S2, Reg::S3, Reg::S4, Reg::S5, Reg::S6, Reg::S7, Reg::S8, Reg::A0, Reg::A1, Reg::A2];
pub const FLOAT_ARGS: [Reg; 16] = floats([10, 11, 12, 13, 14, 15, 16, 17, 0, 1, 2, 3, 4, 5, 6, 7]);
pub const VECTOR: u32 = 16;
pub const VECTOR_ARGS: [Reg; 16] = vectors();
pub const CTX: Reg = Reg::S10;
pub const THREAD: Reg = Reg::S11;
pub const FRAME: Reg = Reg::S0;
pub const SCRATCH: [Reg; 2] = [Reg::T5, Reg::T6];
pub const FLOAT_SCRATCH: Reg = Reg::f(31);
pub const SAVED_INTS: [Reg; 12] = [Reg::S0, Reg::S1, Reg::S2, Reg::S3, Reg::S4, Reg::S5, Reg::S6, Reg::S7, Reg::S8, Reg::S9, Reg::S10, Reg::S11];
pub const SAVED_FLOATS: [Reg; 12] = floats([8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]);
pub const CALLEE_SAVED_INTS: RegSet = RegSet::of(&SAVED_INTS);
pub const CALLEE_SAVED_FLOATS: RegSet = RegSet::of(&SAVED_FLOATS);
const NEVER_WRITTEN: RegSet = RegSet::of(&[Reg::ZERO, Reg::SP, Reg::GP, Reg::TP]);
pub const CALLER_SAVED: RegSet = RegSet(!(CALLEE_SAVED_INTS.0 | CALLEE_SAVED_FLOATS.0 | NEVER_WRITTEN.0));
pub const CHAINED: RegSet = RegSet::of(&[Reg::S1, Reg::S2, Reg::S3, Reg::S4, Reg::S5, Reg::S6, Reg::S7, Reg::S8, CTX]);
pub const fn clobbers(conv: Conv) -> RegSet {
    if matches!(conv, Conv::Chain) { RegSet(CALLER_SAVED.0 | CHAINED.0) } else { CALLER_SAVED }
}
pub const fn is_entered_by_c(conv: Conv) -> bool {
    matches!(conv, Conv::Lp64d)
}
pub const SOME_VECTORS: u64 = 1;
pub const FLOATS: RegSet = RegSet(0xffff_ffff << 32);
pub const STACK_PAGE: u32 = 4096;
pub const SWITCH_IMAGE: i32 = 192;
pub const SWITCHED_INTS: [Reg; 11] = [Reg::S0, Reg::S1, Reg::S2, Reg::S3, Reg::S4, Reg::S5, Reg::S6, Reg::S7, Reg::S8, Reg::S9, CTX];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Reg(Reg),
    Stack(u32),
}

#[derive(Clone, Copy, Default)]
pub struct Assigner {
    ints: usize,
    floats: usize,
    vectors: usize,
    pub stack: u32,
    conv: Conv,
}
impl Assigner {
    #[inline]
    pub fn of(conv: Conv) -> Assigner {
        Assigner { conv, ..Assigner::default() }
    }
    #[inline]
    fn next(&mut self, ty: Type, ints: &[Reg]) -> Place {
        if ty.is_vector() {
            return self.vector(ty.bytes());
        }
        let (pool, n): (&[Reg], _) = if ty.is_gpr() { (ints, &mut self.ints) } else { (&FLOAT_ARGS, &mut self.floats) };
        if *n < pool.len() {
            *n += 1;
            return Place::Reg(pool[*n - 1]);
        }
        self.on_stack()
    }
    #[cold]
    fn vector(&mut self, bytes: u32) -> Place {
        debug_assert!(bytes <= VECTOR, "a vector of {bytes} bytes was not split");
        if self.vectors < VECTOR_ARGS.len() {
            self.vectors += 1;
            return Place::Reg(VECTOR_ARGS[self.vectors - 1]);
        }
        self.stack = self.stack.next_multiple_of(VECTOR) + VECTOR;
        Place::Stack(self.stack - VECTOR)
    }
    fn on_stack(&mut self) -> Place {
        self.stack += 8;
        Place::Stack(self.stack - 8)
    }
    #[inline]
    pub fn arg(&mut self, p: &Param) -> Place {
        if p.has(Param::CTX) {
            return Place::Reg(CTX);
        }
        match self.conv {
            Conv::Dream => self.next(p.ty, &INT_ARGS),
            Conv::Chain => self.next(p.ty, &CHAIN_INT_ARGS),
            _ => self.arg_of_c(p),
        }
    }
    #[cold]
    fn arg_of_c(&mut self, p: &Param) -> Place {
        if p.has(Param::ON_STACK) {
            if p.align_log2 == 4 {
                self.stack = self.stack.next_multiple_of(16);
            }
            return self.on_stack();
        }
        if !p.ty.is_gpr() {
            assert!(self.floats < 8, "numbers without a register of their own are words");
            self.floats += 1;
            return Place::Reg(FLOAT_ARGS[self.floats - 1]);
        }
        if p.ty == Type::I64 && p.align_log2 == Param::EVEN_REGISTER {
            self.ints = self.ints.next_multiple_of(2);
        }
        if self.ints < 8 {
            self.ints += 1;
            return Place::Reg(C_INT_ARGS[self.ints - 1]);
        }
        self.on_stack()
    }
    #[inline]
    pub fn ret(&mut self, ty: Type) -> Place {
        if matches!(self.conv, Conv::Dream | Conv::Chain) { self.next(ty, &INT_RESULTS) } else { self.next(ty, &C_INT_ARGS) }
    }
    pub fn stack_bytes(&self) -> u32 {
        self.stack.next_multiple_of(16)
    }
}
