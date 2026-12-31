
use dream_ir::{Conv, Param, Sig, Type};
use dream_obj::Os;

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Reg(pub u8);
macro_rules! regs { ($($n:ident = $v:expr),*) => { impl Reg { $(pub const $n: Reg = Reg($v);)* } } }
regs!(RAX = 0, RCX = 1, RDX = 2, RBX = 3, RSP = 4, RBP = 5, RSI = 6, RDI = 7, R8 = 8, R9 = 9, R10 = 10, R11 = 11, R12 = 12, R13 = 13, R14 = 14, R15 = 15);
impl Reg {
    pub const COUNT: usize = 56;
    pub const fn v(n: u8) -> Reg {
        Reg(16 + n)
    }
    pub const fn k(n: u8) -> Reg {
        Reg(48 + n)
    }
    pub const fn is_vec(self) -> bool {
        self.0 & 0x30 == 0x10 || self.is_high()
    }
    pub const fn is_high(self) -> bool {
        self.0 & 0x30 == 0x20
    }
    pub const fn is_mask(self) -> bool {
        self.0 >= 48
    }
    pub const fn enc(self) -> u8 {
        self.0 & 15 | (self.is_high() as u8) << 4
    }
}
impl std::fmt::Debug for Reg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        const N: [&str; 16] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
        if self.is_mask() {
            write!(f, "k{}", self.enc())
        } else if self.is_vec() {
            write!(f, "ymm{}", self.enc())
        } else {
            f.write_str(N[self.0 as usize])
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
pub struct RegSet(pub u64);
impl RegSet {
    pub const GPRS: RegSet = RegSet(0xffff);
    pub const VECTORS: RegSet = RegSet(0xffff_ffff_0000);
    pub const HIGH_VECTORS: RegSet = RegSet(0xffff_0000_0000);
    pub const MASKS: RegSet = RegSet(0xff << 48);
    pub const fn of(rs: &[Reg]) -> RegSet {
        let mut b = 0;
        let mut i = 0;
        while i < rs.len() {
            b |= 1 << rs[i].0;
            i += 1;
        }
        RegSet(b)
    }
    pub const fn bits(self) -> u64 {
        self.0
    }
    pub const fn from_bits(bits: u64) -> RegSet {
        RegSet(bits)
    }
    pub const fn has(self, r: Reg) -> bool {
        self.0 >> r.0 & 1 != 0
    }
    pub fn add(&mut self, r: Reg) {
        self.0 |= 1 << r.0
    }
    pub fn remove(&mut self, r: Reg) {
        self.0 &= !(1 << r.0)
    }
    pub const fn union(self, o: RegSet) -> RegSet {
        RegSet(self.0 | o.0)
    }
    pub const fn minus(self, o: RegSet) -> RegSet {
        RegSet(self.0 & !o.0)
    }
    pub const fn inter(self, o: RegSet) -> RegSet {
        RegSet(self.0 & o.0)
    }
    pub fn iter(self) -> impl Iterator<Item = Reg> {
        (0..Reg::COUNT as u8).filter(move |i| self.0 >> i & 1 != 0).map(Reg)
    }
}

pub const INT_ARGS: [Reg; 8] = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9, Reg::R10, Reg::R11];
pub const VEC_ARGS: [Reg; 8] = [Reg::v(0), Reg::v(1), Reg::v(2), Reg::v(3), Reg::v(4), Reg::v(5), Reg::v(6), Reg::v(7)];
pub const INT_RETS: [Reg; 8] = [Reg::RAX, Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9, Reg::R10];
pub const VEC_RETS: [Reg; 13] = [Reg::v(0), Reg::v(1), Reg::v(2), Reg::v(3), Reg::v(4), Reg::v(5), Reg::v(6), Reg::v(7), Reg::v(8), Reg::v(9), Reg::v(10), Reg::v(11), Reg::v(12)];
pub const CHAIN_INT_ARGS: [Reg; Conv::CHAIN_WORDS] = [Reg::RBX, Reg::R14, Reg::R12, Reg::R13, Reg::RBP, Reg::R15, Reg::RDI, Reg::RSI, Reg::R8, Reg::R9, Reg::R10];
pub const CTX: Reg = Reg::R15;
pub const MACHINE_ARGS: [Reg; 2] = [Reg::RDX, Reg::RCX];
pub const MACHINE_CLOBBERS: RegSet = RegSet::of(&[Reg::RAX, Reg::RCX, Reg::RDX, Reg::RSI]);
pub const CALLEE_SAVED: RegSet = RegSet::of(&[Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15]);
pub const PRESERVED: RegSet = CALLEE_SAVED;
pub const CALLER_SAVED: RegSet = RegSet((1 << Reg::COUNT) - 1 & !CALLEE_SAVED.0 & !(1 << 4));

const SYSV_INT_ARGS: [Reg; 6] = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9];
const C_INT_RETS: [Reg; 2] = [Reg::RAX, Reg::RDX];
const WIN64_INT_ARGS: [Reg; 4] = [Reg::RCX, Reg::RDX, Reg::R8, Reg::R9];
const WIN64_SHADOW: u32 = 32;
pub const WIN64_ALSO_PUSHED: [Reg; 2] = [Reg::RSI, Reg::RDI];
const WIN64_SAVED_VECTORS: RegSet = RegSet(0xffc0 << 16);

pub fn also_saved(conv: Conv) -> RegSet {
    if conv == Conv::Win64 { RegSet::of(&WIN64_ALSO_PUSHED).union(WIN64_SAVED_VECTORS) } else { RegSet::default() }
}

pub const fn chain_stack(before_avx: bool) -> u32 {
    if before_avx { 2 * Conv::CHAIN_STACK + 32 * Conv::CHAIN_VECTORS as u32 } else { Conv::CHAIN_STACK }
}
pub fn room_for_args(conv: Conv, params: &[Param], before_avx: bool) -> u32 {
    if conv == Conv::Chain { chain_stack(before_avx) } else { args(conv, params).stack }
}

pub fn lost_in_system(os: Os) -> RegSet {
    let always = RegSet::of(&[Reg::RCX, Reg::R11]);
    if os == Os::FreeBsd { always.union(RegSet::of(&[Reg::RDX, Reg::R8, Reg::R9, Reg::R10])) } else { always }
}

pub const fn clobbers(conv: Conv) -> RegSet {
    match conv {
        Conv::Win64 => CALLER_SAVED.minus(RegSet::of(&WIN64_ALSO_PUSHED)),
        Conv::Chain => CALLER_SAVED.union(CALLEE_SAVED),
        _ => CALLER_SAVED,
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Reg(Reg),
    Stack(u32),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assignment {
    pub places: Vec<Place>,
    pub stack: u32,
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
        Assigner { ints: 0, vecs: 0, stack: if conv == Conv::Win64 { WIN64_SHADOW } else { 0 }, conv }
    }
    #[inline]
    fn next(&mut self, ty: Type, ints: &[Reg], vecs: &[Reg]) -> Place {
        let (pool, n) = if ty.is_gpr() { (ints, &mut self.ints) } else { (vecs, &mut self.vecs) };
        if *n < pool.len() {
            *n += 1;
            return Place::Reg(pool[*n - 1]);
        }
        let sz = if ty.bytes() > 8 { 32 } else { 8 };
        self.stack = self.stack.next_multiple_of(sz) + sz;
        Place::Stack(self.stack - sz)
    }
    #[inline]
    pub fn arg(&mut self, p: &Param) -> Place {
        if p.has(Param::CTX) {
            Place::Reg(CTX)
        } else if self.conv == Conv::Dream {
            self.next(p.ty, &INT_ARGS, &VEC_ARGS)
        } else if self.conv == Conv::Chain {
            self.next(p.ty, &CHAIN_INT_ARGS, &VEC_ARGS)
        } else {
            self.arg_of_c(p)
        }
    }
    #[cold]
    fn arg_of_c(&mut self, p: &Param) -> Place {
        if p.has(Param::VECTOR_COUNT) {
            return Place::Reg(Reg::RAX);
        }
        let (ints, vecs): (&[Reg], &[Reg]) = match self.conv {
            Conv::Win64 => (&WIN64_INT_ARGS, &VEC_ARGS[..4]),
            _ => (&SYSV_INT_ARGS, &VEC_ARGS),
        };
        let gpr = p.ty.is_gpr();
        let used = match self.conv {
            Conv::Win64 => self.ints + self.vecs,
            _ if gpr => self.ints,
            _ => self.vecs,
        };
        if !p.has(Param::ON_STACK)
            && let Some(&r) = (if gpr { ints } else { vecs }).get(used)
        {
            *(if gpr { &mut self.ints } else { &mut self.vecs }) += 1;
            return Place::Reg(r);
        }
        let size = p.ty.bytes().max(8);
        self.stack = self.stack.next_multiple_of(size.max(p.align_on_stack())) + size;
        Place::Stack(self.stack - size)
    }
    #[inline]
    pub fn ret(&mut self, ty: Type) -> Place {
        if self.conv.is_own() { self.next(ty, &INT_RETS, &VEC_RETS) } else { self.next(ty, &C_INT_RETS, &VEC_RETS[..2]) }
    }
    pub fn stack_bytes(&self) -> u32 {
        self.stack.next_multiple_of(16)
    }
}
pub fn args(conv: Conv, params: &[Param]) -> Assignment {
    let mut a = Assigner::of(conv);
    let places = params.iter().map(|p| a.arg(p)).collect();
    Assignment { places, stack: a.stack_bytes() }
}
pub fn rets(conv: Conv, tys: &[Type]) -> Assignment {
    let mut a = Assigner::of(conv);
    let start = a.stack;
    let places = tys.iter().map(|t| a.ret(*t)).collect();
    assert_eq!(a.stack, start, "too many results for registers");
    Assignment { places, stack: 0 }
}
pub fn fallible(s: &Sig) -> bool {
    s.errs.is_some()
}
