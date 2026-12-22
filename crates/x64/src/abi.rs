//! The Dream calling convention (docs/abi.md). Both backends must agree on every line of
//! this file, because debug and optimized functions call each other.

use dream_ir::{Param, Sig, Type};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Reg(pub u8);
macro_rules! regs { ($($n:ident = $v:expr),*) => { impl Reg { $(pub const $n: Reg = Reg($v);)* } } }
regs!(RAX = 0, RCX = 1, RDX = 2, RBX = 3, RSP = 4, RBP = 5, RSI = 6, RDI = 7, R8 = 8, R9 = 9, R10 = 10, R11 = 11, R12 = 12, R13 = 13, R14 = 14, R15 = 15);
impl Reg {
    /// Vector register n (xmm/ymm share numbering).
    pub const fn v(n: u8) -> Reg {
        Reg(16 + n)
    }
    pub const fn is_vec(self) -> bool {
        self.0 >= 16
    }
    /// Hardware encoding, 0..16.
    pub const fn enc(self) -> u8 {
        self.0 & 15
    }
}
impl std::fmt::Debug for Reg {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        const N: [&str; 16] = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"];
        if self.is_vec() { write!(f, "ymm{}", self.enc()) } else { f.write_str(N[self.0 as usize]) }
    }
}

/// Bits 0..16 general registers, 16..32 vector registers.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
pub struct RegSet(pub u32);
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
        (0..32).filter(move |i| self.0 >> i & 1 != 0).map(Reg)
    }
}

/// Integer/pointer arguments, in order. rax is left free for the callee's prologue and indirect calls.
pub const INT_ARGS: [Reg; 8] = [Reg::RDI, Reg::RSI, Reg::RDX, Reg::RCX, Reg::R8, Reg::R9, Reg::R10, Reg::R11];
/// Float and vector arguments.
pub const VEC_ARGS: [Reg; 8] = [Reg::v(0), Reg::v(1), Reg::v(2), Reg::v(3), Reg::v(4), Reg::v(5), Reg::v(6), Reg::v(7)];
/// Integer results, and equally error payloads.
pub const INT_RETS: [Reg; 8] = [Reg::RAX, Reg::RDX, Reg::RCX, Reg::RSI, Reg::RDI, Reg::R8, Reg::R9, Reg::R10];
pub const VEC_RETS: [Reg; 8] = VEC_ARGS;
/// The service context (`Param::CTX`). Callee-saved: a callee that provides its own restores it.
pub const CTX: Reg = Reg::R15;
/// Preserved across calls.
pub const CALLEE_SAVED: RegSet = RegSet::of(&[Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15]);
/// Everything a call may change when nothing more is known about the callee.
pub const CALLER_SAVED: RegSet = RegSet(0xffff_ffff & !CALLEE_SAVED.0 & !(1 << 4));

/// Where one argument or result travels.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Reg(Reg),
    /// Byte offset from rsp at the call instruction (before the return address is pushed).
    /// In the callee the same slot is at entry-rsp + 8 + offset. 32-byte slots for vectors
    /// wider than 8 bytes, else 8-byte slots.
    Stack(u32),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Assignment {
    pub places: Vec<Place>,
    /// Outgoing stack bytes, a multiple of 16.
    pub stack: u32,
}

fn assign(tys: impl Iterator<Item = (Type, bool)>, ints: &[Reg], vecs: &[Reg]) -> Assignment {
    let (mut i, mut v, mut sp) = (0, 0, 0u32);
    let mut places = vec![];
    for (ty, ctx) in tys {
        let (pool, n) = if ty.is_gpr() { (ints, &mut i) } else { (vecs, &mut v) };
        places.push(if ctx {
            Place::Reg(CTX)
        } else if *n < pool.len() {
            *n += 1;
            Place::Reg(pool[*n - 1])
        } else {
            let sz = if ty.bytes() > 8 { 32 } else { 8 };
            sp = sp.next_multiple_of(sz);
            sp += sz;
            Place::Stack(sp - sz)
        });
    }
    Assignment { places, stack: sp.next_multiple_of(16) }
}
pub fn args(params: &[Param]) -> Assignment {
    assign(params.iter().map(|p| (p.ty, p.has(Param::CTX))), &INT_ARGS, &VEC_ARGS)
}
/// Results or error payloads. Lowering keeps these within the registers (it returns larger
/// aggregates through a hidden pointer), so `stack` must be 0.
pub fn rets(tys: &[Type]) -> Assignment {
    let a = assign(tys.iter().map(|t| (*t, false)), &INT_RETS, &VEC_RETS);
    assert_eq!(a.stack, 0, "too many results for registers");
    a
}
pub fn fallible(s: &Sig) -> bool {
    s.errs.is_some()
}
