use crate::Ctx;
use crate::emit::Assembler;
use crate::frame::Frame;
use crate::mir::{CLASSES, Class, MBlock, MFunc, MInst, Remat};
use dream_cpu::{Cost, Cpu};
use dream_ir::{Conv, FuncDecl, Function, Inst, Module, Param, Type};
use std::borrow::Cow;
use std::cell::RefCell;
use std::fmt::Debug;
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, BitXor, Not};
use std::thread::LocalKey;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub struct Reg(pub u8);

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug, Hash)]
pub struct RegSet(pub Bits);
pub type Bits = u128;
impl RegSet {
    pub const fn of<const N: usize>(rs: [Reg; N]) -> RegSet {
        let mut b = 0;
        let mut i = 0;
        while i < N {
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
    pub const fn union(self, o: RegSet) -> RegSet {
        RegSet(self.0 | o.0)
    }
    pub const fn minus(self, o: RegSet) -> RegSet {
        RegSet(self.0 & !o.0)
    }
    pub const fn inter(self, o: RegSet) -> RegSet {
        RegSet(self.0 & o.0)
    }
    pub const fn count(self) -> u32 {
        self.0.count_ones()
    }
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
    pub fn iter(self) -> impl Iterator<Item = Reg> {
        let mut left = self.0;
        std::iter::from_fn(move || {
            let r = Reg(left.trailing_zeros() as u8);
            left &= left.wrapping_sub(1);
            (r.0 < Bits::BITS as u8).then_some(r)
        })
    }
}

pub trait Word: Copy + Default + PartialEq + Debug + Not<Output = Self> + BitAnd<Output = Self> + BitOr<Output = Self> + BitXor<Output = Self> + BitAndAssign + BitOrAssign {
    const NONE: Self;
    const ALL: Self;
    fn of(all: RegSet) -> Self;
    fn one(r: u8) -> Self;
    fn has(self, r: u8) -> bool;
    fn count(self) -> u32;
    fn first(self) -> Option<Reg>;
    fn without_first(self) -> Self;
    fn set(self) -> RegSet;
    fn is_none(self) -> bool {
        self == Self::NONE
    }
    fn regs(mut self) -> impl Iterator<Item = Reg> {
        std::iter::from_fn(move || {
            let r = self.first();
            self = self.without_first();
            r
        })
    }
}
macro_rules! word {
    ($bits: ty) => {
        impl Word for $bits {
            const NONE: Self = 0;
            const ALL: Self = <$bits>::MAX;
            #[inline]
            fn of(all: RegSet) -> Self {
                all.0 as $bits
            }
            #[inline]
            fn one(r: u8) -> Self {
                1 << r
            }
            #[inline]
            fn has(self, r: u8) -> bool {
                self >> r & 1 != 0
            }
            #[inline]
            fn count(self) -> u32 {
                self.count_ones()
            }
            #[inline]
            fn first(self) -> Option<Reg> {
                (self != 0).then(|| Reg(self.trailing_zeros() as u8))
            }
            #[inline]
            fn without_first(self) -> Self {
                self & self.wrapping_sub(1)
            }
            #[inline]
            fn set(self) -> RegSet {
                RegSet(self as Bits)
            }
        }
    };
}
word!(u64);
word!(u128);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place {
    Reg(Reg),
    Stack(u32),
}
pub struct Assignment {
    pub places: Vec<Place>,
    pub stack: u32,
}
pub fn chosen(given: &[u8], k: usize) -> Option<Place> {
    given.get(k).filter(|r| **r != FuncDecl::BY_ORDER).map(|r| Place::Reg(Reg(*r)))
}
pub fn places_are_registers(places: &[Place]) -> bool {
    places.iter().all(|p| matches!(p, Place::Reg(_)))
}

pub trait Operation: Copy + PartialEq + Debug + 'static {
    const COPY: Self;
    const ARGS: Self;
    const CALL: Self;
    const CALL_IND: Self;
    const TAIL_CALL: Self;
    const TAIL_CALL_IND: Self;
    const SYSCALL: Self;
    const SWITCH_STACK: Self;
    const MACHINE: Self;
    const MACHINE_ON_STACK: Self;
    const JMP: Self;
    const JCC: Self;
    const TABLE: Self;
    const RET: Self;
    const TRAP: Self;
    const TRAP_IF: Self;
    const CARRY: Self;
    const UNREACHABLE: Self;
    fn is_plain(self) -> bool {
        false
    }
    fn is_call(self) -> bool {
        self == Self::CALL || self == Self::CALL_IND
    }
    fn is_beyond_reading(self) -> bool {
        false
    }
    fn is_tail_call(self) -> bool {
        self == Self::TAIL_CALL || self == Self::TAIL_CALL_IND
    }
    fn leaves(self) -> bool {
        self == Self::RET || self.is_tail_call()
    }
    fn enters_callee(self) -> bool {
        self.is_call() || self == Self::SWITCH_STACK || self == Self::MACHINE_ON_STACK
    }
    fn is_machine(self) -> bool {
        self == Self::MACHINE || self == Self::MACHINE_ON_STACK
    }
}

pub struct Effects {
    pub reads: bool,
    pub writes: bool,
    pub barrier: bool,
}

pub trait Machine: Copy + PartialEq + Debug + Default + 'static {
    type Op: Operation + Send + Sync;
    type Vop: Copy + PartialEq + Debug + Default + Send + Sync;
    type Asm: Assembler;
    type Notes: Default;
    const ARCH: dream_obj::Arch;
    type Word: Word;
    const GPRS: RegSet;
    const VECS: RegSet;
    const CALLER_SAVED: RegSet;
    const CALLEE_SAVED: RegSet;
    const HALF_SAVED: RegSet;
    const CHAINED: RegSet;
    const CALLEE_ORDER: &'static [Reg];
    const SAVE_ORDER: &'static [Reg];
    const ORDER: &'static [u8];
    const CTX: Reg;
    const STACK: Reg;
    const COPY_TEMP: Reg;
    const TAIL_TARGET: Option<Reg> = None;
    const HIGH_VECS: RegSet;
    const MASK_REGS: RegSet;
    const MASK_TEMP: RegSet;
    const TEMPS: RegSet = Self::MASK_TEMP;
    const THREAD: RegSet = RegSet(0);
    const PRESSURE: [u32; CLASSES];
    const WIDE_PRESSURE: [u32; CLASSES] = Self::PRESSURE;
    const RETURN_ADDRESS: u32;
    const EXCHANGES_VECTORS: bool;
    const HAS_FLAGS: bool;
    const LOADS_SIGNED: bool = false;
    const MASKS: bool;
    const ONE_WAY_FIRST: bool = false;
    const PAIRS_ACCESSES: bool = false;
    const COPIES_WAIT: bool = false;
    const LOOKS_BACK: bool = false;
    const FILLS: Option<i64>;
    const COPIES: Option<i64>;
    const JUMPS_THROUGH_MEMORY: bool = false;
    const TELLS_JUMPS_APART: bool = false;
    const LOG2_OF_HANDLERS: u8 = 0;
    const CASES_OF_A_TABLE: usize = 4;
    const TABLES_HAVE_ADDRESSES: bool = false;
    const SET_ON_ENTRY: RegSet = RegSet(0);
    const FRAMES_COME_AND_GO: bool = false;
    const BRANCHES_LEAVE: bool = false;
    const LOST_ENTERING_C: RegSet = RegSet(0);
    fn of_machine(r: dream_asm::Reg) -> Reg;
    const FAILED: Option<Reg> = None;
    const SIGNED_WORDS: bool = false;
    fn registers(c: Class) -> RegSet {
        [Self::GPRS, Self::VECS, Self::MASK_REGS][c as usize]
    }
    fn told(r: RegSet) -> u64 {
        r.0 as u64
    }
    fn heard(bits: u64) -> RegSet {
        RegSet(bits as Bits)
    }
    const VECTORS_APART: bool = false;
    fn class_of(ty: Type) -> Class {
        if ty.is_gpr() {
            Class::Gpr
        } else if Self::VECTORS_APART && ty.is_vector() {
            Class::Mask
        } else {
            Class::Vec
        }
    }
    fn ways(_: &Module, _: &Function, _: &Ctx) -> &'static [u8] {
        &[0]
    }
    fn may_gain_by_masks(_: &Function, _: &Cpu) -> bool {
        false
    }
    fn held(_: Class, _: u8) -> u8 {
        64
    }
    fn withheld(_: u8) -> RegSet {
        Self::MASK_TEMP
    }
    fn work_of(_: &MInst<Self>) -> u32 {
        1
    }
    fn part_of(way: u8) -> u32 {
        if way > 0 && Self::MASKS { 64 } else { 32 }
    }
    fn chain_stack(_way: u8) -> u32 {
        Conv::CHAIN_STACK
    }
    fn is_wide(way: u8) -> bool {
        way > 0
    }
    fn halves_arguments(_: u8) -> bool {
        false
    }
    fn moves_whole_lines(_: &Cpu) -> bool {
        false
    }
    fn has_high_vectors(_: &Cpu) -> bool {
        false
    }
    fn reaches_high_registers(_: &MInst<Self>) -> bool {
        true
    }
    fn expand(f: &Function, cpu: &Cpu, way: u8) -> Option<Function>;
    fn needs_expansion(f: &Function, cpu: &Cpu, wide: bool, cold: bool, op: &Inst) -> bool;
    fn share(f: &mut MFunc<Self>);
    fn settle(_: &mut MFunc<Self>, _: &crate::flow::Flow) {}
    fn worth_keeping(r: Remat) -> bool;
    fn set_target(_: &mut Self::Asm, _: dream_obj::Target) {}
    fn idle() -> &'static LocalKey<RefCell<Self::Asm>>;
    fn restored(written: RegSet) -> RegSet;
    fn frame_size(locals: u32, align: u32, saved: u32) -> u32;
    fn frame_bytes(frame: &Frame) -> u32;
    fn name(r: Reg) -> String;
    fn shown(vop: Self::Vop) -> String {
        format!("{vop:?}")
    }
    fn parts(tys: &[Type]) -> Cow<'_, [Type]>;
    fn args(conv: Conv, params: &[Param], given: &[u8]) -> Assignment;
    fn rets(conv: Conv, tys: &[Type]) -> Assignment;
    fn tells_early(_: &MFunc<Self>) -> bool {
        false
    }
    fn clobbered_by(conv: Conv) -> RegSet;
    fn also_saved(_: Conv) -> RegSet {
        RegSet::default()
    }
    fn reads_flags(i: &MInst<Self>) -> bool;
    fn writes_flags(i: &MInst<Self>) -> bool;
    fn returns_carry(_: &MInst<Self>) -> Option<bool> {
        None
    }
    fn carry_of(_: &MInst<Self>) -> Option<bool> {
        None
    }
    fn carry_after(_: &MFunc<Self>, _: MBlock, _: u32, _: bool) -> Option<bool> {
        None
    }
    fn spoils_flags(i: &MInst<Self>) -> bool {
        Self::writes_flags(i)
    }
    fn is_term(i: &MInst<Self>) -> bool;
    fn only_compares(i: &MInst<Self>) -> bool;
    fn adds(i: &MInst<Self>) -> bool;
    fn chooses(_: &MInst<Self>) -> bool {
        false
    }
    fn steps(i: &MInst<Self>) -> bool;
    fn clobbers(i: &MInst<Self>) -> RegSet;
    fn effects(i: &MInst<Self>) -> Effects;
    fn cost(i: &MInst<Self>, cpu: &Cpu) -> Option<Cost>;
    fn load(i: &MInst<Self>, cpu: &Cpu) -> Option<(Cost, u32)>;
    fn store(i: &MInst<Self>, cpu: &Cpu) -> Option<Cost>;
    fn latency(i: &MInst<Self>, cpu: &Cpu) -> u32;
    fn fuses(first: &MInst<Self>, second: &MInst<Self>, cpu: &Cpu) -> bool;
    fn accesses_vector(i: &MInst<Self>) -> bool;
    fn accesses_memory(i: &MInst<Self>) -> bool;
    fn may_be_one(_: &MFunc<Self>, _: &MInst<Self>, _: &MInst<Self>) -> bool {
        false
    }
}
