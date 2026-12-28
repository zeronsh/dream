use crate::edges::Jump;
use crate::{Compiler, NONE};
use dream_base::{List, Span};
use dream_ir::legalize::Sources;
use dream_ir::*;
use dream_obj::{Code, Height, Label};
use std::borrow::Cow;
use std::cell::Cell;
use std::fmt::Debug;
use std::thread::LocalKey;

pub trait Register: Copy + PartialEq + Debug + 'static {
    const COUNT: usize;
    fn new(n: u8) -> Self;
    fn n(self) -> u8;
    fn is_vec(self) -> bool;
}
#[inline(always)]
pub fn bit(r: impl Register) -> u64 {
    1 << r.n()
}

pub trait Homes: Copy {
    const EMPTY: Self;
    fn get(&self, r: usize) -> u32;
    fn set(&mut self, r: usize, v: u32);
}
impl<const N: usize> Homes for [u32; N] {
    const EMPTY: Self = [NONE; N];
    #[inline(always)]
    fn get(&self, r: usize) -> u32 {
        self[r & (N - 1)]
    }
    #[inline(always)]
    fn set(&mut self, r: usize, v: u32) {
        self[r & (N - 1)] = v;
    }
}

pub trait Condition: Copy + PartialEq + Debug {
    const FAILED: Self;
    fn known(b: bool) -> Self;
    fn constant(self) -> Option<bool>;
    fn negate(self) -> Self;
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Place<R> {
    Reg(R),
    Stack(u32),
}
pub trait Assign {
    type Reg;
    fn of(conv: Conv) -> Self;
    fn parts(ty: Type) -> u32;
    fn arg(&mut self, p: &Param) -> Place<Self::Reg>;
    fn ret(&mut self, ty: Type) -> Place<Self::Reg>;
    fn stack_bytes(&self) -> u32;
}

pub trait Assembler {
    fn clear(&mut self);
    fn labels(&mut self, n: usize) -> Label;
    fn label(&mut self) -> Label;
    fn bind(&mut self, l: Label);
    fn pos(&self) -> u32;
    fn line(&mut self, span: Span);
    fn height(&mut self, height: Height);
    fn trap(&mut self, code: TrapCode, span: Span);
    fn jump(&mut self, l: Label);
    fn code(&mut self, code: &[u8]);
    fn finish_from(&mut self, skip: u32) -> Code;
    fn settled(&self, at: u32, skip: u32) -> u32 {
        at - skip
    }
}

pub type Idle<M> = Cell<Option<Box<Compiler<'static, M>>>>;

pub trait Machine: Sized + 'static {
    type Reg: Register;
    type Homes: Homes;
    type Bytes: Copy + AsRef<[u8]> + AsMut<[u8]>;
    type Asm: Assembler + Default;
    type Cnd: Condition;
    type Assigner: Assign<Reg = Self::Reg>;
    type State: Default;
    type Case: Copy;
    const NO_BYTES: Self::Bytes;
    const FILES: [u8; 3];
    const GPRS: u64;
    const VECS: u64;
    const CALLEE: u64;
    const CLOBBERS: u64;
    const LATE: u64;
    const CTX: Self::Reg;
    const CHANGES_STACK: ([Self::Reg; 4], Self::Reg);
    const VIA: Self::Reg;
    const FRAME: Option<Self::Reg> = None;
    const VEC_SCRATCH: Self::Reg;
    const INT_SCRATCH: Option<Self::Reg>;
    const WIDEST_SLOT: usize;
    const WIDE_VECTOR: u32;
    const OUT_ALIGN: u32;
    const LARGEST_TABLE: u128;
    const PARTS: &'static [u32] = &[];
    fn idle() -> &'static LocalKey<Idle<Self>>;
    fn vectors(_before_avx: bool) -> u64 {
        Self::VECS
    }
    fn chain_stack(_before_avx: bool) -> u32 {
        Conv::CHAIN_STACK
    }
    fn expand(f: &Function, before_avx: bool) -> Option<Function>;
    fn signature(sig: &Sig, _before_avx: bool) -> Cow<'_, Sig> {
        Cow::Borrowed(sig)
    }
    fn parts(_before_avx: bool) -> &'static [u32] {
        Self::PARTS
    }
    fn split(f: &Function, before_avx: bool) -> Vec<(Function, Sources)> {
        let mut splits: Vec<(Function, Sources)> = vec![];
        for part in Self::parts(before_avx) {
            let whole = splits.last().map_or(f, |s| &s.0);
            if whole.has_wider_or_masked(*part) {
                splits.push(whole.halved_with_sources(*part, true, &|_, _| false));
            }
        }
        splits
    }
    fn set_target(own: &mut Self::State, a: &mut Self::Asm, target: dream_obj::Target, before_avx: bool);
    fn clobbers(_: Conv) -> u64 {
        Self::CLOBBERS
    }
    fn keeps(r: Self::Reg, ty: Type) -> bool;
    fn callee_saved_for(ty: Type) -> u64;
}

pub struct Frame {
    pub skip: u32,
    pub size: u32,
    pub below: i32,
    pub unwind: u32,
}

pub trait Frames<M: Machine> {
    fn start(&mut self);
    fn reset_state(&mut self);
    fn at_block(&mut self);
    fn finish_frame(&mut self) -> Frame;
    fn finish_code(&mut self);
    fn load_slot(&mut self, r: M::Reg, ty: Type, slot: i32);
    fn store_slot(&mut self, slot: i32, ty: Type, r: M::Reg);
    fn store_remat(&mut self, slot: i32, v: Value);
    fn store_packed(&mut self, _: &crate::edges::Move) {
        unreachable!("only one convention packs its arguments")
    }
    fn copy(&mut self, d: M::Reg, s: M::Reg, ty: Type);
    fn copy_whole(&mut self, d: M::Reg, s: M::Reg, wide: bool);
    fn exchange(&mut self, d: M::Reg, s: M::Reg);
    fn materialize(&mut self, v: Value, r: M::Reg);
}
pub trait Control<M: Machine> {
    fn jump_if(&mut self, c: M::Cnd, l: Label);
    fn go_home(&mut self);
    fn call_to(&mut self, direct: Option<FuncId>, sig: &Sig);
    fn before_return(&mut self) {}
    fn outcome(&mut self, failed: bool);
    fn reserve_tail(&mut self, to: Jump);
    fn case_registers(&mut self, val: Value, ty: Type, dense: bool, wide: bool) -> M::Case;
    fn jump_key(&mut self, c: M::Case, ty: Type, key: i64, cc: Cc, l: Label);
    fn jump_table(&mut self, c: M::Case, ty: Type, min: i64, range: i64, default: Label, table: impl Iterator<Item = Label>);
    fn syscall(&mut self, args: List<Value>, result: Value);
    fn privileged(&mut self, op: PrivilegedOp, n: u32, args: [Value; 2], result: Value);
    fn switch_stack(&mut self, moves: bool);
    fn thread_ptr(&mut self, v: Value);
    fn cycle_count(&mut self, v: Value);
}
pub trait Integers<M: Machine> {
    fn bin(&mut self, v: Value, op: BinOp, a: Value, b: Value);
    fn un(&mut self, v: Value, op: UnOp, a: Value);
    fn cast(&mut self, v: Value, op: CastOp, to: Type, a: Value);
    fn compare(&mut self, cc: Cc, a: Value, b: Value) -> M::Cnd;
    fn truth(&mut self, c: Value) -> M::Cnd;
    fn set_condition(&mut self, v: Value, c: M::Cnd);
    fn select(&mut self, v: Value, c: Value, a: Value, b: Value);
    fn checked(&mut self, v: Value, op: CkOp, a: Value, b: Value) -> (M::Reg, M::Cnd);
    fn mul_wide(&mut self, v: Value, signed: bool, a: Value, b: Value);
    fn carry(&mut self, v: Value, subtracts: bool, a: Value, b: Value, c: Value) -> (M::Reg, M::Cnd);
    fn defers_address(&self, v: Value, index: Value, scale: u32) -> bool;
    fn address(&mut self, v: Value, base: Value, index: Value, scale: u32, disp: i32, id: InstId);
}
pub trait Floats<M: Machine> {
    fn fma(&mut self, v: Value, a: Value, b: Value, c: Value);
    fn fcompare(&mut self, cc: Fcc, a: Value, b: Value) -> M::Cnd;
}
pub trait Vectors {
    fn vec_cmp(&mut self, v: Value, cc: Cc, a: Value, b: Value);
    fn vec_fcmp(&mut self, v: Value, cc: Fcc, a: Value, b: Value);
    fn splat(&mut self, v: Value, ty: Type, a: Value);
    fn extract(&mut self, v: Value, a: Value, lane: u8);
    fn insert(&mut self, v: Value, a: Value, x: Value, lane: u8);
    fn shuffle(&mut self, v: Value, a: Value, b: Value, mask: ConstId);
    fn shuffle_bytes(&mut self, v: Value, a: Value, b: Value);
    fn reduce(&mut self, v: Value, op: RedOp, a: Value);
    fn digest(&mut self, v: Value, op: DigestOp, a: Value, b: Value);
    fn sha(&mut self, v: Value, op: ShaOp, a: Value, b: Value, c: Value);
}
pub trait Memory {
    fn folds_next(&self, v: Value, ty: Type, bd: &BlockData, k: usize) -> bool;
    fn load(&mut self, v: Value, ty: Type, p: Value, off: i32);
    fn store(&mut self, x: Value, p: Value, off: i32);
    fn mem_copy(&mut self, d: Value, s: Value, n: Value, overlaps: bool);
    fn mem_set(&mut self, d: Value, b: Value, n: Value);
    fn mem_eq(&mut self, v: Value, x: Value, y: Value, n: Value);
    fn mem_cmp(&mut self, v: Value, x: Value, y: Value, n: Value);
    fn atomic_load(&mut self, v: Value, ty: Type, p: Value, o: Order);
    fn atomic_store(&mut self, x: Value, p: Value, o: Order);
    fn atomic_rmw(&mut self, v: Value, op: RmwOp, p: Value, x: Value, o: Order);
    fn cmpxchg(&mut self, v: Value, p: Value, e: Value, x: Value, o: Order, fused: bool);
    fn fence(&mut self, o: Order);
    fn prefetch(&mut self, p: Value);
    fn pause(&mut self);
}
pub trait Backend<M: Machine>: Frames<M> + Control<M> + Integers<M> + Floats<M> + Vectors + Memory {}
impl<M: Machine, T: Frames<M> + Control<M> + Integers<M> + Floats<M> + Vectors + Memory> Backend<M> for T {}
