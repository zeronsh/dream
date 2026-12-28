mod bits;
mod float;
mod int;
mod memory;

use crate::Compiler;
use crate::analyze::*;
use crate::edges::Jump;
use crate::machine::*;
use crate::regs::*;
use dream_base::{List, Span};
use dream_ir::legalize::Sources;
use dream_ir::*;
use dream_obj::{Code, Height, Label, RelocTarget};
use dream_rv64::abi::{self, Assigner, CTX, FAILED, SAVED_FLOATS, SAVED_INTS, THREAD};
use dream_rv64::op::*;
use dream_rv64::{Asm, Encode, imm};
use std::borrow::Cow;
use std::cell::Cell;
use std::thread::LocalKey;

const T: Reg = Reg::T5;
const U: Reg = Reg::T6;
const ZERO: Reg = Reg::ZERO;
const SP: Reg = Reg::SP;
const FP: Reg = abi::FRAME;
const F31: Reg = abi::FLOAT_SCRATCH;
const FAR: Reg = Reg::RA;
const PROLOGUE_ROOM: usize = 64;
const LARGEST_FRAMELESS: i32 = 2032;
const HELPERS: usize = memory::EMITTERS.len() + bits::EMITTERS.len();
const INTS: u64 = 0xffff_ffff;

pub use dream_rv64::Reg;

pub struct Rv64;
type CompilerRv<'a> = Compiler<'a, Rv64>;

#[derive(Default)]
pub struct State {
    helpers: [Option<Label>; HELPERS],
}

impl Register for Reg {
    const COUNT: usize = 64;
    #[inline(always)]
    fn new(n: u8) -> Reg {
        Reg(n)
    }
    #[inline(always)]
    fn n(self) -> u8 {
        self.0
    }
    #[inline(always)]
    fn is_vec(self) -> bool {
        self.is_float()
    }
}

fn place(p: abi::Place) -> Place<Reg> {
    match p {
        abi::Place::Reg(r) => Place::Reg(r),
        abi::Place::Stack(o) => Place::Stack(o),
    }
}
impl Assign for Assigner {
    type Reg = Reg;
    #[inline]
    fn of(conv: Conv) -> Assigner {
        Assigner::of(conv)
    }
    #[inline(always)]
    fn parts(ty: Type) -> u32 {
        if ty.is_vector() { ty.scalar_parts().0 } else { 1 }
    }
    #[inline]
    fn arg(&mut self, p: &Param) -> Place<Reg> {
        place(Assigner::arg(self, &Param { ty: p.ty.scalar_parts().1, ..*p }))
    }
    #[inline]
    fn ret(&mut self, ty: Type) -> Place<Reg> {
        place(Assigner::ret(self, ty.scalar_parts().1))
    }
    #[inline]
    fn stack_bytes(&self) -> u32 {
        Assigner::stack_bytes(self)
    }
}

impl Assembler for Asm {
    fn clear(&mut self) {
        self.clear();
    }
    #[inline]
    fn labels(&mut self, n: usize) -> Label {
        self.labels(n)
    }
    #[inline]
    fn label(&mut self) -> Label {
        self.label()
    }
    #[inline]
    fn bind(&mut self, l: Label) {
        self.bind(l);
    }
    #[inline]
    fn pos(&self) -> u32 {
        self.pos()
    }
    #[inline]
    fn line(&mut self, span: Span) {
        self.line(span);
    }
    fn height(&mut self, height: Height) {
        self.height(height);
    }
    fn trap(&mut self, code: TrapCode, span: Span) {
        self.trap(code, span);
    }
    #[inline]
    fn jump(&mut self, l: Label) {
        self.j(l);
    }
    fn code(&mut self, code: &[u8]) {
        self.put(code);
    }
    fn finish_from(&mut self, skip: u32) -> Code {
        self.finish_from(skip)
    }
    fn settled(&self, at: u32, skip: u32) -> u32 {
        self.place(at, skip)
    }
}

impl Machine for Rv64 {
    type Reg = Reg;
    type Homes = [u32; 64];
    type Bytes = [u8; 64];
    type Asm = Asm;
    type Cnd = Cnd;
    type Assigner = Assigner;
    type State = State;
    type Case = Reg;
    const NO_BYTES: [u8; 64] = [0; 64];
    const FILES: [u8; 3] = [0, 32, 0];
    const GPRS: u64 = INTS & !(1 << ZERO.0 | 1 << Reg::RA.0 | 1 << SP.0 | 1 << Reg::GP.0 | 1 << Reg::TP.0 | 1 << FP.0 | 1 << CTX.0 | 1 << THREAD.0 | 1 << T.0 | 1 << U.0);
    const VECS: u64 = 0x7fff_ffff << 32;
    const CALLEE: u64 = (abi::CALLEE_SAVED_INTS.0 | abi::CALLEE_SAVED_FLOATS.0) & (Rv64::GPRS | Rv64::VECS);
    const CLOBBERS: u64 = abi::CALLER_SAVED.0 | abi::SOME_VECTORS;
    const LATE: u64 = !(0xff << Reg::A0.0 | 0xff << 32 | 0xff << 42);
    const CTX: Reg = CTX;
    const VIA: Reg = U;
    const VEC_SCRATCH: Reg = F31;
    const INT_SCRATCH: Option<Reg> = Some(T);
    const WIDEST_SLOT: usize = 0;
    const WIDE_VECTOR: u32 = 0;
    const OUT_ALIGN: u32 = 16;
    const LARGEST_TABLE: u128 = 4096;
    fn idle() -> &'static LocalKey<Idle<Rv64>> {
        thread_local!(static IDLE: Idle<Rv64> = const { Cell::new(None) });
        &IDLE
    }
    fn chain_stack(_: bool) -> u32 {
        abi::CHAIN_STACK
    }
    fn expand(f: &Function, _: bool) -> Option<Function> {
        f.has_vectors().then(|| f.without_vectors())
    }
    fn signature(sig: &Sig, _: bool) -> Cow<'_, Sig> {
        if sig.has_vectors() { Cow::Owned(sig.without_vectors()) } else { Cow::Borrowed(sig) }
    }
    fn split(f: &Function, _: bool) -> Vec<(Function, Sources)> {
        if f.has_vectors() { vec![f.without_vectors_and_sources()] } else { vec![] }
    }
    fn set_target(_: &mut State, a: &mut Asm, target: dream_obj::Target, _: bool) {
        a.set_target(target);
    }
    fn clobbers(conv: Conv) -> u64 {
        abi::clobbers(conv).0 | abi::SOME_VECTORS
    }
    #[inline(always)]
    fn keeps(r: Reg, _: Type) -> bool {
        abi::CALLEE_SAVED_FLOATS.has(r)
    }
    #[inline(always)]
    fn callee_saved_for(ty: Type) -> u64 {
        Rv64::CALLEE & if ty.is_gpr() { INTS } else { !INTS }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cnd {
    Is(Branch, Reg, Reg),
    Const(bool),
}
impl Condition for Cnd {
    const FAILED: Cnd = Cnd::Is(BNE, FAILED, ZERO);
    fn known(b: bool) -> Cnd {
        Cnd::Const(b)
    }
    fn constant(self) -> Option<bool> {
        if let Cnd::Const(b) = self { Some(b) } else { None }
    }
    fn negate(self) -> Cnd {
        match self {
            Cnd::Is(o, x, y) => Cnd::Is(o.negate(), x, y),
            Cnd::Const(b) => Cnd::Const(!b),
        }
    }
}

pub fn is_close(off: i64) -> bool {
    off.unsigned_abs() < 1 << 20
}
pub fn known_bits(ty: Type, c: i64) -> i64 {
    match ty.scalar_bits() {
        1 => c & 1,
        64 => c,
        bits => c << (64 - bits) >> (64 - bits),
    }
}

impl CompilerRv<'_> {
    fn is_entered_by_c(&self) -> bool {
        abi::is_entered_by_c(self.f.sig.conv)
    }
    fn saved(&self) -> impl Iterator<Item = (Reg, i32)> + Clone + use<> {
        let saved = if self.f.sig.conv == Conv::Chain { !abi::CHAINED.0 } else { !0 };
        let used = self.used & Rv64::CALLEE & saved | if self.is_entered_by_c() { bit(THREAD) } else { 0 };
        SAVED_INTS.into_iter().chain(SAVED_FLOATS).filter(move |r| used & bit(*r) != 0).zip(1..).map(|(r, k)| (r, -8 * k))
    }
    fn unwind(&self) -> u32 {
        const RETURN_ADDRESS_AND_FP: u32 = 3;
        let places = SAVED_INTS.into_iter().chain(SAVED_FLOATS).zip(1..);
        let saved = self.saved().flat_map(|(r, _)| places.clone().find(|p| p.0 == r)).fold(0, |all, p| all | 1 << p.1);
        dream_obj::FRAME_FROM_S0 | RETURN_ADDRESS_AND_FP | saved
    }
    fn leave_frame(&mut self, framed: bool) {
        if framed {
            for (r, at) in self.saved() {
                self.a.load(if r.is_float() { FLD } else { LD }, r, FP, at);
            }
            self.a.mov(SP, FP);
            self.a.load(LD, Reg::RA, SP, 8);
            self.a.load(LD, FP, SP, 0);
            self.a.rri(ADDI, SP, SP, 16);
        } else if self.frame_bytes != 0 {
            self.a.rri(ADDI, SP, SP, self.frame_bytes);
        }
        if self.f.attrs.own_stack {
            self.a.give_stack_back();
        }
    }
    #[inline]
    fn slot_place(&mut self, slot: i32) -> (Reg, i32) {
        let (base, off) = if slot >= INCOMING { (FP, slot - INCOMING + 16) } else { (SP, slot) };
        if imm::fits12(off as i64) {
            return (base, off);
        }
        let (pages, low) = imm::high_and_low(off as i64);
        self.a.lui(FAR, pages as i32);
        self.a.rrr(ADD, FAR, FAR, base);
        (FAR, low)
    }
    pub fn float_bits(&mut self, r: Reg, double: bool, bits: u64) {
        let from = if bits == 0 {
            ZERO
        } else {
            self.a.mov_imm(T, if double { bits as i64 } else { bits as i32 as i64 });
            T
        };
        self.a.rr(if double { FMV_D_X } else { FMV_W_X }, r, from);
    }
    pub fn helper(&mut self, k: usize) {
        self.makes_calls = true;
        let l = match self.own.helpers[k] {
            Some(l) => l,
            None => *self.own.helpers[k].insert(self.a.label()),
        };
        self.a.call(l);
    }
}

impl Frames<Rv64> for CompilerRv<'_> {
    fn start(&mut self) {
        self.a.buf.resize(PROLOGUE_ROOM, 0);
    }
    fn reset_state(&mut self) {
        self.own.helpers = [None; HELPERS];
    }
    fn at_block(&mut self) {}
    fn finish_frame(&mut self) -> Frame {
        let size = (self.frame + 15) & !15;
        self.frame_bytes = size;
        let framed = self.makes_calls || self.saved().next().is_some() || self.realign != 0 || self.incoming_bytes != 0 || size > LARGEST_FRAMELESS;
        if self.shares_epilogue || self.returns_at_end {
            self.a.bind(self.epilogue);
            self.leave_frame(framed);
            self.a.ret();
        }
        for k in 0..self.tails.len() {
            let (label, to) = self.tails[k];
            self.a.bind(Label(label));
            self.leave_frame(framed);
            match to {
                Jump::Sym(f) => self.a.jump_sym(Sym::Func(f)),
                Jump::Register => self.a.jr(U),
            }
        }
        let start = self.a.mark();
        if self.f.attrs.own_stack {
            self.a.take_stack(Reg::A1);
        }
        let saves = if framed { (self.saved().count() as u32 * 8).next_multiple_of(16) as i32 } else { 0 };
        let room = (size + self.realign + saves) as u32;
        if framed {
            self.a.rri(ADDI, SP, SP, -16);
            self.a.store(SD, Reg::RA, SP, 8);
            self.a.store(SD, FP, SP, 0);
            self.a.mov(FP, SP);
        }
        self.a.grow_stack(room);
        if framed {
            for (r, at) in self.saved() {
                self.a.store(if r.is_float() { FSD } else { SD }, r, FP, at);
            }
        }
        if self.realign != 0 {
            self.a.add_far(T, SP, self.realign as i64, U);
            self.a.mov_imm(U, -(self.realign as i64));
            self.a.rrr(AND, SP, T, U);
        }
        if self.is_entered_by_c() {
            self.a.find_thread();
        }
        let skip = self.a.lead(start, PROLOGUE_ROOM);
        let above = if framed { 16 + saves } else { 0 };
        Frame { skip, size: if framed { 16 } else { 0 } + room + self.extra_stack, below: if self.realign != 0 { 0 } else { size + above }, unwind: if framed { self.unwind() } else { 0 } }
    }
    fn finish_code(&mut self) {
        for (k, emit) in memory::EMITTERS.iter().chain(bits::EMITTERS).enumerate() {
            if let Some(l) = self.own.helpers[k] {
                self.a.bind(l);
                emit(&mut self.a);
            }
        }
    }
    #[inline]
    fn load_slot(&mut self, r: Reg, ty: Type, slot: i32) {
        let (base, off) = self.slot_place(slot);
        let form = match r.is_float() {
            false => LD,
            true if ty == Type::F32 => FLW,
            true => FLD,
        };
        self.a.load(form, r, base, off);
    }
    #[inline]
    fn store_slot(&mut self, slot: i32, ty: Type, r: Reg) {
        let (base, off) = self.slot_place(slot);
        let form = match r.is_float() {
            false => SD,
            true if ty == Type::F32 => FSW,
            true => FSD,
        };
        self.a.store(form, r, base, off);
    }
    fn store_remat(&mut self, slot: i32, v: Value) {
        let i = *self.inf(v);
        if i.aux == 0 && matches!(i.kind, Kind::Iconst | Kind::Fconst) {
            return self.store_slot(slot, Type::I64, ZERO);
        }
        let r = if i.ty.is_gpr() { U } else { F31 };
        self.materialize(v, r);
        self.store_slot(slot, i.ty, r);
    }
    #[inline]
    fn copy(&mut self, d: Reg, s: Reg, _: Type) {
        if d != s {
            self.copy_whole(d, s, true);
        }
    }
    fn copy_whole(&mut self, d: Reg, s: Reg, _: bool) {
        match (d.is_float(), s.is_float()) {
            (false, false) => self.a.mov(d, s),
            (true, true) => self.a.fmov(d, s),
            _ => unreachable!("a value stays in its class of registers: {d:?} {s:?} @{}", self.m.decls[self.id].name),
        }
    }
    fn exchange(&mut self, _: Reg, _: Reg) {
        unreachable!("cycles of moves go through a scratch register")
    }
    fn materialize(&mut self, v: Value, r: Reg) {
        let i = *self.inf(v);
        match i.kind {
            Kind::Normal => {
                assert!(i.slot >= 0, "{v} has no location in @{}", self.m.decls[self.id].name);
                self.load_slot(r, i.ty, i.slot)
            }
            Kind::Iconst => self.a.mov_imm(r, known_bits(i.ty, i.aux)),
            Kind::Fconst => self.float_bits(r, i.ty == Type::F64, i.aux as u64),
            Kind::SlotAddr => {
                let at = self.slot_at[(i.aux >> 32) as usize] as i64 + i.aux as i32 as i64;
                self.a.add_far(r, SP, at, r);
            }
            Kind::GlobalAddr => {
                let off = i.aux as i32 as i64;
                let close = if is_close(off) { off } else { 0 };
                self.a.address(r, RelocTarget::Sym(Sym::Global(GlobalId((i.aux >> 32) as u32))), close);
                self.a.add_far(r, r, off - close, T);
            }
            Kind::FuncAddr => self.a.address(r, RelocTarget::Sym(Sym::Func(FuncId(i.aux as u32))), 0),
            Kind::Ctx => self.a.mov(r, CTX),
            Kind::Addr => self.compute_address(v, r),
            Kind::Vconst => unreachable!("vectors became scalars"),
            Kind::Load | Kind::Cmp => unreachable!("a deferred value used as a register"),
        }
    }
}

impl Control<Rv64> for CompilerRv<'_> {
    fn privileged(&mut self, op: PrivilegedOp, _: u32, _: [Value; 2], _: Value) {
        unreachable!("{op} is no instruction of RISC-V")
    }
    #[inline]
    fn jump_if(&mut self, c: Cnd, l: Label) {
        match c {
            Cnd::Is(o, x, y) => self.a.branch(o, x, y, l),
            Cnd::Const(true) => self.a.j(l),
            Cnd::Const(false) => {}
        }
    }
    fn go_home(&mut self) {
        self.a.j(self.epilogue);
    }
    fn call_to(&mut self, direct: Option<FuncId>, _: &Sig) {
        match direct {
            Some(g) => self.a.call_sym(Sym::Func(g)),
            None => self.a.call_reg(U),
        }
    }
    fn outcome(&mut self, failed: bool) {
        self.a.rri(ADDI, FAILED, ZERO, failed as i32);
    }
    fn reserve_tail(&mut self, _: Jump) {
        let l = self.a.label();
        self.a.j(l);
        self.tails.last_mut().unwrap().0 = l.0;
    }
    fn case_registers(&mut self, val: Value, ty: Type, dense: bool, _: bool) -> Reg {
        let value = self.reg(val);
        if ty.scalar_bits() >= 32 {
            return value;
        }
        let t = if dense { T } else { self.gpr_temp() };
        self.extend(t, value, ty, true);
        t
    }
    fn jump_key(&mut self, value: Reg, _: Type, key: i64, cc: Cc, l: Label) {
        let k = self.constant(key, U);
        let c = condition_of(cc, value, k);
        self.jump_if(c, l);
    }
    fn jump_table(&mut self, value: Reg, ty: Type, min: i64, range: i64, default: Label, table: impl Iterator<Item = Label>) {
        let narrow = ty.scalar_bits() <= 32;
        self.a.mov_imm(U, min.wrapping_neg());
        self.a.rrr(ADD, T, value, U);
        if narrow {
            self.a.shift(SLLI, T, T, 32);
            self.a.shift(SRLI, T, T, 32);
        }
        self.a.mov_imm(U, range);
        self.a.branch(BLTU, U, T, default);
        let table = self.a.table(table);
        self.a.jump_through(table, T, false);
    }
    fn syscall(&mut self, args: List<Value>, result: Value) {
        const REGS: [Reg; 7] = [Reg::A7, Reg::A0, Reg::A1, Reg::A2, Reg::A3, Reg::A4, Reg::A5];
        let f = self.f;
        let vals = &f.vals[args];
        self.fixed_args(vals, &REGS, 0xff << Reg::A0.0);
        self.a.plain(ECALL);
        self.bury_args(vals);
        self.define(result, Reg::A0);
    }
    fn switch_stack(&mut self, vals: [Value; 4], result: Value) {
        let moves = vals[3].is_some();
        let vals = &vals[..if moves { 4 } else { 3 }];
        self.fixed_args(vals, &[Reg::A1, Reg::A2, Reg::A0, Reg::A3][..vals.len()], Rv64::CLOBBERS);
        self.makes_calls = true;
        let kept = SAVED_INTS.into_iter().filter(|r| ![FP, THREAD].contains(r)).chain(SAVED_FLOATS).zip(0..);
        let room = (kept.clone().count() as u32 * 8).next_multiple_of(16) as i32;
        self.extra_stack = self.extra_stack.max((room + abi::SWITCH_IMAGE) as u32);
        self.a.rri(ADDI, Reg::SP, Reg::SP, -room);
        for (r, k) in kept.clone() {
            self.a.store(if r.is_float() { FSD } else { SD }, r, Reg::SP, 8 * k);
        }
        self.a.switch_stack(Reg::A1, Reg::A2, moves.then_some(Reg::A3));
        for (r, k) in kept {
            self.a.load(if r.is_float() { FLD } else { LD }, r, Reg::SP, 8 * k);
        }
        self.a.rri(ADDI, Reg::SP, Reg::SP, room);
        self.bury_args(vals);
        self.define(result, Reg::A0);
    }
    fn thread_ptr(&mut self, v: Value) {
        let r = self.result(v);
        self.a.mov(r, THREAD);
    }
    fn cycle_count(&mut self, v: Value) {
        let r = self.result(v);
        self.a.csr(CSRRS, r, TIME, ZERO);
    }
}

impl Vectors for CompilerRv<'_> {
    fn vec_cmp(&mut self, _: Value, _: Cc, _: Value, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn vec_fcmp(&mut self, _: Value, _: Fcc, _: Value, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn splat(&mut self, _: Value, _: Type, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn extract(&mut self, _: Value, _: Value, _: u8) {
        unreachable!("vectors became scalars")
    }
    fn insert(&mut self, _: Value, _: Value, _: Value, _: u8) {
        unreachable!("vectors became scalars")
    }
    fn shuffle(&mut self, _: Value, _: Value, _: Value, _: ConstId) {
        unreachable!("vectors became scalars")
    }
    fn shuffle_bytes(&mut self, _: Value, _: Value, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn reduce(&mut self, _: Value, _: RedOp, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn digest(&mut self, _: Value, _: DigestOp, _: Value, _: Value) {
        unreachable!("vectors became scalars")
    }
    fn sha(&mut self, _: Value, _: ShaOp, _: Value, _: Value, _: Value) {
        unreachable!("vectors became scalars")
    }
}

pub fn condition_of(cc: Cc, x: Reg, y: Reg) -> Cnd {
    match cc {
        Cc::Eq => Cnd::Is(BEQ, x, y),
        Cc::Ne => Cnd::Is(BNE, x, y),
        Cc::Slt => Cnd::Is(BLT, x, y),
        Cc::Sge => Cnd::Is(BGE, x, y),
        Cc::Sgt => Cnd::Is(BLT, y, x),
        Cc::Sle => Cnd::Is(BGE, y, x),
        Cc::Ult => Cnd::Is(BLTU, x, y),
        Cc::Uge => Cnd::Is(BGEU, x, y),
        Cc::Ugt => Cnd::Is(BLTU, y, x),
        Cc::Ule => Cnd::Is(BGEU, y, x),
    }
}
