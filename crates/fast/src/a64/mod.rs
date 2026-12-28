mod float;
mod int;
mod memory;
mod vector;

use crate::Compiler;
use crate::analyze::*;
use crate::edges::{Jump, Move};
use crate::machine::*;
use crate::regs::*;
use dream_a64::abi::{self, Assigner, CTX, SAVED_PAIRS, THREAD};
use dream_a64::op::*;
use dream_a64::{Asm, Encode, imm};
use dream_base::{List, Span};
use dream_ir::*;
use dream_obj::{Code, Height, Label, Os};
use std::cell::Cell;
use std::thread::LocalKey;

const FAR: Reg = Reg::X16;
const TEMP: Reg = Reg::X17;
const V31: Reg = Reg::v(31);
const PROLOGUE_ROOM: usize = 32;
const LARGEST_FRAMELESS: i32 = 0xfff * 16;
const BRANCH: u32 = 0x1400_0000;
const BRANCH_FIELD: u32 = (1 << 26) - 1;

pub use dream_a64::Reg;
use dream_a64::Mem as At;

pub struct A64;
type Compiler64<'a> = Compiler<'a, A64>;

pub struct State {
    helpers: [Option<Label>; memory::HELPERS],
    pub os: Os,
}
impl Default for State {
    fn default() -> State {
        State { helpers: [None; memory::HELPERS], os: Os::Linux }
    }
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
        self.0 >= 32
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
        abi::parts(ty)
    }
    #[inline]
    fn arg(&mut self, p: &Param) -> Place<Reg> {
        place(Assigner::arg(self, &Param { ty: abi::part_type(p.ty), ..*p }))
    }
    #[inline]
    fn ret(&mut self, ty: Type) -> Place<Reg> {
        place(Assigner::ret(self, abi::part_type(ty)))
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
        self.b(l);
    }
    fn code(&mut self, code: &[u8]) {
        for w in code.chunks(4) {
            self.word(u32::from_le_bytes(w.try_into().unwrap()));
        }
    }
    fn finish_from(&mut self, skip: u32) -> Code {
        self.finish_from(skip)
    }
}

impl Machine for A64 {
    type Reg = Reg;
    type Homes = [u32; 64];
    type Bytes = [u8; 64];
    type Asm = Asm;
    type Cnd = Cnd;
    type Assigner = Assigner;
    const FILES: [u8; 3] = [0, 32, 0];
    type State = State;
    type Case = Reg;
    const NO_BYTES: [u8; 64] = [0; 64];
    const GPRS: u64 = 0xffff | 0xff << 19;
    const VECS: u64 = 0x7fff_ffff << 32;
    const CALLEE: u64 = 0xff << 19 | abi::CALLEE_SAVED_LOW_HALVES.0;
    const CLOBBERS: u64 = abi::CALLER_SAVED.0;
    const LATE: u64 = !(0xff | 0xff << 32 | 0xff << 48);
    const CTX: Reg = CTX;
    const VIA: Reg = TEMP;
    const VEC_SCRATCH: Reg = V31;
    const INT_SCRATCH: Option<Reg> = Some(FAR);
    const WIDEST_SLOT: usize = 1;
    const WIDE_VECTOR: u32 = 0;
    const OUT_ALIGN: u32 = 16;
    const LARGEST_TABLE: u128 = 4096;
    const PARTS: &'static [u32] = &[legalize::LARGEST, abi::PART];
    fn idle() -> &'static LocalKey<Idle<A64>> {
        thread_local!(static IDLE: Idle<A64> = const { Cell::new(None) });
        &IDLE
    }
    fn expand(f: &Function, _: bool) -> Option<Function> {
        if !f.has_wider_or_masked(abi::PART) {
            return None;
        }
        let halves = f.has_wide_or_masked().then(|| f.halved(true, &|_, _| false));
        let f = halves.as_ref().unwrap_or(f);
        Some(f.halved_to(abi::PART, true, &|_, _| false))
    }
    fn set_target(own: &mut State, a: &mut Self::Asm, target: dream_obj::Target, _: bool) {
        a.set_target(target);
        own.os = target.os;
    }
    fn clobbers(conv: Conv) -> u64 {
        abi::clobbers(conv).0
    }
    #[inline(always)]
    fn keeps(r: Reg, ty: Type) -> bool {
        abi::CALLEE_SAVED_LOW_HALVES.has(r) && ty.bytes() <= 8
    }
    #[inline(always)]
    fn callee_saved_for(ty: Type) -> u64 {
        if ty.is_gpr() {
            0xff << 19
        } else if ty.bytes() <= 8 {
            abi::CALLEE_SAVED_LOW_HALVES.0
        } else {
            0
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cnd {
    Is(Cond),
    Zero { width: Width, reg: Reg, not: bool },
    Bit { reg: Reg, bit: u32, set: bool },
    Const(bool),
}
impl Condition for Cnd {
    const FAILED: Cnd = Cnd::Is(Cond::Hs);
    fn known(b: bool) -> Cnd {
        Cnd::Const(b)
    }
    fn constant(self) -> Option<bool> {
        if let Cnd::Const(b) = self { Some(b) } else { None }
    }
    fn negate(self) -> Cnd {
        match self {
            Cnd::Is(c) => Cnd::Is(c.negate()),
            Cnd::Zero { width, reg, not } => Cnd::Zero { width, reg, not: !not },
            Cnd::Bit { reg, bit, set } => Cnd::Bit { reg, bit, set: !set },
            Cnd::Const(b) => Cnd::Const(!b),
        }
    }
}

pub fn cond_of(cc: Cc) -> Cond {
    match cc {
        Cc::Eq => Cond::Eq,
        Cc::Ne => Cond::Ne,
        Cc::Slt => Cond::Lt,
        Cc::Sle => Cond::Le,
        Cc::Sgt => Cond::Gt,
        Cc::Sge => Cond::Ge,
        Cc::Ult => Cond::Lo,
        Cc::Ule => Cond::Ls,
        Cc::Ugt => Cond::Hi,
        Cc::Uge => Cond::Hs,
    }
}
#[inline]
pub fn width_of(ty: Type) -> Width {
    if ty.scalar_bytes() == 8 { Width::X } else { Width::W }
}
fn load_form(vec: bool, bytes: u32) -> Access {
    match (vec, bytes) {
        (false, 1) => LDRB,
        (false, 2) => LDRH,
        (false, 4) => LDR_W,
        (false, _) => LDR_X,
        (true, 1) => LDR_B,
        (true, 2) => LDR_H,
        (true, 4) => LDR_S,
        (true, 8) => LDR_D,
        _ => LDR_Q,
    }
}
fn store_form(vec: bool, bytes: u32) -> Access {
    match (vec, bytes) {
        (false, 1) => STRB,
        (false, 2) => STRH,
        (false, 4) => STR_W,
        (false, _) => STR_X,
        (true, 1) => STR_B,
        (true, 2) => STR_H,
        (true, 4) => STR_S,
        (true, 8) => STR_D,
        _ => STR_Q,
    }
}
fn slot_bytes(ty: Type) -> u32 {
    match (ty.is_gpr(), ty.bytes()) {
        (true, 8) => 8,
        (true, _) => 4,
        (false, n) => n.next_power_of_two().max(8),
    }
}

impl Compiler64<'_> {
    fn is_entered_by_c(&self) -> bool {
        abi::is_entered_by_c(self.f.sig.conv)
    }
    fn pairs(&self) -> impl DoubleEndedIterator<Item = usize> + Clone + use<> {
        let saved = if self.f.sig.conv == Conv::Chain { !abi::CHAINED.0 } else { !0 };
        let used = self.used & A64::CALLEE & saved | if self.is_entered_by_c() { bit(THREAD) } else { 0 };
        (0..SAVED_PAIRS.len()).filter(move |k| {
            let (a, b) = SAVED_PAIRS[*k];
            used & (bit(a) | bit(b)) != 0
        })
    }
    fn leave_frame(&mut self, framed: bool) {
        if !framed {
            if self.frame_bytes != 0 {
                self.move_sp(ADD, Reg::SP, self.frame_bytes as u32);
            }
        } else {
            self.leave_record();
        }
        self.a.height(Height::from_caller(0));
        if self.f.attrs.own_stack {
            self.a.give_stack_back();
        }
    }
    fn leave_record(&mut self) {
        let pairs = self.pairs();
        if self.frame_bytes + self.realign != 0 {
            self.a.alu_imm12(SUB, Width::X, Reg::SP, Reg::FP, pairs.clone().count() as u32 * 16);
        }
        for k in pairs.rev() {
            let (x, y) = SAVED_PAIRS[k];
            self.a.pair(if x.is_vec() { LDP_D } else { LDP_X }, y, x, At::Post(Reg::SP, 16));
        }
        self.a.pair(LDP_X, Reg::FP, Reg::LR, At::Post(Reg::SP, 16));
    }
    fn move_sp(&mut self, op: Alu, from: Reg, by: u32) {
        if by < 1 << 24 {
            let mut from = from;
            if by >> 12 != 0 {
                self.a.alu_imm12(op, Width::X, Reg::SP, from, 1 << 12 | by >> 12);
                from = Reg::SP;
            }
            if by & 0xfff != 0 {
                self.a.alu_imm12(op, Width::X, Reg::SP, from, by & 0xfff);
            }
        } else {
            self.a.mov_imm(FAR, by as u64);
            self.a.alu_extend(op, Width::X, Reg::SP, from, FAR, Extend::Uxtx, 0);
        }
    }
    fn patch(&mut self, at: u32, to: u32) {
        let distance = (to as i32 - at as i32) >> 2;
        assert!(distance.unsigned_abs() < 1 << 25, "a function is too large for its jumps");
        self.a.buf[at as usize / 4] = BRANCH | distance as u32 & BRANCH_FIELD;
    }

    pub fn add_far(&mut self, d: Reg, base: Reg, off: i64, t: Reg) {
        let (op, n) = if off < 0 { (SUB, off.unsigned_abs()) } else { (ADD, off as u64) };
        if let Some(field) = imm::arithmetic(n) {
            if off == 0 && base == d {
                return;
            }
            self.a.alu_imm12(op, Width::X, d, base, field);
        } else if n < 1 << 24 {
            self.a.alu_imm12(op, Width::X, d, base, 1 << 12 | (n >> 12) as u32);
            self.a.alu_imm12(op, Width::X, d, d, n as u32 & 0xfff);
        } else {
            self.a.mov_imm(t, off as u64);
            self.a.alu_extend(ADD, Width::X, d, base, t, Extend::Uxtx, 0);
        }
    }
    #[inline]
    fn slot_at(&mut self, form: Access, slot: i32) -> At {
        let (base, off) = if slot >= INCOMING { (Reg::FP, slot - INCOMING + 16) } else { (Reg::SP, slot) };
        if form.scaled(off as i64) || (-256..256).contains(&off) {
            return At::Off(base, off);
        }
        if off & ((1 << form.log2()) - 1) != 0 {
            self.add_far(FAR, base, off as i64, FAR);
            return At::base(FAR);
        }
        self.add_far(FAR, base, off as i64 & !0xfff, FAR);
        At::Off(FAR, off & 0xfff)
    }
    pub fn literal(&mut self, r: Reg, bytes: &[u8]) {
        self.a.load_literal(r, bytes);
    }
    pub fn float_bits(&mut self, r: Reg, double: bool, bits: u64) {
        let field = if double { imm::float64(bits) } else { imm::float32(bits as u32) };
        if let Some(field) = field {
            return self.a.fmov_imm(double, r, field);
        }
        let lane = if double { bits } else { bits & 0xffff_ffff | bits << 32 };
        if let Some(m) = imm::modified(lane) {
            return self.a.movi(false, r, m);
        }
        self.literal(r, &bits.to_le_bytes()[..if double { 8 } else { 4 }]);
    }
    pub fn vector_bytes(&mut self, r: Reg, bytes: &[u8]) {
        let mut lane = [0; 8];
        for (k, b) in lane.iter_mut().enumerate() {
            *b = bytes[k % bytes.len()];
        }
        if bytes.chunks(8).all(|c| c == &lane[..c.len()])
            && let Some(m) = imm::modified(u64::from_le_bytes(lane))
        {
            return self.a.movi(bytes.len() > 8, r, m);
        }
        self.literal(r, bytes);
    }
    pub fn flags(&mut self, c: Cnd) -> Cnd {
        match c {
            Cnd::Zero { width, reg, not } => {
                self.a.alu(SUBS, width, Reg::ZR, reg, Reg::ZR);
                Cnd::Is(if not { Cond::Ne } else { Cond::Eq })
            }
            Cnd::Bit { reg, bit, set } => {
                let field = imm::logical(1 << bit, 64).unwrap();
                self.a.logic_field(ANDS, Width::X, Reg::ZR, reg, field);
                Cnd::Is(if set { Cond::Ne } else { Cond::Eq })
            }
            c => c,
        }
    }
}

impl Frames<A64> for Compiler64<'_> {
    fn start(&mut self) {
        self.a.room(PROLOGUE_ROOM);
        for _ in 0..PROLOGUE_ROOM {
            self.a.nop();
        }
    }
    fn reset_state(&mut self) {
        self.own.helpers = [None; memory::HELPERS];
    }
    fn at_block(&mut self) {}
    fn finish_frame(&mut self) -> Frame {
        let size = (self.frame + 15) & !15;
        self.frame_bytes = size;
        let pairs = self.pairs();
        let framed = self.makes_calls
            || self.own.helpers.iter().any(|h| h.is_some())
            || pairs.clone().next().is_some()
            || self.realign != 0
            || self.incoming_bytes != 0
            || size > LARGEST_FRAMELESS;
        let restores = framed || size != 0 || self.f.attrs.own_stack;
        if self.shares_epilogue || self.returns_at_end {
            let at = self.a.pos();
            self.leave_frame(framed);
            self.a.ret();
            self.a.height(Height::BODY);
            for k in 0..self.returns.len() {
                let from = self.returns[k];
                if restores {
                    self.patch(from, at);
                } else {
                    self.a.buf[from as usize / 4] = 0xd65f_03c0;
                }
            }
        }
        for k in 0..self.tails.len() {
            let (at, to) = self.tails[k];
            if restores {
                let here = self.a.pos();
                self.patch(at, here);
                self.leave_frame(framed);
                match to {
                    Jump::Sym(f) => self.a.b_sym(Sym::Func(f)),
                    Jump::Register => self.a.br(TEMP),
                }
                self.a.height(Height::BODY);
            } else {
                match to {
                    Jump::Sym(f) => {
                        self.a.b_sym(Sym::Func(f));
                        self.a.buf.pop();
                        self.a.relocs.last_mut().unwrap().offset = at;
                    }
                    Jump::Register => {
                        self.a.br(TEMP);
                        let word = self.a.buf.pop().unwrap();
                        self.a.buf[at as usize / 4] = word;
                    }
                }
            }
        }
        self.a.room(2 * PROLOGUE_ROOM);
        let end = self.a.buf.len();
        let relocs = self.a.relocs.len();
        let heights = self.a.heights.len();
        self.a.height(Height::from_caller(0));
        let count = pairs.clone().count() as i32;
        let mut unwind = if framed { abi::UNWIND_FRAME } else { abi::UNWIND_FRAMELESS | (size as u32 / 16) << 12 };
        if self.f.attrs.own_stack {
            self.a.take_stack(Reg::X1);
        }
        if framed {
            self.a.pair(STP_X, Reg::FP, Reg::LR, At::Pre(Reg::SP, -16));
            self.a.height(Height::from_caller(16));
            self.a.mov_sp(Reg::FP, Reg::SP);
            for (k, n) in pairs.zip(2..) {
                let (x, y) = SAVED_PAIRS[k];
                self.a.pair(if x.is_vec() { STP_D } else { STP_X }, y, x, At::Pre(Reg::SP, -16));
                self.a.height(Height::from_caller(16 * n));
                unwind |= abi::UNWIND_PAIRS[k];
            }
            self.a.height(Height::BODY);
        }
        let room = (size + self.realign) as u32;
        if room != 0 {
            self.move_sp(SUB, Reg::SP, room);
            self.a.height(Height::BODY);
            self.a.probe_stack(room);
        }
        self.a.height(Height::BODY);
        if self.realign != 0 {
            self.add_far(FAR, Reg::SP, self.realign as i64, TEMP);
            self.a.logic_field(AND, Width::X, Reg::SP, FAR, imm::logical(-(self.realign as i64) as u64, 64).unwrap());
        }
        if self.is_entered_by_c() {
            self.a.find_thread(self.f.sig.conv);
        }
        let n = self.a.buf.len() - end;
        assert!(n <= PROLOGUE_ROOM);
        let skip = PROLOGUE_ROOM - n;
        self.a.buf.copy_within(end.., skip);
        self.a.relocs[relocs..].iter_mut().for_each(|r| r.offset -= 4 * (end - skip) as u32);
        self.a.heights[heights..].iter_mut().for_each(|h| h.0 -= 4 * (end - skip) as u32);
        self.a.buf.truncate(end);
        let above = if framed { 16 + count * 16 } else { 0 };
        Frame {
            skip: skip as u32 * 4,
            size: above as u32 + room + self.extra_stack,
            below: if self.realign != 0 { 0 } else { size + above },
            unwind,
        }
    }
    fn finish_code(&mut self) {
        self.emit_helpers();
    }
    #[inline]
    fn load_slot(&mut self, r: Reg, ty: Type, slot: i32) {
        let form = load_form(r.is_vec(), slot_bytes(ty));
        let m = self.slot_at(form, slot);
        self.a.load(form, r, m);
    }
    #[inline]
    fn store_slot(&mut self, slot: i32, ty: Type, r: Reg) {
        let form = store_form(r.is_vec(), slot_bytes(ty));
        let m = self.slot_at(form, slot);
        self.a.store(form, r, m);
    }
    fn store_packed(&mut self, m: &Move) {
        let r = if m.src != ON_STACK {
            Reg(m.src)
        } else {
            let t = if m.ty.is_gpr() { TEMP } else { V31 };
            if m.src_slot >= 0 { self.load_slot(t, m.ty, m.src_slot) } else { self.materialize(Value(m.val), t) }
            t
        };
        let form = store_form(!m.ty.is_gpr(), m.ty.bytes());
        let at = self.slot_at(form, m.dst_slot);
        self.a.store(form, r, at);
    }
    fn store_remat(&mut self, slot: i32, v: Value) {
        let i = *self.inf(v);
        if i.aux == 0 && matches!(i.kind, Kind::Iconst | Kind::Fconst) {
            return self.store_slot(slot, Type::I64, Reg::ZR);
        }
        let r = if i.ty.is_gpr() { TEMP } else { V31 };
        self.materialize(v, r);
        self.store_slot(slot, i.ty, r);
    }
    #[inline]
    fn copy(&mut self, d: Reg, s: Reg, ty: Type) {
        if d == s {
            return;
        }
        match (d.is_vec(), s.is_vec()) {
            (true, true) => self.a.vmov(d, s),
            _ => self.a.fmov(if ty.bytes() > 4 { Width::X } else { Width::W }, d, s),
        }
    }
    fn copy_whole(&mut self, d: Reg, s: Reg, _: bool) {
        if d.is_vec() { self.a.vmov(d, s) } else { self.a.mov(Width::X, d, s) }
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
            Kind::Iconst => {
                let c = match i.ty {
                    Type::B1 => i.aux as u64 & 1,
                    ty if ty.bytes() < 8 => i.aux as u64 & 0xffff_ffff,
                    _ => i.aux as u64,
                };
                self.a.mov_imm(r, c);
            }
            Kind::Fconst => self.float_bits(r, i.ty == Type::F64, i.aux as u64),
            Kind::Vconst => {
                let f = self.f;
                self.vector_bytes(r, &f.consts[ConstId(i.aux as u32)]);
            }
            Kind::SlotAddr => {
                let at = self.slot_at[(i.aux >> 32) as usize] as i64 + i.aux as i32 as i64;
                self.add_far(r, Reg::SP, at, r);
            }
            Kind::GlobalAddr => {
                let (global, off) = (GlobalId((i.aux >> 32) as u32), i.aux as i32);
                let close = if off.unsigned_abs() < 1 << 20 { off } else { 0 };
                self.a.address(r, Sym::Global(global), close as i64);
                if close != off {
                    self.add_far(r, r, off as i64, FAR);
                }
            }
            Kind::FuncAddr => self.a.address(r, Sym::Func(FuncId(i.aux as u32)), 0),
            Kind::Ctx => self.a.mov(Width::X, r, CTX),
            Kind::Addr => self.compute_address(v, r),
            Kind::Load | Kind::Cmp => unreachable!("a deferred value used as a register"),
        }
    }
}

impl Control<A64> for Compiler64<'_> {
    #[inline]
    fn jump_if(&mut self, c: Cnd, l: Label) {
        match c {
            Cnd::Is(c) => self.a.b_if(c, l),
            Cnd::Zero { width, reg, not: false } => self.a.cbz(width, reg, l),
            Cnd::Zero { width, reg, not: true } => self.a.cbnz(width, reg, l),
            Cnd::Bit { reg, bit, set: false } => self.a.tbz(reg, bit, l),
            Cnd::Bit { reg, bit, set: true } => self.a.tbnz(reg, bit, l),
            Cnd::Const(true) => self.a.b(l),
            Cnd::Const(false) => {}
        }
    }
    fn go_home(&mut self) {
        self.a.word(BRANCH);
        *self.returns.last_mut().unwrap() = self.a.pos() - 4;
    }
    fn call_to(&mut self, direct: Option<FuncId>, _: &Sig) {
        match direct {
            Some(g) => self.a.bl_sym(Sym::Func(g)),
            None => self.a.blr(TEMP),
        }
    }
    fn outcome(&mut self, failed: bool) {
        self.a.alu(if failed { SUBS } else { ADDS }, Width::X, Reg::ZR, Reg::ZR, Reg::ZR);
    }
    fn reserve_tail(&mut self, _: Jump) {
        self.a.word(BRANCH);
        self.tails.last_mut().unwrap().0 = self.a.pos() - 4;
    }
    fn case_registers(&mut self, val: Value, ty: Type, dense: bool, _: bool) -> Reg {
        let value = self.reg(val);
        let bits = ty.scalar_bits();
        if bits >= 32 {
            return value;
        }
        let t = if dense { TEMP } else { self.gpr_temp() };
        self.a.field(SBFM, Width::W, t, value, 0, bits);
        t
    }
    fn jump_key(&mut self, value: Reg, ty: Type, key: i64, cc: Cc, l: Label) {
        if key == 0 && cc == Cc::Eq {
            return self.a.cbz(width_of(ty), value, l);
        }
        self.compare_imm(width_of(ty), value, key);
        self.a.b_if(cond_of(cc), l);
    }
    fn jump_table(&mut self, value: Reg, ty: Type, min: i64, range: i64, default: Label, table: impl Iterator<Item = Label>) {
        let w = width_of(ty);
        self.add_imm(w, TEMP, value, min.wrapping_neg(), FAR);
        self.compare_imm(w, TEMP, range);
        self.a.b_if(Cond::Hi, default);
        let start = self.a.label();
        let count = range as usize + 1;
        self.a.room(count + 8);
        self.a.adr(FAR, start);
        self.a.load(LDRSW, TEMP, At::Index(FAR, TEMP, Extend::Uxtw, true));
        self.a.alu(ADD, Width::X, FAR, FAR, TEMP);
        self.a.br(FAR);
        self.a.bind(start);
        self.a.jump_table(count, table);
    }
    fn syscall(&mut self, args: List<Value>, result: Value) {
        const REGS: [Reg; 8] = [Reg::X8, Reg::X0, Reg::X1, Reg::X2, Reg::X3, Reg::X4, Reg::X5, Reg::X6];
        let f = self.f;
        let vals = &f.vals[args];
        self.fixed_args(vals, &REGS, 0xffff);
        let is_apple = self.own.os.is_apple();
        if is_apple {
            self.a.mov(Width::X, Reg::X16, Reg::X8);
        }
        self.a.svc(if is_apple { 0x80 } else { 0 });
        if self.own.os.is_bsd() {
            self.a.sel(CSNEG, Width::X, Reg::X0, Reg::X0, Reg::X0, Cond::Lo);
        }
        self.bury_args(vals);
        self.define(result, Reg::X0);
    }
    fn privileged(&mut self, op: PrivilegedOp, n: u32, args: [Value; 2], result: Value) {
        self.fixed_args(&args, &[Reg::X0, Reg::X1], 0xffff);
        self.a.privileged(op, n);
        self.bury_args(&args);
        self.define(result, Reg::X0);
    }
    fn switch_stack(&mut self, vals: [Value; 4], result: Value) {
        let moves = vals[3].is_some();
        let vals = &vals[..if moves { 4 } else { 3 }];
        self.fixed_args(vals, &[Reg::X1, Reg::X2, Reg::X0, Reg::X3][..vals.len()], A64::CLOBBERS);
        self.makes_calls = true;
        const IMAGE: [(Reg, Reg); 9] = [
            (Reg::X19, Reg::X20),
            (Reg::X21, Reg::X22),
            (Reg::X23, Reg::X24),
            (Reg::X25, Reg::X26),
            (CTX, Reg::ZR),
            (Reg::v(8), Reg::v(9)),
            (Reg::v(10), Reg::v(11)),
            (Reg::v(12), Reg::v(13)),
            (Reg::v(14), Reg::v(15)),
        ];
        const KEPT: i32 = 16 * IMAGE.len() as i32;
        self.extra_stack = self.extra_stack.max((KEPT + abi::SWITCH_IMAGE) as u32);
        for (k, (x, y)) in IMAGE.into_iter().enumerate() {
            let at = if k == 0 { At::Pre(Reg::SP, -KEPT) } else { At::Off(Reg::SP, 16 * k as i32) };
            self.a.pair(if x.is_vec() { STP_D } else { STP_X }, x, y, at);
        }
        let resume = self.a.label();
        self.a.adr(FAR, resume);
        self.a.pair(STP_X, Reg::FP, FAR, At::Pre(Reg::SP, -abi::SWITCH_IMAGE));
        self.a.mov_sp(FAR, Reg::SP);
        self.a.store(STR_X, FAR, At::base(Reg::X1));
        if moves {
            self.a.set_thread_ptr(Reg::X3, Reg::X4);
        }
        self.a.mov_sp(Reg::SP, Reg::X2);
        self.a.height(Height::UNKNOWN);
        self.a.pair(LDP_X, Reg::FP, FAR, At::Post(Reg::SP, abi::SWITCH_IMAGE));
        self.a.br(FAR);
        self.a.bind(resume);
        for (k, (x, y)) in IMAGE.into_iter().enumerate().rev() {
            let at = if k == 0 { At::Post(Reg::SP, KEPT) } else { At::Off(Reg::SP, 16 * k as i32) };
            self.a.pair(if x.is_vec() { LDP_D } else { LDP_X }, x, y, at);
        }
        self.a.height(Height::BODY);
        self.bury_args(vals);
        self.define(result, Reg::X0);
    }
    fn thread_ptr(&mut self, v: Value) {
        let r = self.result(v);
        self.a.mov(Width::X, r, THREAD);
    }
    fn cycle_count(&mut self, v: Value) {
        let r = self.result(v);
        self.a.mrs(r, CNTVCT_EL0);
    }
}
