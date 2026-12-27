mod float;
mod int;
pub mod memory;
mod vector;

use crate::analyze::*;
use crate::edges::Jump;
use crate::machine::*;
use crate::regs::*;
use crate::Compiler;
use dream_base::{List, Span};
use dream_ir::*;
use dream_obj::{Code, EXTERN_PREFIX, Height, Label, Os};
use dream_x64::Mem;
use dream_x64::abi::{self, Assigner, CALLEE_SAVED, CALLER_SAVED, CTX, WIN64_ALSO_PUSHED};
use dream_x64::*;
use std::borrow::Cow;
use std::cell::Cell;
use std::thread::LocalKey;

const V13: Reg = Reg::v(13);
const V14: Reg = Reg::v(14);
const V15: Reg = Reg::v(15);
const PUSH_ORDER: [Reg; 6] = [Reg::RBX, Reg::RBP, Reg::R12, Reg::R13, Reg::R14, Reg::R15];
const HALF: u32 = legalize::LARGEST / 2;
const PROLOGUE_ROOM: usize = 96;
const EPILOGUE_ROOM: usize = 32;
const SYSCALL_CLOBBERS: RegSet =
    RegSet::of(&[Reg::RAX, Reg::RCX, Reg::R11, Reg::RDI, Reg::RSI, Reg::RDX, Reg::R10, Reg::R8, Reg::R9]);

pub struct X64;
type Compiler64<'a> = Compiler<'a, X64>;

pub struct State {
    incoming: Vec<u32>,
    stubs: Vec<float::Stub>,
    helpers: [Option<Label>; memory::HELPERS],
    tested: (u32, Reg, Sz),
    lanes_slot: i32,
    saved_vectors: i32,
}
impl Default for State {
    fn default() -> State {
        State { incoming: vec![], stubs: vec![], helpers: [None; memory::HELPERS], tested: (0, Reg::RAX, Sz::B), lanes_slot: -1, saved_vectors: 0 }
    }
}

impl Register for Reg {
    const COUNT: usize = 32;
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
        self.0 >= 16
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
    fn parts(_: Type) -> u32 {
        1
    }
    #[inline]
    fn arg(&mut self, p: &Param) -> Place<Reg> {
        place(Assigner::arg(self, p))
    }
    #[inline]
    fn ret(&mut self, ty: Type) -> Place<Reg> {
        place(Assigner::ret(self, ty))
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
        self.jmp(l);
    }
    fn code(&mut self, code: &[u8]) {
        self.bytes(code);
    }
    fn finish_from(&mut self, skip: u32) -> Code {
        self.finish_from(skip)
    }
}

impl Machine for X64 {
    type Reg = Reg;
    type Homes = [u32; 32];
    type Bytes = [u8; 32];
    type Asm = Asm;
    type Cnd = Cnd;
    type Assigner = Assigner;
    const FILES: [u8; 3] = [0, 16, 48];
    type State = State;
    type Case = (Reg, Reg, Option<Reg>);
    const NO_BYTES: [u8; 32] = [0; 32];
    const GPRS: u64 = 0xffff & !(1 << 4) & !(1 << 15);
    const VECS: u64 = 0x3fff << 16;
    const CALLEE: u64 = CALLEE_SAVED.bits();
    const CLOBBERS: u64 = CALLER_SAVED.bits();
    const LATE: u64 = !7;
    const CTX: Reg = CTX;
    const VIA: Reg = Reg::RAX;
    const FRAME: Option<Reg> = Some(Reg::RBP);
    const VEC_SCRATCH: Reg = V15;
    const INT_SCRATCH: Option<Reg> = None;
    const WIDEST_SLOT: usize = 2;
    const WIDE_VECTOR: u32 = 16;
    const OUT_ALIGN: u32 = 32;
    const LARGEST_TABLE: u128 = u128::MAX;
    const PARTS: &'static [u32] = &[legalize::LARGEST];
    fn set_target(_: &mut State, a: &mut Asm, target: obj::Target, before_avx: bool) {
        a.before_avx = before_avx.then_some(V13);
        a.form = target.form;
        a.os = target.os;
    }
    fn idle() -> &'static LocalKey<Idle<X64>> {
        thread_local!(static IDLE: Idle<X64> = const { Cell::new(None) });
        &IDLE
    }
    fn vectors(before_avx: bool) -> u64 {
        if before_avx { Self::VECS & !bit(V13) } else { Self::VECS }
    }
    fn parts(before_avx: bool) -> &'static [u32] {
        if before_avx { &[legalize::LARGEST, HALF] } else { Self::PARTS }
    }
    fn chain_stack(before_avx: bool) -> u32 {
        abi::chain_stack(before_avx)
    }
    fn expand(f: &Function, before_avx: bool) -> Option<Function> {
        let split = f.has_wide_or_masked().then(|| f.halved(true, &|_, _| false));
        let now = split.as_ref().unwrap_or(f);
        if before_avx && now.has_wider(HALF) { Some(now.halved_to(HALF, true, &|_, _| false)) } else { split }
    }
    fn signature(sig: &Sig, before_avx: bool) -> Cow<'_, Sig> {
        if before_avx && sig.has_wider(HALF) { Cow::Owned(sig.halved_to(HALF)) } else { Cow::Borrowed(sig) }
    }
    fn clobbers(conv: Conv) -> u64 {
        abi::clobbers(conv).bits()
    }
    #[inline(always)]
    fn keeps(_: Reg, _: Type) -> bool {
        false
    }
    #[inline(always)]
    fn callee_saved_for(_: Type) -> u64 {
        Self::CALLEE
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Cnd {
    One(Cond),
    And(Cond, Cond),
    Or(Cond, Cond),
    Const(bool),
}
impl Condition for Cnd {
    const FAILED: Cnd = Cnd::One(Cond::C);
    fn known(b: bool) -> Cnd {
        Cnd::Const(b)
    }
    fn constant(self) -> Option<bool> {
        if let Cnd::Const(b) = self { Some(b) } else { None }
    }
    fn negate(self) -> Cnd {
        match self {
            Cnd::One(c) => Cnd::One(c.negate()),
            Cnd::And(a, b) => Cnd::Or(a.negate(), b.negate()),
            Cnd::Or(a, b) => Cnd::And(a.negate(), b.negate()),
            Cnd::Const(b) => Cnd::Const(!b),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Opnd {
    R(Reg),
    M(Mem),
    I(i32),
}
impl Opnd {
    #[inline(always)]
    pub fn rm(self) -> Rm {
        match self {
            Opnd::R(r) => Rm::R(r),
            Opnd::M(m) => Rm::M(m),
            Opnd::I(_) => unreachable!("immediate where a register or memory operand is needed"),
        }
    }
}

fn fits_disp(d: i64) -> bool {
    d.unsigned_abs() < 1 << 30
}
fn near(a: i32, b: i32) -> Option<i32> {
    a.checked_add(b).filter(|s| s.unsigned_abs() < 1 << 20)
}

impl Compiler64<'_> {
    fn is_import(&self, f: FuncId) -> bool {
        self.a.os == Os::Windows && self.m.decls[f].name.starts_with(EXTERN_PREFIX)
    }
    fn is_called_by_windows(&self) -> bool {
        self.f.sig.conv == Conv::Win64
    }
    fn saved_vectors(&self) -> impl Iterator<Item = (Reg, i32)> + use<> {
        let at = self.own.saved_vectors;
        abi::also_saved(self.f.sig.conv).inter(abi::RegSet::VECTORS).iter().enumerate().map(move |(k, r)| (r, at + 16 * k as i32))
    }
    pub fn pushes(&self) -> impl DoubleEndedIterator<Item = Reg> + use<> {
        let used = if self.f.sig.conv == Conv::Chain { 0 } else { self.used & X64::CALLEE } | if self.realign != 0 { bit(Reg::RBP) } else { 0 };
        let also = if self.is_called_by_windows() { WIN64_ALSO_PUSHED.as_slice() } else { &[] };
        PUSH_ORDER.into_iter().filter(move |r| used & bit(*r) != 0).chain(also.iter().copied())
    }
    fn leave_frame(&mut self) {
        if self.realign != 0 {
            self.a.mov(Sz::Q, Reg::RSP, Reg::RBP);
        } else if self.frame_bytes != 0 {
            if self.keeps_flags {
                self.a.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSP, self.frame_bytes));
            } else {
                self.a.alu_imm(Alu::Add, Sz::Q, Reg::RSP, self.frame_bytes);
            }
        }
        let mut above = 8 + 8 * self.pushes().count() as u32;
        if self.realign != 0 || self.frame_bytes != 0 {
            self.a.height(Height::from_caller(above));
        }
        for r in self.pushes().rev() {
            self.a.pop(r);
            above -= 8;
            self.a.height(Height::from_caller(above));
        }
        if self.f.attrs.own_stack {
            self.a.pop(Reg::RSP);
            self.a.height(Height::CALLER);
        }
    }
    fn compare_key(&mut self, v: Reg, key: i64, sz: Sz, t: Option<Reg>) {
        if key == 0 {
            self.a.test(sz, v, v);
        } else if key == key as i32 as i64 {
            self.a.alu_imm(Alu::Cmp, sz, v, key as i32);
        } else {
            let t = t.unwrap();
            self.a.mov_imm(t, key);
            self.a.alu(Alu::Cmp, sz, v, t);
        }
    }
    #[inline(always)]
    pub fn frame_mem(&self, slot: i32) -> Mem {
        Mem::base(if slot >= FRAME_HOME && self.realign != 0 { Reg::RBP } else { Reg::RSP }, slot)
    }
    pub fn note_incoming(&mut self, slot: i32) {
        if slot >= FRAME_HOME {
            self.own.incoming.push(self.a.pos() - 4);
        }
    }
    #[inline]
    pub fn slot_mem(&self, s: Slot, off: i32) -> Mem {
        self.frame_mem(self.slot_at[s.0 as usize]).offset(off)
    }
    pub fn fconst_mem(&mut self, ty: Type, bits: u64) -> Mem {
        let n = ty.bytes();
        Mem::rodata(self.a.const_data(&bits.to_le_bytes()[..n as usize], n))
    }
    pub fn splat_mem(&mut self, bits: u64, sz: Sz, l: L) -> Mem {
        let n = sz.bytes() as usize;
        let mut b = [0; 32];
        for c in b.chunks_mut(n) {
            c.copy_from_slice(&bits.to_le_bytes()[..n]);
        }
        let len = 16 << l as usize;
        Mem::rodata(self.a.const_data(&b[..len], len as u32))
    }
    pub fn bytes_mem(&mut self, b: &[u8]) -> Mem {
        Mem::rodata(self.a.const_data(b, b.len() as u32))
    }
    pub fn vconst_mem(&mut self, v: Value) -> Mem {
        let i = *self.inf(v);
        let bytes = &self.f.consts[ConstId(i.aux as u32)];
        let mut b = [0; 32];
        b[..bytes.len()].copy_from_slice(bytes);
        let len = if bytes.len() > 16 { 32 } else { 16 };
        Mem::rodata(self.a.const_data(&b[..len], len as u32))
    }
    #[inline]
    pub fn opnd(&mut self, v: Value) -> Opnd {
        if let Some(r) = self.reg_of(v) {
            self.lock(r);
            return Opnd::R(r);
        }
        let i = *self.inf(v);
        match i.kind {
            Kind::Iconst if i.aux == i.aux as i32 as i64 => Opnd::I(i.aux as i32),
            Kind::Load => Opnd::M(self.load_mem(v)),
            Kind::Fconst if i.aux != 0 => Opnd::M(self.fconst_mem(i.ty, i.aux as u64)),
            Kind::Vconst if i.ty.bytes() >= 16 => Opnd::M(self.vconst_mem(v)),
            Kind::Normal => {
                let free = self.class_of(i.ty) & !self.r.occ & !self.locked & (!X64::CALLEE | self.used);
                if i.uses > 1 && free != 0 { Opnd::R(self.reg(v)) } else { Opnd::M(self.frame_mem(i.slot)) }
            }
            _ => Opnd::R(self.reg(v)),
        }
    }
    #[inline]
    pub fn rm(&mut self, v: Value) -> Rm {
        match self.opnd(v) {
            Opnd::R(r) => Rm::R(r),
            Opnd::M(m) => Rm::M(m),
            Opnd::I(_) => Rm::R(self.reg(v)),
        }
    }
    pub fn load_mem(&mut self, v: Value) -> Mem {
        let Inst::Load(_, p, off, _) = self.f.insts[InstId(self.inf(v).aux as u32)].op else { unreachable!() };
        self.addr_of(p, off)
    }
    pub fn load_mem_to(&mut self, r: Reg, ty: Type, m: Mem) {
        if ty.is_gpr() {
            self.a.movzx(Sz::of(ty), r, m);
        } else {
            self.load_vec(r, ty, m);
        }
    }
    pub fn load_vec(&mut self, r: Reg, ty: Type, m: Mem) {
        match ty.bytes() {
            2 => self.a.v3i(vop::VPINSRW, L::X, r, V15, m, 0),
            4 => self.a.v2(vop::VMOVSS, L::X, r, m),
            8 => self.a.v2(vop::VMOVSD, L::X, r, m),
            16 => self.a.v2(vop::VMOVUPS, L::X, r, m),
            32 => self.a.v2(vop::VMOVUPS, L::Y, r, m),
            n => panic!("vectors of {n} bytes are not supported by the debug backend"),
        }
    }
    pub fn store_vec(&mut self, m: Mem, ty: Type, r: Reg) {
        match ty.bytes() {
            2 => self.a.v_st_imm(vop::VPEXTRW_ST, L::X, m, r, 0),
            4 => self.a.v_st(vop::VMOVSS_ST, L::X, m, r),
            8 => self.a.v_st(vop::VMOVSD_ST, L::X, m, r),
            16 => self.a.v_st(vop::VMOVUPS_ST, L::X, m, r),
            32 => self.a.v_st(vop::VMOVUPS_ST, L::Y, m, r),
            n => panic!("vectors of {n} bytes are not supported by the debug backend"),
        }
    }
    pub fn addr_of(&mut self, p: Value, off: i32) -> Mem {
        if !fits_disp(off as i64) {
            let base = self.reg(p);
            let t = self.gpr_temp();
            self.a.mov_imm(t, off as i64);
            return Mem::base_index(t, base, 1, 0);
        }
        if let Some(r) = self.reg_of(p) {
            self.lock(r);
            return Mem::base(r, off);
        }
        let i = *self.inf(p);
        match i.kind {
            Kind::SlotAddr => match (i.aux as i32).checked_add(off).filter(|o| fits_disp(*o as i64)) {
                Some(o) => self.slot_mem(Slot((i.aux >> 32) as u32), o),
                None => Mem::base(self.reg(p), off),
            },
            Kind::GlobalAddr => match near(i.aux as i32, off) {
                Some(o) => Mem::sym(Sym::Global(GlobalId((i.aux >> 32) as u32)), o),
                None => Mem::base(self.reg(p), off),
            },
            Kind::Addr => self.addr_mem(p, off),
            _ => Mem::base(self.reg(p), off),
        }
    }
    pub fn addr_mem(&mut self, p: Value, off: i32) -> Mem {
        let Inst::Addr { mut base, index, mut scale, disp } = self.f.insts[InstId(self.inf(p).aux as u32)].op else { unreachable!() };
        let mut d = disp as i64 + off as i64;
        let mut ix = None;
        if index.is_some() {
            let i = *self.inf(index);
            match i.kind {
                Kind::Iconst if fits_disp(d + (i.aux as i128 * scale as i128).clamp(-(1 << 40), 1 << 40) as i64) => d += i.aux * scale as i64,
                Kind::Iconst => {
                    let t = self.gpr_temp();
                    self.a.mov_imm(t, i.aux.wrapping_mul(scale as i64));
                    scale = 1;
                    ix = Some(t);
                }
                _ => ix = Some(self.reg(index)),
            }
        }
        while self.reg_of(base).is_none() && self.inf(base).kind == Kind::Addr {
            let Inst::Addr { base: b2, index: i2, disp: d2, .. } = self.f.insts[InstId(self.inf(base).aux as u32)].op else { unreachable!() };
            if i2.is_some() || !fits_disp(d + d2 as i64) {
                break;
            }
            d += d2 as i64;
            base = b2;
        }
        if !fits_disp(d) {
            let b = self.reg(base);
            let t = self.gpr_temp();
            self.a.mov_imm(t, d);
            self.a.lea(Sz::Q, t, Mem::base_index(t, b, 1, 0));
            return ix.map_or(Mem::base(t, 0), |i| Mem::base_index(t, i, scale as u8, 0));
        }
        let d = d as i32;
        if self.reg_of(base).is_none() {
            let b = *self.inf(base);
            match b.kind {
                Kind::SlotAddr => {
                    if let Some(o) = (b.aux as i32).checked_add(d).and_then(|o| self.slot_at[(b.aux >> 32) as usize].checked_add(o)).filter(|o| fits_disp(*o as i64)) {
                        return ix.map_or(Mem::base(Reg::RSP, o), |i| Mem::base_index(Reg::RSP, i, scale as u8, o));
                    }
                }
                Kind::GlobalAddr => {
                    if let Some(o) = near(b.aux as i32, d) {
                        let s = Sym::Global(GlobalId((b.aux >> 32) as u32));
                        match ix {
                            None => return Mem::sym(s, o),
                            Some(i) if !self.a.lies_anywhere() => return Mem::index(i, scale as u8, o).linked_sym(s),
                            Some(_) => {}
                        }
                    }
                }
                _ => {}
            }
        }
        let b = self.reg(base);
        ix.map_or(Mem::base(b, d), |i| Mem::base_index(b, i, scale as u8, d))
    }
}

impl Frames<X64> for Compiler64<'_> {
    fn start(&mut self) {
        if self.realign != 0 {
            self.gprs &= !bit(Reg::RBP);
        }
        self.a.buf.resize(PROLOGUE_ROOM, 0xcc);
        if self.is_called_by_windows() {
            self.own.saved_vectors = self.frame + 15 & !15;
            self.frame = self.own.saved_vectors + 16 * self.saved_vectors().count() as i32;
            for (r, at) in self.saved_vectors() {
                let m = self.frame_mem(at);
                self.a.v_st(vop::VMOVUPS_ST, L::X, m, r);
            }
        }
    }
    fn reset_state(&mut self) {
        self.own.stubs.clear();
        self.own.incoming.clear();
        self.own.helpers = [None; memory::HELPERS];
        self.own.lanes_slot = -1;
    }
    fn finish_frame(&mut self) -> Frame {
        let pushes = self.pushes().count() as i32;
        let mut size = (self.frame + 7) & !7;
        let aligned = self.makes_calls || self.out_area != 0 || self.f.slots.iter().any(|s| s.align_log2 == 4);
        if self.realign == 0 && aligned && (size + pushes * 8) % 16 != 8 {
            size += 8;
        }
        self.frame_bytes = size;
        let restores = size != 0 || pushes != 0 || self.realign != 0 || self.f.attrs.own_stack;
        if self.shares_epilogue {
            let l = self.epilogue;
            self.a.bind(l);
        }
        if self.shares_epilogue || self.returns_at_end {
            self.leave_frame();
            self.a.ret();
            self.a.height(Height::BODY);
        }
        if !restores {
            for &at in &self.returns {
                self.a.buf[at as usize] = 0xc3;
            }
        }
        for k in 0..self.tails.len() {
            let (at, to) = self.tails[k];
            let end = self.a.buf.len();
            let first = self.a.heights.len();
            self.leave_frame();
            match to {
                Jump::Sym(f) => self.a.jmp_sym(Sym::Func(f)),
                Jump::Register => self.a.jmp_rm(Reg::RAX),
            }
            let n = self.a.buf.len() - end;
            assert!(n <= EPILOGUE_ROOM);
            self.a.height(Height::BODY);
            self.a.heights[first..].iter_mut().for_each(|h| h.0 -= end as u32 - at);
            if let Jump::Sym(_) = to {
                self.a.relocs.last_mut().unwrap().offset -= end as u32 - at;
            }
            self.a.buf.copy_within(end.., at as usize);
            self.a.buf.truncate(end);
        }
        let end = self.a.buf.len();
        if self.f.attrs.own_stack {
            self.a.mov_store(Sz::Q, Mem::base(Reg::RSI, -8), Reg::RSP);
            self.a.lea(Sz::Q, Reg::RSP, Mem::base(Reg::RSI, -8));
        }
        for r in self.pushes() {
            self.a.push(r);
        }
        if self.realign != 0 {
            self.a.mov(Sz::Q, Reg::RBP, Reg::RSP);
        }
        self.a.enter_frame(size, self.realign);
        if self.realign != 0 {
            self.a.alu_imm(Alu::And, Sz::Q, Reg::RSP, -self.realign);
        }
        let n = self.a.buf.len() - end;
        assert!(n <= PROLOGUE_ROOM);
        let skip = PROLOGUE_ROOM - n;
        self.a.buf.copy_within(end.., skip);
        self.a.buf.truncate(end);
        let above = 8 + pushes * 8;
        for k in 0..self.own.incoming.len() {
            let at = self.own.incoming[k] as usize;
            let old = i32::from_le_bytes(self.a.buf[at..at + 4].try_into().unwrap());
            let new = old - INCOMING + if self.realign != 0 { above } else { above + size };
            self.a.buf[at..at + 4].copy_from_slice(&new.to_le_bytes());
        }
        Frame {
            skip: skip as u32,
            size: (above + size + self.realign + self.extra_stack as i32) as u32,
            below: if self.realign != 0 { 0 } else { size + pushes * 8 },
            unwind: 0,
        }
    }
    fn at_block(&mut self) {
        self.own.tested.0 = 0;
    }
    fn finish_code(&mut self) {
        self.emit_stubs();
        self.emit_helpers();
    }
    fn load_slot(&mut self, r: Reg, ty: Type, slot: i32) {
        let m = self.frame_mem(slot);
        match (r.is_vec(), ty.bytes()) {
            (false, 8) => self.a.mov(Sz::Q, r, m),
            (false, _) => self.a.mov(Sz::D, r, m),
            (true, 0..=4) => self.a.v2(vop::VMOVSS, L::X, r, m),
            (true, 5..=8) => self.a.v2(vop::VMOVSD, L::X, r, m),
            (true, 9..=16) => self.a.v2(vop::VMOVUPS, L::X, r, m),
            (true, _) => self.a.v2(vop::VMOVUPS, L::Y, r, m),
        }
        self.note_incoming(slot);
    }
    fn store_slot(&mut self, slot: i32, ty: Type, r: Reg) {
        let m = self.frame_mem(slot);
        match (r.is_vec(), ty.bytes()) {
            (false, 8) => self.a.mov_store(Sz::Q, m, r),
            (false, _) => self.a.mov_store(Sz::D, m, r),
            (true, 0..=8) => self.a.v_st(vop::VMOVSD_ST, L::X, m, r),
            (true, 9..=16) => self.a.v_st(vop::VMOVUPS_ST, L::X, m, r),
            (true, _) => self.a.v_st(vop::VMOVUPS_ST, L::Y, m, r),
        }
        self.note_incoming(slot);
    }
    fn store_remat(&mut self, slot: i32, v: Value) {
        let i = *self.inf(v);
        let mem = self.frame_mem(slot);
        match i.kind {
            Kind::Iconst | Kind::Fconst => {
                let imm_pos = |c: &mut Self| {
                    if slot >= FRAME_HOME {
                        let at = c.a.pos() - 8;
                        c.own.incoming.push(at);
                    }
                };
                if i.aux == i.aux as i32 as i64 {
                    self.a.mov_store_imm(Sz::Q, mem, i.aux as i32);
                    imm_pos(self);
                } else {
                    self.a.mov_store_imm(Sz::D, mem, i.aux as i32);
                    imm_pos(self);
                    self.a.mov_store_imm(Sz::D, mem.offset(4), (i.aux >> 32) as i32);
                    imm_pos(self);
                }
            }
            Kind::Vconst => {
                self.materialize(v, V15);
                self.store_slot(slot, i.ty, V15);
            }
            _ => {
                self.a.v2(vop::VMOVQ_GPR, L::X, V15, Reg::RAX);
                self.materialize(v, Reg::RAX);
                self.store_slot(slot, Type::I64, Reg::RAX);
                self.a.v_st(vop::VMOVQ_GPR_ST, L::X, Reg::RAX, V15);
            }
        }
    }
    #[inline]
    fn copy(&mut self, d: Reg, s: Reg, ty: Type) {
        if d == s {
            return;
        }
        match (d.is_vec(), s.is_vec()) {
            (false, false) => self.a.mov(if ty.bytes() == 8 { Sz::Q } else { Sz::D }, d, s),
            (true, true) => self.a.vmov(L::of(ty), d, s),
            (true, false) => self.a.v2(vop::VMOVQ_GPR, L::X, d, s),
            (false, true) => self.a.v_st(vop::VMOVQ_GPR_ST, L::X, d, s),
        }
    }
    fn copy_whole(&mut self, d: Reg, s: Reg, wide: bool) {
        if d.is_vec() {
            self.a.vmov(if wide && !self.before_avx { L::Y } else { L::X }, d, s);
        } else {
            self.a.mov(if wide { Sz::Q } else { Sz::D }, d, s);
        }
    }
    fn exchange(&mut self, d: Reg, s: Reg) {
        self.a.xchg(Sz::Q, d, s);
    }
    fn materialize(&mut self, v: Value, r: Reg) {
        let i = *self.inf(v);
        match i.kind {
            Kind::Normal => {
                assert!(i.slot >= 0, "{v} has no location in @{}", self.m.decls[self.id].name);
                self.load_slot(r, i.ty, i.slot)
            }
            Kind::Iconst if i.aux == 0 && !self.flags_live => self.a.zero(r),
            Kind::Iconst => self.a.mov_imm(r, i.aux),
            Kind::Fconst if i.aux == 0 => self.a.v3(vop::VXORPS, L::X, r, r, r),
            Kind::Fconst => {
                let m = self.fconst_mem(i.ty, i.aux as u64);
                self.a.v2(if i.ty == Type::F32 { vop::VMOVSS } else { vop::VMOVSD }, L::X, r, m);
            }
            Kind::Vconst => {
                let bytes = &self.f.consts[ConstId(i.aux as u32)];
                if bytes.iter().all(|b| *b == 0) {
                    self.a.v3(vop::VXORPS, L::X, r, r, r);
                } else {
                    let m = self.vconst_mem(v);
                    self.load_vec(r, i.ty, m);
                }
            }
            Kind::SlotAddr => {
                let (slot, off) = (Slot((i.aux >> 32) as u32), i.aux as i32);
                let near = fits_disp(off as i64);
                self.a.lea(Sz::Q, r, self.slot_mem(slot, if near { off } else { 0 }));
                if !near {
                    self.a.lea(Sz::Q, r, Mem::base(r, off));
                }
            }
            Kind::GlobalAddr => {
                let (global, off) = (GlobalId((i.aux >> 32) as u32), i.aux as i32);
                let close = near(off, 0);
                self.a.mov_addr(r, obj::RelocTarget::Sym(Sym::Global(global)), close.unwrap_or(0) as i64);
                if close.is_none() {
                    self.a.lea(Sz::Q, r, Mem::base(r, off));
                }
            }
            Kind::FuncAddr if self.is_import(FuncId(i.aux as u32)) => self.a.mov(Sz::Q, r, Mem::sym(Sym::Func(FuncId(i.aux as u32)), 0)),
            Kind::FuncAddr => self.a.mov_addr(r, obj::RelocTarget::Sym(Sym::Func(FuncId(i.aux as u32))), 0),
            Kind::Ctx => self.a.mov(Sz::Q, r, CTX),
            Kind::Load => {
                let m = self.load_mem(v);
                self.load_mem_to(r, i.ty, m);
            }
            Kind::Addr => {
                let m = self.addr_mem(v, 0);
                self.a.lea(Sz::Q, r, m);
            }
            Kind::Cmp => unreachable!("deferred compare used as a value"),
        }
    }
}

impl Control<X64> for Compiler64<'_> {
    fn jump_if(&mut self, c: Cnd, l: Label) {
        match c {
            Cnd::One(cc) => self.a.jcc(cc, l),
            Cnd::And(x, y) => {
                let skip = self.a.label();
                self.a.jcc(x.negate(), skip);
                self.a.jcc(y, l);
                self.a.bind(skip);
            }
            Cnd::Or(x, y) => {
                self.a.jcc(x, l);
                self.a.jcc(y, l);
            }
            Cnd::Const(true) => self.a.jmp(l),
            Cnd::Const(false) => {}
        }
    }
    fn go_home(&mut self) {
        let l = self.epilogue;
        self.a.jmp(l);
    }
    fn call_to(&mut self, direct: Option<FuncId>, sig: &Sig) {
        if !sig.conv.is_own() && sig.conv != Conv::System && sig.params.iter().all(|p| p.ty.bytes() <= 16) {
            self.a.vzeroupper();
        }
        match direct {
            Some(g) if self.is_import(g) => self.a.call_import(g),
            Some(g) => self.a.call(Sym::Func(g)),
            None => self.a.call_rm(Reg::RAX),
        }
    }
    fn before_return(&mut self) {
        let is_wide = self.wide_behind.contains(self.order[self.cur as usize].0 as usize);
        if is_wide && self.f.sig.rets.iter().all(|t| t.bytes() <= 16) {
            self.a.vzeroupper();
        }
        if self.is_called_by_windows() {
            for (r, at) in self.saved_vectors() {
                let m = self.frame_mem(at);
                self.a.v2(vop::VMOVUPS, L::X, r, m);
            }
        }
    }
    fn outcome(&mut self, failed: bool) {
        if failed { self.a.stc() } else { self.a.clc() }
    }
    fn reserve_tail(&mut self, _: Jump) {
        self.a.nops(EPILOGUE_ROOM);
    }
    fn case_registers(&mut self, val: Value, ty: Type, dense: bool, wide: bool) -> (Reg, Reg, Option<Reg>) {
        let mut value = self.reg(val);
        if ty == Type::B1 {
            let t = self.gpr_temp();
            self.a.movzx(Sz::B, t, value);
            self.a.unary(Un1::Neg, Sz::D, t);
            value = t;
        }
        let t = if dense { self.gpr_temp() } else { value };
        (value, t, if wide { Some(self.gpr_temp()) } else { None })
    }
    fn jump_key(&mut self, (value, _, big): (Reg, Reg, Option<Reg>), ty: Type, key: i64, cc: Cc, l: Label) {
        self.compare_key(value, key, Sz::of(ty), big);
        self.a.jcc(Cond::of(cc), l);
    }
    fn jump_table(&mut self, (value, t, big): (Reg, Reg, Option<Reg>), ty: Type, min: i64, range: i64, default: Label, table: impl Iterator<Item = Label>) {
        let sz = Sz::of(ty);
        if sz == Sz::Q { self.a.mov(Sz::Q, t, value) } else { self.a.movsx(sz, Sz::Q, t, value) }
        if min == min as i32 as i64 {
            if min != 0 {
                self.a.alu_imm(Alu::Sub, Sz::Q, t, min as i32);
            }
        } else {
            let m = big.unwrap();
            self.a.mov_imm(m, min);
            self.a.alu(Alu::Sub, Sz::Q, t, m);
        }
        self.a.alu_imm(Alu::Cmp, Sz::Q, t, range as i32);
        self.a.jcc(Cond::A, default);
        let table = self.a.jump_table(table);
        self.a.jmp_rm(Mem::index(t, 8, 0).linked_rodata(table));
    }
    fn syscall(&mut self, args: List<Value>, result: Value) {
        const REGS: [Reg; 8] = [Reg::RAX, Reg::RDI, Reg::RSI, Reg::RDX, Reg::R10, Reg::R8, Reg::R9, Reg::RCX];
        let f = self.f;
        let vals = &f.vals[args];
        self.fixed_args(vals, &REGS, SYSCALL_CLOBBERS.bits());
        if vals.len() == REGS.len() {
            self.a.syscall_with_last_on_stack(Reg::RCX);
        } else {
            self.a.syscall();
        }
        self.bury_args(vals);
        self.define(result, Reg::RAX);
    }
    fn privileged(&mut self, op: PrivilegedOp, n: u32, args: [Value; 2], result: Value) {
        self.fixed_args(&args, &abi::MACHINE_ARGS, abi::MACHINE_CLOBBERS.bits());
        self.extra_stack = self.extra_stack.max(8);
        self.a.height(Height::UNKNOWN);
        self.a.privileged(op, n);
        self.a.height(Height::BODY);
        self.bury_args(&args);
        self.define(result, Reg::RAX);
    }
    fn switch_stack(&mut self, vals: [Value; 4], result: Value) {
        let moves = vals[3].is_some();
        let vals = &vals[..if moves { 4 } else { 3 }];
        self.fixed_args(vals, &[Reg::RCX, Reg::RDX, Reg::RAX, Reg::R9][..vals.len()], X64::CLOBBERS);
        self.makes_calls = true;
        self.extra_stack = self.extra_stack.max(56 + self.a.bytes_of_stack_limits());
        let resume = self.a.label();
        self.a.mov(Sz::Q, Reg::RDI, Reg::RAX);
        self.a.lea(Sz::Q, Reg::R8, Mem::label(resume));
        self.a.push(Reg::R8);
        self.a.height(Height::below(8));
        for (r, n) in PUSH_ORDER.into_iter().zip(2..) {
            self.a.push(r);
            self.a.height(Height::below(8 * n));
        }
        self.a.save_limits_of_stack();
        self.a.mov_store(Sz::Q, Mem::base(Reg::RCX, 0), Reg::RSP);
        if moves {
            self.a.set_thread_ptr(Reg::R9, Reg::R8);
        }
        self.a.mov(Sz::Q, Reg::RSP, Reg::RDX);
        self.a.height(Height::UNKNOWN);
        self.a.restore_limits_of_stack();
        for r in PUSH_ORDER.into_iter().rev() {
            self.a.pop(r);
        }
        self.a.ret();
        self.a.bind(resume);
        self.a.height(Height::BODY);
        self.bury_args(vals);
        self.define(result, Reg::RAX);
    }
    fn thread_ptr(&mut self, v: Value) {
        let r = self.result(v);
        self.a.thread_ptr(r);
    }
    fn cycle_count(&mut self, v: Value) {
        self.claim(Reg::RAX);
        self.claim(Reg::RDX);
        self.a.rdtsc();
        self.a.shift_imm(Shift::Shl, Sz::Q, Reg::RDX, 32);
        self.a.alu(Alu::Or, Sz::Q, Reg::RAX, Reg::RDX);
        self.define(v, Reg::RAX);
    }
}
