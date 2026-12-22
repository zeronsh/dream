use crate::analyze::*;
use crate::{Compiler, NONE};
use dream_ir::*;
use dream_x64::abi::{CALLEE_SAVED, CTX};
use dream_x64::*;
use dream_x64::Mem;

pub const GPRS: u32 = 0xffff & !(1 << 4) & !(1 << 15);
pub const VECS: u32 = 0x3fff << 16;
pub const V14: Reg = Reg::v(14);
pub const V15: Reg = Reg::v(15);
const CALLEE: u32 = CALLEE_SAVED.0;
pub const INCOMING: i32 = 1 << 30;
pub const ON_STACK: u8 = 0xff;

#[derive(Clone, Copy)]
pub struct Regs {
    pub v: [u32; 32],
    pub occ: u32,
    pub clean: u32,
}
impl Regs {
    pub const EMPTY: Regs = Regs { v: [NONE; 32], occ: 0, clean: 0 };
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

#[inline(always)]
pub fn bit(r: Reg) -> u32 {
    1 << r.0
}
#[inline]
pub fn slot_class(ty: Type) -> usize {
    match ty.bytes() {
        0..=8 => 0,
        9..=16 => 1,
        _ => 2,
    }
}

impl<'a> Compiler<'a> {
    #[inline(always)]
    pub fn inf(&self, v: Value) -> &Info {
        debug_assert!((v.0 as usize) < self.info.len());
        unsafe { self.info.get_unchecked(v.0 as usize) }
    }
    #[inline(always)]
    pub fn inf_mut(&mut self, v: Value) -> &mut Info {
        debug_assert!((v.0 as usize) < self.info.len());
        unsafe { self.info.get_unchecked_mut(v.0 as usize) }
    }
    #[inline]
    pub fn class_of(&self, ty: Type) -> u32 {
        if ty.is_gpr() { self.gprs } else { VECS }
    }
    #[inline(always)]
    pub fn reg_of(&self, v: Value) -> Option<Reg> {
        let i = self.inf(v);
        let r = i.reg & 31;
        if self.r.occ >> r & 1 != 0 && self.r.v[r as usize] == v.0 {
            Some(Reg(r))
        } else if i.kind == Kind::Ctx {
            Some(CTX)
        } else {
            None
        }
    }
    #[inline(always)]
    pub fn place(&mut self, v: Value, r: Reg, clean: bool) {
        self.r.v[(r.0 & 31) as usize] = v.0;
        self.r.occ |= bit(r);
        self.r.clean = self.r.clean & !bit(r) | (clean as u32) << r.0;
        self.inf_mut(v).reg = r.0;
    }
    #[inline(always)]
    pub fn unlock(&mut self) {
        self.locked = 0;
    }
    #[inline(always)]
    pub fn lock(&mut self, r: Reg) {
        self.locked |= bit(r);
    }

    #[inline]
    pub fn new_slot(&mut self, class: usize) -> i32 {
        if let Some(s) = self.free_slots[class].pop() {
            return s;
        }
        let size = 8 << class;
        let at = (self.frame + size - 1) & !(size - 1);
        self.frame = at + size;
        assert!(self.frame < INCOMING, "stack frame of @{} is too large", self.m.decls[self.id].name);
        at
    }
    #[inline]
    pub fn slot_of(&mut self, v: Value) -> i32 {
        let i = *self.inf(v);
        if i.slot >= 0 {
            return i.slot;
        }
        let s = self.new_slot(slot_class(i.ty));
        self.inf_mut(v).slot = s;
        s
    }
    #[inline(always)]
    pub fn frame_mem(&self, slot: i32) -> Mem {
        Mem::base(if slot >= INCOMING && self.realign != 0 { Reg::RBP } else { Reg::RSP }, slot)
    }
    fn note_incoming(&mut self, slot: i32) {
        if slot >= INCOMING {
            self.incoming.push(self.a.pos() - 4);
        }
    }
    pub fn load_slot(&mut self, r: Reg, ty: Type, slot: i32) {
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
    pub fn store_slot(&mut self, slot: i32, ty: Type, r: Reg) {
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
    #[inline]
    pub fn copy(&mut self, d: Reg, s: Reg, ty: Type) {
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

    pub fn spill(&mut self, r: Reg) {
        if self.r.clean & bit(r) == 0 {
            let v = Value(self.r.v[r.0 as usize]);
            let ty = self.inf(v).ty;
            let s = self.slot_of(v);
            self.store_slot(s, ty, r);
            self.r.clean |= bit(r);
        }
    }
    #[inline]
    pub fn evict(&mut self, r: Reg) {
        self.spill(r);
        self.r.occ &= !bit(r);
    }
    #[inline]
    fn take_reg(&mut self, r: Reg) -> Reg {
        self.locked |= bit(r);
        self.used |= bit(r);
        r
    }
    #[inline]
    pub fn alloc(&mut self, class: u32) -> Reg {
        let free = class & !self.r.occ & !self.locked;
        let cheap = free & (!CALLEE | self.used);
        if cheap != 0 {
            let late = cheap & !0b111;
            let r = if late != 0 { late.trailing_zeros() } else { cheap.trailing_zeros() };
            return self.take_reg(Reg(r as u8));
        }
        if free != 0 {
            return self.take_reg(Reg(free.trailing_zeros() as u8));
        }
        self.alloc_evicting(class)
    }
    #[cold]
    fn alloc_evicting(&mut self, class: u32) -> Reg {
        let c = class & self.r.occ & !self.locked;
        assert!(c != 0, "out of registers in @{}", self.m.decls[self.id].name);
        let calm = c & !self.loop_regs;
        let pick = [calm & self.r.clean, calm, c & self.r.clean, c].into_iter().find(|m| *m != 0).unwrap();
        self.clock = (self.clock + 5) % 32;
        let above = pick >> self.clock << self.clock;
        let r = Reg(if above != 0 { above } else { pick }.trailing_zeros() as u8);
        self.evict(r);
        self.take_reg(r)
    }
    pub fn alloc_for(&mut self, v: Value) -> Reg {
        let i = *self.inf(v);
        let class = self.class_of(i.ty);
        let free = class & !self.r.occ & !self.locked;
        if i.next != NONE {
            let p = &self.info[i.next as usize];
            if p.flags & HOMED != 0 && p.aux < 32 && free >> p.aux & 1 != 0 {
                return self.take_reg(Reg(p.aux as u8));
            }
        }
        if i.flags & CROSSES_CALL != 0 {
            let keep = free & CALLEE;
            let known = keep & self.used;
            if keep != 0 {
                return self.take_reg(Reg(if known != 0 { known } else { keep }.trailing_zeros() as u8));
            }
        }
        self.alloc(class)
    }
    pub fn gpr_temp(&mut self) -> Reg {
        self.alloc(self.gprs)
    }
    pub fn vec_temp(&mut self) -> Reg {
        self.alloc(VECS)
    }
    pub fn claim(&mut self, r: Reg) -> Reg {
        assert!(self.locked & bit(r) == 0, "fixed register {r:?} is in use by the same instruction");
        if self.r.occ & bit(r) != 0 {
            let class = if r.is_vec() { VECS } else { self.gprs };
            let free = class & !self.r.occ & !self.locked & !bit(r) & (!CALLEE | self.used);
            if free != 0 {
                let v = Value(self.r.v[r.0 as usize]);
                let clean = self.r.clean & bit(r) != 0;
                let d = Reg(31 - free.leading_zeros() as u8);
                self.used |= bit(d);
                self.copy(d, r, self.inf(v).ty);
                self.r.occ &= !bit(r);
                self.place(v, d, clean);
            } else {
                self.evict(r);
            }
        }
        self.take_reg(r)
    }

    pub fn materialize(&mut self, v: Value, r: Reg) {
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
    pub fn reg(&mut self, v: Value) -> Reg {
        if let Some(r) = self.reg_of(v) {
            self.lock(r);
            return r;
        }
        let ty = self.inf(v).ty;
        let r = self.alloc(self.class_of(ty));
        self.materialize(v, r);
        if self.inf(v).kind == Kind::Addr {
            self.settled(v, r);
        } else {
            self.place(v, r, true);
        }
        r
    }
    pub fn settled(&mut self, v: Value, r: Reg) {
        let Inst::Addr { base, index, .. } = self.f.insts[InstId(self.inf(v).aux as u32)].op else { unreachable!() };
        self.inf_mut(v).kind = Kind::Normal;
        self.place(v, r, false);
        self.release(base);
        if index.is_some() {
            self.release(index);
        }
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
                let free = self.class_of(i.ty) & !self.r.occ & !self.locked & (!CALLEE | self.used);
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

    #[inline(always)]
    pub fn release(&mut self, v: Value) {
        let i = self.inf_mut(v);
        debug_assert!(i.uses > 0, "{v} released too often");
        i.uses -= 1;
        if i.uses == 0 {
            self.dead(v);
        }
    }
    pub fn dead(&mut self, v: Value) {
        let i = *self.inf(v);
        match i.kind {
            Kind::Addr | Kind::Load | Kind::Cmp => {
                let f = self.f;
                f.operands(&f.insts[InstId(i.aux as u32)].op, |o| self.release(o));
            }
            _ if i.last > self.cur * 2 => {
                let first = std::mem::replace(&mut self.blocks[(i.last >> 1) as usize].expire, v.0);
                self.inf_mut(v).next = first;
            }
            _ => self.forget(v),
        }
    }
    #[inline]
    pub fn forget(&mut self, v: Value) {
        let i = *self.inf(v);
        let r = i.reg & 31;
        if self.r.v[r as usize] == v.0 {
            self.r.occ &= !(1 << r);
        }
        if i.slot >= 0 {
            self.limbo.push((slot_class(i.ty), i.slot));
            self.inf_mut(v).slot = -1;
        }
    }

    #[inline]
    pub fn define(&mut self, v: Value, r: Reg) {
        if self.inf(v).uses != 0 {
            self.place(v, r, false);
        }
    }
    #[inline]
    pub fn dying(&self, v: Value, uses: u32) -> bool {
        let i = self.inf(v);
        i.uses == uses && i.last <= self.cur * 2
    }
    #[inline]
    pub fn take(&mut self, v: Value, result: Value) -> Reg {
        self.take_n(v, 1, result)
    }
    pub fn take_n(&mut self, v: Value, uses: u32, result: Value) -> Reg {
        if let Some(r) = self.reg_of(v) {
            if self.dying(v, uses) && self.inf(v).kind != Kind::Ctx {
                self.r.occ &= !bit(r);
                self.locked |= bit(r);
                self.release(v);
                return r;
            }
            self.lock(r);
            let d = self.alloc_for(result);
            self.copy(d, r, self.inf(v).ty);
            self.release(v);
            return d;
        }
        let d = self.alloc_for(result);
        self.materialize(v, d);
        self.release(v);
        d
    }
    pub fn into_fixed(&mut self, v: Value, r: Reg) {
        match self.reg_of(v) {
            Some(s) if s == r && self.dying(v, 1) => {
                self.r.occ &= !bit(r);
                self.lock(r);
            }
            Some(s) if s == r => {
                self.claim(r);
            }
            Some(s) => {
                self.claim(r);
                self.copy(r, s, self.inf(v).ty);
            }
            None => {
                self.claim(r);
                self.materialize(v, r);
            }
        }
    }
    pub fn result(&mut self, v: Value) -> Reg {
        self.locked = 0;
        let r = self.alloc_for(v);
        self.define(v, r);
        r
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
                        return ix.map_or(Mem::sym(s, o), |i| Mem::index(i, scale as u8, o).linked_sym(s));
                    }
                }
                _ => {}
            }
        }
        let b = self.reg(base);
        ix.map_or(Mem::base(b, d), |i| Mem::base_index(b, i, scale as u8, d))
    }
}

pub fn fits_disp(d: i64) -> bool {
    d.unsigned_abs() < 1 << 30
}
fn near(a: i32, b: i32) -> Option<i32> {
    a.checked_add(b).filter(|s| s.unsigned_abs() < 1 << 20)
}
