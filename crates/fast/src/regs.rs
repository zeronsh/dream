use crate::analyze::*;
use crate::machine::*;
use crate::{Compiler, NONE};
use dream_ir::*;

pub const INCOMING: i32 = 1 << 30;
pub const FRAME_HOME: i32 = INCOMING - 16;
pub const ON_STACK: u8 = 0xff;

#[derive(Clone, Copy)]
pub struct Regs<H> {
    pub v: H,
    pub occ: u64,
    pub clean: u64,
}
impl<H: Homes> Regs<H> {
    pub const EMPTY: Regs<H> = Regs { v: H::EMPTY, occ: 0, clean: 0 };
}

#[inline]
pub fn slot_class(ty: Type) -> usize {
    match ty.bytes() {
        0..=8 => 0,
        9..=16 => 1,
        _ => 2,
    }
}

impl<M: Machine> Compiler<'_, M>
where
    Self: Backend<M>,
{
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
    pub fn class_of(&self, ty: Type) -> u64 {
        if ty.is_gpr() { self.gprs } else { self.vectors }
    }
    #[inline(always)]
    pub fn reg_of(&self, v: Value) -> Option<M::Reg> {
        let i = self.inf(v);
        let r = i.reg & (M::Reg::COUNT - 1) as u8;
        if self.r.occ >> r & 1 != 0 && self.r.v.get(r as usize) == v.0 {
            Some(M::Reg::new(r))
        } else if i.kind == Kind::Ctx {
            Some(M::CTX)
        } else {
            None
        }
    }
    #[inline(always)]
    pub fn place(&mut self, v: Value, r: M::Reg, clean: bool) {
        self.r.v.set(r.n() as usize, v.0);
        self.r.occ |= bit(r);
        self.r.clean = self.r.clean & !bit(r) | (clean as u64) << r.n();
        self.inf_mut(v).reg = r.n();
    }
    #[inline(always)]
    pub fn unlock(&mut self) {
        self.locked = 0;
    }
    #[inline(always)]
    pub fn lock(&mut self, r: M::Reg) {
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
        assert!(self.frame < FRAME_HOME, "stack frame of @{} is too large", self.m.decls[self.id].name);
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

    pub fn spill(&mut self, r: M::Reg) {
        if self.r.clean & bit(r) == 0 {
            let v = Value(self.r.v.get(r.n() as usize));
            let ty = self.inf(v).ty;
            let s = self.slot_of(v);
            self.store_slot(s, ty, r);
            self.r.clean |= bit(r);
        }
    }
    #[inline]
    pub fn evict(&mut self, r: M::Reg) {
        self.spill(r);
        self.r.occ &= !bit(r);
    }
    #[inline]
    fn take_reg(&mut self, r: M::Reg) -> M::Reg {
        self.locked |= bit(r);
        self.used |= bit(r);
        r
    }
    #[inline]
    pub fn alloc(&mut self, class: u64) -> M::Reg {
        let free = class & !self.r.occ & !self.locked;
        let cheap = free & (!M::CALLEE | self.used);
        if cheap != 0 {
            let late = cheap & M::LATE;
            let r = if late != 0 { late.trailing_zeros() } else { cheap.trailing_zeros() };
            return self.take_reg(M::Reg::new(r as u8));
        }
        if free != 0 {
            return self.take_reg(M::Reg::new(free.trailing_zeros() as u8));
        }
        self.alloc_evicting(class)
    }
    #[cold]
    fn alloc_evicting(&mut self, class: u64) -> M::Reg {
        let c = class & self.r.occ & !self.locked;
        assert!(c != 0, "out of registers in @{}", self.m.decls[self.id].name);
        let calm = c & !self.loop_regs;
        let pick = [calm & self.r.clean, calm, c & self.r.clean, c].into_iter().find(|m| *m != 0).unwrap();
        self.clock = (self.clock + 5) % M::Reg::COUNT as u32;
        let above = pick >> self.clock << self.clock;
        let r = M::Reg::new(if above != 0 { above } else { pick }.trailing_zeros() as u8);
        self.evict(r);
        self.take_reg(r)
    }
    pub fn alloc_for(&mut self, v: Value) -> M::Reg {
        let i = *self.inf(v);
        let class = self.class_of(i.ty);
        let free = class & !self.r.occ & !self.locked;
        if i.next != NONE {
            let p = &self.info[i.next as usize];
            if p.flags & HOMED != 0 && p.aux < M::Reg::COUNT as i64 && free >> p.aux & 1 != 0 {
                return self.take_reg(M::Reg::new(p.aux as u8));
            }
        }
        if i.flags & CROSSES_CALL != 0 {
            let keep = free & M::callee_saved_for(i.ty);
            let known = keep & self.used;
            if keep != 0 {
                return self.take_reg(M::Reg::new(if known != 0 { known } else { keep }.trailing_zeros() as u8));
            }
        }
        self.alloc(class)
    }
    pub fn gpr_temp(&mut self) -> M::Reg {
        self.alloc(self.gprs)
    }
    pub fn vec_temp(&mut self) -> M::Reg {
        self.alloc(self.vectors)
    }
    pub fn claim(&mut self, r: M::Reg) -> M::Reg {
        assert!(self.locked & bit(r) == 0, "fixed register {r:?} is in use by the same instruction");
        if self.r.occ & bit(r) != 0 {
            let class = if r.is_vec() { self.vectors } else { self.gprs };
            let free = class & !self.r.occ & !self.locked & !bit(r) & (!M::CALLEE | self.used);
            if free != 0 {
                let v = Value(self.r.v.get(r.n() as usize));
                let clean = self.r.clean & bit(r) != 0;
                let d = M::Reg::new(63 - free.leading_zeros() as u8);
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


    #[inline]
    pub fn reg(&mut self, v: Value) -> M::Reg {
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
    pub fn settled(&mut self, v: Value, r: M::Reg) {
        let Inst::Addr { base, index, .. } = self.f.insts[InstId(self.inf(v).aux as u32)].op else { unreachable!() };
        self.inf_mut(v).kind = Kind::Normal;
        self.place(v, r, false);
        self.release(base);
        if index.is_some() {
            self.release(index);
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
        let r = i.reg & (M::Reg::COUNT - 1) as u8;
        if self.r.v.get(r as usize) == v.0 {
            self.r.occ &= !(1u64 << r);
        }
        if i.slot >= 0 {
            self.limbo.push((slot_class(i.ty), i.slot));
            self.inf_mut(v).slot = -1;
        }
    }

    #[inline]
    pub fn define(&mut self, v: Value, r: M::Reg) {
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
    pub fn take(&mut self, v: Value, result: Value) -> M::Reg {
        self.take_n(v, 1, result)
    }
    pub fn take_n(&mut self, v: Value, uses: u32, result: Value) -> M::Reg {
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
    pub fn into_fixed(&mut self, v: Value, r: M::Reg) {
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
    pub fn result(&mut self, v: Value) -> M::Reg {
        self.locked = 0;
        let r = self.alloc_for(v);
        self.define(v, r);
        r
    }


}

