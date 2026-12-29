use super::compare::Cnd;
use super::{*, MInst};
use crate::isel::{Am, Jump, Select, Src, Sum, near};
use crate::mir::*;
use dream_a64::op::*;
use dream_a64::{Encode, imm};
use dream_ir::*;

impl Select<A64> for Isel<'_, A64> {
    const SPLITS: bool = false;
    fn inst(&mut self, i: InstId) {
        self.instruction(i);
    }
    fn jump_on(&mut self, v: Value, pinned: bool) -> Jump {
        let selects = if pinned { vec![] } else { self.sink_selects(v) };
        let mut c = self.cond(v);
        if !selects.is_empty() {
            c = self.in_flags(c);
        }
        for s in selects {
            self.select_by(c, s);
        }
        if let Cnd::Known(yes) = c {
            return Jump::Always(yes);
        }
        self.jump_if(c);
        Jump::If
    }
    fn jump_failed(&mut self, _: Option<VReg>) {
        self.jump_if(Cnd::Is(Cond::Hs));
    }
    fn jump_compared(&mut self, x: VReg, size: u8, k: Cc, c: i64) {
        if c == 0 && matches!(k, Cc::Eq | Cc::Ne) {
            return self.jump_if(Cnd::Zero { size, reg: x, not: k == Cc::Ne });
        }
        self.compare_imm(size, x, c);
        self.jump_if(Cnd::Is(super::compare::cond_of(k)));
    }
    fn jump_bit(&mut self, mask: u64, y: VReg) {
        let (m, t) = (self.int(mask as i64), self.gpr());
        self.put(Kind::ShiftX, word(|e| e.alu(LSRV, Width::X, O, O, O)), t, &[m, y]);
        self.jump_if(Cnd::Bit { reg: t, bit: 0, set: true });
    }
    fn switch_key(&mut self, v: Value, size: u8, x: VReg) {
        if self.ty(v) != Type::I8 {
            return self.sext_to(v, size, x);
        }
        if self.upper_zero(v) {
            let s = self.reg(v);
            return self.copy(x, s);
        }
        self.extend_to(v, false, size, x);
    }
    fn is_clean(&self, v: Value, size: u8) -> bool {
        size != 4 || self.ty(v).bytes() < 4 || self.upper_zero(v)
    }
    fn less(&mut self, size: u8, clean: bool, d: VReg, x: VReg, lo: i64) {
        match lo {
            0 if clean => self.copy(d, x),
            0 => self.mov32(d, x),
            _ => self.add_imm(size, d, x, lo.wrapping_neg()),
        }
    }
    fn store_out(&mut self, v: VReg, at: u32, packed: Option<Type>) {
        let am = Am { sym: MSym::Out, disp: at as i32, ..Am::NONE };
        let form = match (self.out.class(v), self.out.vregs[v].bytes) {
            _ if let Some(ty) = packed => store_form(!ty.is_gpr(), ty.bytes()),
            (Class::Gpr, _) => STR_X,
            (_, 16) => STR_Q,
            _ => STR_D,
        };
        self.store_as(form, v, am, MInst::WRITES | MInst::EFFECT);
    }
    fn callee(&mut self, v: Value, _: bool) -> Src {
        Src::R(self.reg(v))
    }
    fn load_callee(&mut self, d: VReg, am: Am) {
        self.load_as(LDR_X, d, am, MInst::READS);
    }
}

pub const fn load_form(vec: bool, bytes: u32) -> Access {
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
pub const fn store_form(vec: bool, bytes: u32) -> Access {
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

pub const fn indexed(extend: Extend, scaled: bool) -> u8 {
    (extend as u8) << 1 | scaled as u8
}

pub fn add_field(size: u8, c: i64) -> Option<(Alu, u32)> {
    let c = if size == 4 { c as i32 as i64 } else { c };
    if let Some(field) = imm::arithmetic(c as u64) {
        return Some((ADD, field));
    }
    imm::arithmetic(c.wrapping_neg() as u64).map(|field| (SUB, field))
}

pub fn needs_a_register(size: u8, c: i64) -> bool {
    let c = if size == 4 { c as i32 as i64 } else { c };
    c.unsigned_abs() >= 1 << 24 && add_field(size, c).is_none()
}

pub struct Extended {
    pub reg: VReg,
    pub extend: Extend,
}

impl Isel<'_, A64> {
    pub fn load_as(&mut self, form: Access, d: VReg, am: Am, flags: u8) {
        self.push_mem(MInst { vop: Code(form.0), flags, ..MInst::new(Op::Load, 1 << form.log2()) }, &[Opnd::reg(d)], &[], am);
    }
    pub fn store_as(&mut self, form: Access, s: VReg, am: Am, flags: u8) {
        let s = self.or_zero(s);
        self.push_mem(MInst { vop: Code(form.0), flags, ..MInst::new(Op::Store, 1 << form.log2()) }, &[], &[s], am);
    }

    pub fn add_imm(&mut self, size: u8, d: VReg, x: VReg, c: i64) {
        let c = if size == 4 { c as i32 as i64 } else { c };
        if c == 0 {
            return if size == 4 { self.mov32(d, x) } else { self.copy(d, x) };
        }
        let w = width_of(size);
        if let Some((o, field)) = add_field(size, c) {
            return self.put(Kind::AluImm, word(|e| e.alu_imm12(o, w, O, O, field)), d, &[x]);
        }
        let n = c.unsigned_abs();
        if n < 1 << 24 {
            let o = if c < 0 { SUB } else { ADD };
            let t = self.gpr();
            self.put(Kind::AluImm, word(|e| e.alu_imm12(o, w, O, O, 1 << 12 | (n >> 12) as u32)), t, &[x]);
            return self.put(Kind::AluImm, word(|e| e.alu_imm12(o, w, O, O, n as u32 & 0xfff)), d, &[t]);
        }
        let k = self.int(if size == 4 { c as u32 as i64 } else { c });
        self.put(Kind::Alu, word(|e| e.alu(ADD, w, O, O, O)), d, &[x, k]);
    }

    pub fn add_scaled(&mut self, d: VReg, base: VReg, index: Extended, scale: u32) {
        if scale.is_power_of_two() {
            let by = scale.trailing_zeros();
            if index.extend == Extend::Uxtx {
                let kind = if by == 0 { Kind::Alu } else { Kind::Lea2 };
                return self.put(kind, word(|e| e.alu_shift(ADD, Width::X, O, O, O, Shift::Lsl, by)), d, &[base, index.reg]);
            }
            if by <= 4 {
                return self.put(Kind::Lea2, word(|e| e.alu_extend(ADD, Width::X, O, O, O, index.extend, by)), d, &[base, index.reg]);
            }
        }
        let x = self.widened_index(index);
        let even = scale.trailing_zeros();
        let odd = scale >> even;
        if odd > 1 && (odd - 1).is_power_of_two() {
            let t = self.gpr();
            self.put(Kind::Lea2, word(|e| e.alu_shift(ADD, Width::X, O, O, O, Shift::Lsl, (odd - 1).trailing_zeros())), t, &[x, x]);
            return self.put(Kind::Lea2, word(|e| e.alu_shift(ADD, Width::X, O, O, O, Shift::Lsl, even)), d, &[base, t]);
        }
        let k = self.int(scale as i64);
        self.put(Kind::Mul, word(|e| e.mul4(MADD, Width::X, O, O, O, O)), d, &[x, k, base]);
    }
    fn widened_index(&mut self, x: Extended) -> VReg {
        let t = match x.extend {
            Extend::Uxtx => return x.reg,
            _ => self.gpr(),
        };
        match x.extend {
            Extend::Uxtw => self.mov32(t, x.reg),
            _ => self.put(Kind::SignExtend, word(|e| e.field(SBFM, Width::X, O, O, 0, 32)), t, &[x.reg]),
        }
        t
    }

    pub fn index(&mut self, mut idx: Value, scale: &mut u32, disp: &mut i64) -> Option<Extended> {
        loop {
            match self.def(idx) {
                Some(Inst::Iconst(_, c)) => {
                    let by = c.checked_mul(*scale as i64).and_then(|c| c.checked_add(*disp)).filter(|c| near_far(*c));
                    if let Some(by) = by {
                        *disp = by;
                        return None;
                    }
                }
                Some(Inst::Bin(BinOp::Add, a, b)) if self.single(idx) && !self.needed(idx) => {
                    let by = self.iconst(b).and_then(|c| c.checked_mul(*scale as i64)).and_then(|c| c.checked_add(*disp)).filter(|c| near_far(*c));
                    if let Some(by) = by {
                        *disp = by;
                        idx = a;
                        continue;
                    }
                }
                Some(Inst::Bin(BinOp::Shl, a, b)) if !self.needed(idx) => {
                    if let Some(k) = self.iconst(b).filter(|k| (0..=4).contains(k) && (*scale as u64) << k <= 16) {
                        *scale <<= k;
                        idx = a;
                        continue;
                    }
                }
                Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, x)) if !self.needed(idx) && self.ty(x) == Type::I32 => {
                    let extend = match o {
                        CastOp::Zext if self.upper_zero(x) => Extend::Uxtx,
                        CastOp::Zext => Extend::Uxtw,
                        _ => Extend::Sxtw,
                    };
                    return Some(Extended { reg: self.reg(x), extend });
                }
                _ => {}
            }
            return Some(Extended { reg: self.reg(idx), extend: Extend::Uxtx });
        }
    }

    pub fn amode(&mut self, p: Value, off: i32, log2: u32) -> Am {
        let mut v = p;
        let mut disp = off as i64;
        if !near_far(disp) {
            let (b, t) = (self.reg(p), self.gpr());
            self.add_imm(8, t, b, disp);
            return Am::base(t, 0);
        }
        loop {
            if let Some(Sum { base, index, scale, disp: more }) = self.folded_sum(v) {
                let total = disp + more as i64;
                if !near_far(total) {
                    break;
                }
                if index.is_none() {
                    disp = total;
                    v = base;
                    continue;
                }
                let constant = self.iconst(index).and_then(|c| c.checked_mul(scale as i64)).and_then(|c| c.checked_add(total)).filter(|c| near_far(*c));
                if let Some(total) = constant {
                    disp = total;
                    v = base;
                    continue;
                }
                let mut scale = scale;
                let direct = |s: &Self, total: i64, scale: u32, idx: Value| log2 != NO_INDEX && total == 0 && (scale == 1 || scale == 1 << log2) && s.iconst(idx).is_none();
                if (!self.single(v) || self.is_from_outside_the_loop(v)) && !direct(self, total, scale, index) {
                    break;
                }
                let mut total = total;
                let x = self.index(index, &mut scale, &mut total);
                let Some(x) = x else {
                    disp = total;
                    v = base;
                    continue;
                };
                if log2 != NO_INDEX && total != 0 && (scale == 1 || scale == 1 << log2) && let Some(b) = self.fixed_base(base, total) {
                    return Am { base: Some(b), index: Some(x.reg), scale: indexed(x.extend, scale != 1), ..Am::NONE };
                }
                if log2 != NO_INDEX && total == 0 && (scale == 1 || scale == 1 << log2) {
                    let b = self.reg(base);
                    return Am { base: Some(b), index: Some(x.reg), scale: indexed(x.extend, scale != 1), ..Am::NONE };
                }
                let b = self.amode(base, 0, NO_INDEX);
                let t = self.gpr();
                let (b, below) = self.base_and_offset(b);
                self.add_scaled(t, b, x, scale);
                return Am::base(t, (total + below) as i32);
            }
            match self.def(v) {
                Some(Inst::SlotAddr(s, o)) if self.f.slots[s].align_log2 <= 4 => {
                    if !near_total(disp + o as i64) {
                        break;
                    }
                    return Am { sym: MSym::Slot, target: s.0, disp: (disp + o as i64) as i32, ..Am::NONE };
                }
                Some(Inst::GlobalAddr(g, o)) if self.single(v) && !self.needed(v) && log2 != NO_INDEX && !self.repeats() => {
                    let at = disp + o as i64;
                    if self.m.globals[g].align_log2 as u32 >= log2 && at & ((1 << log2) - 1) == 0 && (0..1 << 20).contains(&at) {
                        return Am { sym: MSym::Global, target: g.0, disp: at as i32, ..Am::NONE };
                    }
                    break;
                }
                Some(Inst::Cast(CastOp::IntToPtr, _, x)) if self.iconst(x).is_none() => v = x,
                Some(Inst::Cast(CastOp::PtrToInt, _, x)) if !self.needed(v) && self.ty(v) == Type::I64 => v = x,
                Some(Inst::Bin(BinOp::Add, x, k)) if !self.needed(v) && self.ty(v) == Type::I64 => match self.iconst(k).and_then(|k| disp.checked_add(k)) {
                    Some(total) if near_far(total) && self.iconst(x).is_none() => (disp, v) = (total, x),
                    _ => break,
                },
                _ => break,
            }
        }
        Am::base(self.reg(v), disp as i32)
    }
    fn fixed_base(&mut self, base: Value, off: i64) -> Option<VReg> {
        let at = match self.def(base)? {
            Inst::SlotAddr(s, o) if self.f.slots[s].align_log2 <= 4 && near_total(o as i64 + off) => Remat::Slot(s.0, o + off as i32),
            Inst::GlobalAddr(g, o) if self.repeats() && near_total(o as i64 + off) => Remat::Global(g, o + off as i32),
            _ => return None,
        };
        Some(self.constant(at, 8))
    }
    pub fn base_and_offset(&mut self, am: Am) -> (VReg, i64) {
        match am.sym {
            MSym::Slot => (self.constant(Remat::Slot(am.target, am.disp), 8), 0),
            _ => (am.base.unwrap(), am.disp as i64),
        }
    }
    pub fn exact(&mut self, p: Value) -> VReg {
        let am = self.amode(p, 0, NO_INDEX);
        let (b, off) = self.base_and_offset(am);
        if off == 0 {
            return b;
        }
        let t = self.gpr();
        self.add_imm(8, t, b, off);
        t
    }

    pub fn addr(&mut self, r: Value, base: Value, index: Value, scale: u32, disp: i32) {
        let d = self.reg(r);
        let am = self.amode(base, 0, NO_INDEX);
        let mut total = disp as i64;
        let mut scale = scale;
        let x = if index.is_none() { None } else { self.index(index, &mut scale, &mut total) };
        if am.sym == MSym::Slot && x.is_none() && near_total(am.disp as i64 + total) {
            let s = self.constant(Remat::Slot(am.target, am.disp + total as i32), 8);
            return self.copy(d, s);
        }
        let (b, below) = self.base_and_offset(am);
        total += below;
        let Some(x) = x else { return self.add_imm(8, d, b, total) };
        if total == 0 {
            return self.add_scaled(d, b, x, scale);
        }
        let t = self.gpr();
        self.add_scaled(t, b, x, scale);
        self.add_imm(8, d, t, total);
    }
}

pub const NO_INDEX: u32 = 31;
fn near_far(c: i64) -> bool {
    c.unsigned_abs() < 1 << 30
}
fn near_total(c: i64) -> bool {
    near_far(c) && near(c as i32)
}
