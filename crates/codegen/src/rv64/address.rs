use super::condition::{Cnd, branch};
use super::{*, MInst};
use crate::isel::{Am, Jump, Select, Src, near};
use crate::mir::*;
use dream_ir::*;
use dream_rv64::imm::fits12;
use dream_rv64::op::*;

const STEP: i64 = 2032;

impl Select<Rv64> for Isel<'_, Rv64> {
    const SPLITS: bool = true;
    fn inst(&mut self, i: InstId) {
        if self.wide { self.wide_inst(i) } else { self.instruction(i) }
    }
    fn mask_values(f: &Function) -> dream_base::BitSet {
        super::vector::mask_values(f)
    }
    fn mask_params(&mut self, b: Block) {
        self.masks_of_params(b);
    }
    fn mask_of(&mut self, v: Value) -> VReg {
        self.mask(v)
    }
    fn jump_on(&mut self, v: Value, _: bool) -> Jump {
        let c = self.cond(v);
        if let Cnd::Known(yes) = c {
            return Jump::Always(yes);
        }
        self.jump_if(c);
        Jump::If
    }
    fn jump_failed(&mut self, flag: Option<VReg>) {
        self.jump_if(Cnd::Truth(flag.unwrap(), true));
    }
    fn jump_compared(&mut self, x: VReg, _: u8, k: Cc, c: i64) {
        let y = self.int(c);
        self.jump_if(branch(k, x, y));
    }
    fn jump_bit(&mut self, mask: u64, y: VReg) {
        let (m, t) = (self.int(mask as i64), self.gpr());
        if self.has(Feature::Zbs) {
            self.rrr(BEXT, t, m, y);
            return self.jump_if(Cnd::Truth(t, true));
        }
        let all = self.gpr();
        self.rrr(SRL, all, m, y);
        self.rri(ANDI, t, all, 1);
        self.jump_if(Cnd::Truth(t, true));
    }
    fn switch_key(&mut self, v: Value, _: u8, x: VReg) {
        let known = match self.ty(v) {
            Type::I8 => self.upper_zero(v),
            _ => self.upper_sign(v),
        };
        if known {
            let s = self.reg(v);
            return self.copy(x, s);
        }
        self.extend_to(v, self.ty(v) != Type::I8, x);
    }
    fn is_clean(&self, v: Value, size: u8) -> bool {
        size != 4 || self.upper_zero(v)
    }
    fn less(&mut self, size: u8, _: bool, d: VReg, x: VReg, lo: i64) {
        self.add_imm(if size == 4 && lo != 0 { Type::I32 } else { Type::I64 }, d, x, lo.wrapping_neg());
    }
    fn store_out(&mut self, v: VReg, at: u32, _: Option<Type>) {
        let am = Am { sym: MSym::Out, disp: at as i32, ..Am::NONE };
        let form = match self.out.class(v) {
            Class::Gpr => SD,
            Class::Vec => FSD,
            Class::Mask => return self.store_vector(v, super::lanes::shape(Type::I64.vec(self.out.vregs[v].bytes as u32 / 8)), am),
        };
        self.store_as(form, v, am, MInst::WRITES | MInst::EFFECT);
    }
    fn callee(&mut self, v: Value, _: bool) -> Src {
        Src::R(self.reg(v))
    }
    fn load_callee(&mut self, d: VReg, am: Am) {
        self.load_as(LD, d, am, MInst::READS);
    }
}

pub const fn load_form(float: bool, bytes: u32) -> Load {
    match (float, bytes) {
        (false, 1) => LBU,
        (false, 2) => LHU,
        (false, 4) => LW,
        (false, _) => LD,
        (true, 4) => FLW,
        (true, _) => FLD,
    }
}
pub const fn store_form(float: bool, bytes: u32) -> Store {
    match (float, bytes) {
        (false, 1) => SB,
        (false, 2) => SH,
        (false, 4) => SW,
        (false, _) => SD,
        (true, 4) => FSW,
        (true, _) => FSD,
    }
}
const fn bytes_of(form: u32) -> u8 {
    1 << (form >> 12 & 3)
}

pub struct Index {
    pub reg: VReg,
    pub low: bool,
}
enum Root {
    At(VReg),
    Slot(u32),
    Global(GlobalId),
}

impl Isel<'_, Rv64> {
    pub fn load_as(&mut self, form: Load, d: VReg, am: Am, flags: u8) {
        self.push_mem(MInst { vop: Code(form.0), flags, ..MInst::new(Op::Load, bytes_of(form.0)) }, &[Opnd::reg(d)], &[], am);
    }
    pub fn store_as(&mut self, form: Store, s: VReg, am: Am, flags: u8) {
        let s = self.or_zero(s);
        self.push_mem(MInst { vop: Code(form.0), flags, ..MInst::new(Op::Store, bytes_of(form.0)) }, &[], &[s], am);
    }
    pub fn fold_load(&mut self, v: Value) -> Option<Am> {
        let (i, p, off) = self.load_source(v)?;
        self.mark_done(i);
        let m = self.memory_of(i);
        Some(self.amode(p, off, 1).within(m))
    }
    pub fn load(&mut self, r: Value, ty: Type, p: Value, off: i32, m: dream_ir::Mem) {
        let am = self.amode(p, off, 1).within(m);
        let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else { self.held(ty) };
        let form = match load_form(!ty.is_gpr(), ty.bytes()) {
            LBU if self.signed.contains(r.0 as usize) => LB,
            LHU if self.signed.contains(r.0 as usize) => LH,
            form => form,
        };
        self.load_as(form, d, am, MInst::READS);
    }
    pub fn held(&mut self, ty: Type) -> VReg {
        if ty.is_gpr() { self.gpr() } else { self.vec(ty.bytes() as u8) }
    }
    pub fn store(&mut self, v: Value, p: Value, off: i32, m: dream_ir::Mem) {
        if let Some(Inst::Cast(CastOp::Bitcast, _, x)) = self.def(v)
            && self.ty(x).is_vector()
            && self.takes(v).is_some()
        {
            let x = (self.reg(x), super::lanes::shape(self.ty(x)));
            let am = self.amode(p, off, 1).within(m);
            return self.store_vector(x.0, x.1, am);
        }
        let (form, x) = self.stored(v);
        let am = self.amode(p, off, 1).within(m);
        self.store_as(form, x, am, MInst::WRITES);
    }
    pub fn stored(&mut self, v: Value) -> (Store, VReg) {
        let ty = self.ty(v);
        if !ty.is_gpr() {
            if let Some(Inst::Fconst(_, 0)) = self.def(v) {
                return (store_form(false, ty.bytes()), self.int(0));
            }
            if let Some(Inst::Cast(CastOp::Bitcast, _, x)) = self.takes(v)
                && self.ty(x).is_gpr()
            {
                return (store_form(false, ty.bytes()), self.reg(x));
            }
            return (store_form(true, ty.bytes()), self.reg(v));
        }
        let form = store_form(false, ty.bytes());
        if ty == Type::B1 {
            return (form, self.reg(v));
        }
        if ty.scalar_bits() < 32
            && let Some(c) = self.iconst(v)
        {
            return (form, self.int(if c as u64 & super::int::low_mask(ty.scalar_bits()) == 0 { 0 } else { c as i32 as i64 }));
        }
        if let Some(Inst::Cast(CastOp::Bitcast, _, x)) = self.takes(v)
            && !self.ty(x).is_gpr()
            && !self.ty(x).is_vector()
        {
            return (store_form(true, ty.bytes()), self.reg(x));
        }
        let mut v = self.low(v, ty.scalar_bits());
        while let Some(Inst::Bin(BinOp::And, x, k)) = self.takes(v)
            && let Some(k) = self.iconst(k)
            && !k as u64 & super::int::low_mask(ty.scalar_bits()) == 0
        {
            v = self.low(x, ty.scalar_bits());
        }
        (form, self.reg(v))
    }

    pub fn add_scaled(&mut self, d: VReg, base: VReg, index: Index, scale: u32) {
        let even = scale.trailing_zeros();
        let odd = scale >> even;
        let direct = even == 0 || even <= 3 && self.has(Feature::Zba);
        if odd == 1 {
            if direct && (!index.low || self.has(Feature::Zba)) {
                return self.add_shifted(d, base, index.reg, even, index.low);
            }
            let t = self.gpr();
            if !index.low {
                self.by(SLLI, t, index.reg, even);
            } else if self.has(Feature::Zba) {
                self.by(SLLI_UW, t, index.reg, even);
            } else {
                let high = self.gpr();
                self.by(SLLI, high, index.reg, 32);
                self.by(SRLI, t, high, 32 - even);
            }
            return self.rrr(ADD, d, t, base);
        }
        let mut x = index.reg;
        if index.low {
            x = self.gpr();
            self.widen(x, index.reg, 32, false);
        }
        let t = self.gpr();
        if direct {
            self.mul_const(t, x, odd as i64, Type::I64);
            return self.add_shifted(d, base, t, even, false);
        }
        self.mul_const(t, x, scale as i64, Type::I64);
        self.rrr(ADD, d, t, base);
    }

    fn index(&mut self, mut idx: Value, scale: &mut u32, disp: &mut i64) -> Option<Index> {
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
                    if let Some(k) = self.iconst(b).filter(|k| (0..=16).contains(k) && (*scale as u64) << k <= 1 << 20) {
                        *scale <<= k;
                        idx = a;
                        continue;
                    }
                }
                Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, x)) if !self.needed(idx) && self.ty(x) == Type::I32 => {
                    let low = o == CastOp::Zext && !self.upper_zero(x);
                    if low && (!self.single(idx) || self.load_foldable(x)) {
                        return Some(Index { reg: self.reg(idx), low: false });
                    }
                    return Some(Index { reg: self.reg(x), low });
                }
                _ => {}
            }
            return Some(Index { reg: self.reg(idx), low: false });
        }
    }

    fn root(&mut self, p: Value, off: i64, globals: bool) -> (Root, i64) {
        let mut v = p;
        let mut disp = off;
        loop {
            match self.def(v) {
                Some(Inst::Addr { base, index, scale, disp: more }) if self.foldable.contains(v.0 as usize) && !self.needed(v) => {
                    let mut total = disp + more as i64;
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
                    if !self.single(v) || self.is_from_outside_the_loop(v) {
                        break;
                    }
                    let mut scale = scale;
                    let Some(x) = self.index(index, &mut scale, &mut total) else {
                        disp = total;
                        v = base;
                        continue;
                    };
                    let (b, below) = self.base_and_offset(base, total);
                    let t = self.gpr();
                    self.add_scaled(t, b, x, scale);
                    return (Root::At(t), below);
                }
                Some(Inst::SlotAddr(s, o)) if self.f.slots[s].align_log2 <= 4 && near_total(disp + o as i64) => return (Root::Slot(s.0), disp + o as i64),
                Some(Inst::GlobalAddr(g, o)) if globals && self.single(v) && !self.needed(v) && !self.repeats() && near_total(disp + o as i64) => {
                    return (Root::Global(g), disp + o as i64);
                }
                Some(Inst::Cast(CastOp::IntToPtr, _, x)) if !self.needed(v) && self.iconst(x).is_none() => v = x,
                _ => break,
            }
        }
        (Root::At(self.reg(v)), disp)
    }
    fn base_and_offset(&mut self, p: Value, off: i64) -> (VReg, i64) {
        match self.root(p, 0, false) {
            (Root::At(b), below) => (b, below + off),
            (Root::Slot(s), below) if !fits12(off) && near_total(below + off) => (self.constant(Remat::Slot(s, (below + off) as i32), 8), 0),
            (Root::Slot(s), below) => (self.constant(Remat::Slot(s, below as i32), 8), off),
            (Root::Global(_), _) => unreachable!(),
        }
    }
    pub fn amode(&mut self, p: Value, off: i32, room: i64) -> Am {
        let (root, at) = self.root(p, off as i64, room == 1);
        let b = match root {
            Root::Slot(s) => return Am { sym: MSym::Slot, target: s, disp: at as i32, ..Am::NONE },
            Root::Global(g) => return Am { sym: MSym::Global, target: g.0, disp: at as i32, ..Am::NONE },
            Root::At(b) => b,
        };
        let fits = |at: i64| fits12(at) && fits12(at + room - 1);
        if fits(at) {
            return Am::base(b, at as i32);
        }
        let low = at << 52 >> 52;
        let first = match at {
            _ if at > 0 && fits(at - STEP) => STEP,
            _ if at < 0 && fits(at + 2048) => -2048,
            _ if fits(low) => at - low,
            _ => at,
        };
        let t = self.gpr();
        self.add_imm(Type::I64, t, b, first);
        Am::base(t, (at - first) as i32)
    }
    pub fn exact(&mut self, p: Value) -> VReg {
        let (b, off) = self.base_and_offset(p, 0);
        if off == 0 {
            return b;
        }
        let t = self.gpr();
        self.add_imm(Type::I64, t, b, off);
        t
    }

    pub fn addr(&mut self, r: Value, base: Value, index: Value, scale: u32, disp: i32) {
        let d = self.reg(r);
        let mut total = disp as i64;
        let mut scale = scale;
        let x = if index.is_none() { None } else { self.index(index, &mut scale, &mut total) };
        let Some(x) = x else {
            return match self.root(base, total, false) {
                (Root::Slot(s), at) => {
                    let s = self.constant(Remat::Slot(s, at as i32), 8);
                    self.copy(d, s)
                }
                (Root::At(b), at) => self.add_imm(Type::I64, d, b, at),
                (Root::Global(_), _) => unreachable!(),
            };
        };
        let (b, total) = self.base_and_offset(base, total);
        if total == 0 {
            return self.add_scaled(d, b, x, scale);
        }
        let t = self.gpr();
        self.add_scaled(t, b, x, scale);
        self.add_imm(Type::I64, d, t, total);
    }
}

fn near_far(c: i64) -> bool {
    c.unsigned_abs() < 1 << 30
}
fn near_total(c: i64) -> bool {
    near_far(c) && near(c as i32)
}
