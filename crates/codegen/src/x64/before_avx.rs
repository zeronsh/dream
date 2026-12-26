use super::{BEFORE_AVX, MInst, Op, X64};
use crate::isel::*;
use crate::mir::*;
use dream_ir::{Fcc, UnOp, Value};
use dream_x64::abi::Reg;
use dream_x64::asm::{Alu, Cond, Shift, Un1, vop};

impl Isel<'_, X64> {
    pub fn is_before_avx(&self) -> bool {
        self.out.way == BEFORE_AVX
    }
    pub fn second(&self, o: Opnd) -> Opnd {
        if self.out.vregs[o.v].class == Class::Vec { o.late() } else { o }
    }
    pub fn over_the_first(&self, i: &MInst, defs: &[Opnd], uses: &[Opnd], s: &Src) -> Option<Opnd> {
        let [d] = defs else { return None };
        let [first] = uses else { return None };
        if i.op != Op::V3 || !self.is_before_avx() || matches!(s, Src::R(b) if *b == first.v) {
            return None;
        }
        let commutes = i.vop.commutes() || matches!(i.vop, vop::VADDPS | vop::VADDPD | vop::VMULPS | vop::VMULPD | vop::VADDSS | vop::VADDSD | vop::VMULSS | vop::VMULSD);
        Some(Opnd::tied(d.v, if commutes && matches!(s, Src::R(_)) { 3 } else { 1 }))
    }
    pub fn turned(&self, k: Fcc, a: Value, b: Value) -> (Fcc, Value, Value) {
        match k {
            Fcc::Gt if self.is_before_avx() => (Fcc::Lt, b, a),
            Fcc::Ge if self.is_before_avx() => (Fcc::Le, b, a),
            _ => (k, a, b),
        }
    }

    pub fn shift_by(&mut self, o: Shift, size: u8, d: VReg, x: VReg, n: VReg) {
        self.push(MInst { sub: o as u8, ..MInst::new(Op::ShiftCl, size) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::fixed(n, Reg::RCX).late()]);
    }
    pub fn below_bit(&mut self, size: u8, d: VReg, n: VReg, x: VReg) {
        let (ones, above, below) = (self.int(-1), self.gpr(), self.gpr());
        self.shift_by(Shift::Shl, size, above, ones, n);
        self.push(MInst::new(Op::Not, size), &[Opnd::tied(below, 1)], &[Opnd::reg(above)]);
        self.alu_rr(Alu::And, size, d, below, x);
    }
    pub fn without_bits(&mut self, size: u8, d: VReg, n: VReg, x: Src) {
        let other = self.gpr();
        self.push(MInst::new(Op::Not, size), &[Opnd::tied(other, 1)], &[Opnd::reg(n)]);
        self.alu_src(Alu::And, size, d, other, x);
    }
    pub fn lowest_bit(&mut self, kind: u8, size: u8, d: VReg, x: VReg) {
        let t = self.gpr();
        if kind == 3 {
            self.push(MInst::new(Op::Neg, size), &[Opnd::tied(t, 1)], &[Opnd::reg(x)]);
        } else {
            self.add_imm(size, t, x, -1);
        }
        self.alu_rr(if kind == 2 { Alu::Xor } else { Alu::And }, size, d, t, x);
    }
    pub fn unsigned_product(&mut self, lo: VReg, hi: VReg, x: VReg, y: Src) {
        let flags = if matches!(y, Src::M(_)) { MInst::READS } else { 0 };
        let i = MInst { sub: Un1::Mul as u8, flags, ..MInst::new(Op::Mul1, 8) };
        self.push_rm(i, &[Opnd::fixed(lo, Reg::RAX), Opnd::fixed(hi, Reg::RDX)], &[Opnd::fixed(x, Reg::RAX)], y);
    }
    pub fn search(&mut self, o: UnOp, size: u8, d: VReg, x: Src, never_zero: bool) {
        let bits = size as i64 * 8;
        let up = o == UnOp::Ctz;
        let found = if up && never_zero { d } else { self.gpr() };
        let flags = if matches!(x, Src::M(_)) { MInst::READS } else { 0 };
        self.push_rm(MInst { sub: !up as u8, flags, ..MInst::new(Op::BitSearch, size) }, &[Opnd::reg(found)], &[], x);
        if up && never_zero {
            return;
        }
        let at = if never_zero {
            found
        } else {
            self.use_flags();
            let none = self.int(if up { bits } else { 2 * bits - 1 });
            let at = if up { d } else { self.gpr() };
            self.cmov(Cond::E as u8, size, at, found, none);
            at
        };
        if !up {
            self.alu_ri(Alu::Xor, 4, d, at, bits as i32 - 1);
        }
    }
}
