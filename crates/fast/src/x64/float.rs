use crate::analyze::*;
use crate::machine::*;
use crate::x64::*;
use dream_ir::*;
use dream_x64::*;
use dream_x64::Mem;

#[derive(Clone, Copy)]
pub enum Stub {
    Saturate { from: Label, back: Label, x: Reg, d: Reg, double: bool, min: i64, max: i64 },
    FloatToU64 { from: Label, back: Label, x: Reg, d: Reg, double: bool },
    U64ToFloat { from: Label, back: Label, r: Reg, t: Reg, d: Reg, double: bool },
}

pub fn pick(double: bool, single_op: Vop, double_op: Vop) -> Vop {
    if double { double_op } else { single_op }
}

impl Floats<X64> for Compiler64<'_> {
    fn fma(&mut self, v: Value, a: Value, b: Value, c: Value) {
        let ty = self.inf(v).ty;
        let l = L::of(ty);
        let dbl = ty.scalar() == Type::F64;
        let vector = ty.is_vector();
        let forms = |s: Vop, d: Vop, ps: Vop, pd: Vop| if vector { pick(dbl, ps, pd) } else { pick(dbl, s, d) };
        let y = self.reg(b);
        if self.dying(c, 1) || !self.dying(a, 1) {
            let x = self.reg(a);
            let d = self.take(c, v);
            self.a.v3(forms(vop::VFMADD231SS, vop::VFMADD231SD, vop::VFMADD231PS, vop::VFMADD231PD), l, d, x, y);
            self.release(a);
            self.release(b);
            return self.define(v, d);
        }
        let z = self.reg(c);
        let d = self.take(a, v);
        self.a.v3(forms(vop::VFMADD213SS, vop::VFMADD213SD, vop::VFMADD213PS, vop::VFMADD213PD), l, d, y, z);
        self.release(b);
        self.release(c);
        self.define(v, d);
    }
    fn fcompare(&mut self, cc: Fcc, a: Value, b: Value) -> Cnd {
        let dbl = self.inf(a).ty == Type::F64;
        let (a, b, c) = match cc {
            Fcc::Eq => (a, b, Cnd::And(Cond::E, Cond::Np)),
            Fcc::Ne => (a, b, Cnd::Or(Cond::Ne, Cond::P)),
            Fcc::Lt => (b, a, Cnd::One(Cond::A)),
            Fcc::Le => (b, a, Cnd::One(Cond::Ae)),
            Fcc::Gt => (a, b, Cnd::One(Cond::A)),
            Fcc::Ge => (a, b, Cnd::One(Cond::Ae)),
            Fcc::Ord => (a, b, Cnd::One(Cond::Np)),
            Fcc::Uno => (a, b, Cnd::One(Cond::P)),
        };
        let x = self.reg(a);
        let y = self.vrm(b);
        self.a.v2(pick(dbl, vop::VUCOMISS, vop::VUCOMISD), L::X, x, y);
        self.release(a);
        self.release(b);
        c
    }
}

impl Compiler64<'_> {
    pub fn vrm(&mut self, v: Value) -> Rm {
        match self.opnd(v) {
            Opnd::R(r) => Rm::R(r),
            Opnd::M(m) => Rm::M(m),
            Opnd::I(_) => unreachable!(),
        }
    }
    pub fn fbin(&mut self, v: Value, op: BinOp, mut a: Value, mut b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        let dbl = ty == Type::F64;
        if op.commutative() && (self.inf(a).kind == Kind::Load || self.inf(a).kind == Kind::Fconst) {
            std::mem::swap(&mut a, &mut b);
        }
        if op == FCopysign {
            return self.copysign(v, a, b);
        }
        let vop = match op {
            FAdd => pick(dbl, vop::VADDSS, vop::VADDSD),
            FSub => pick(dbl, vop::VSUBSS, vop::VSUBSD),
            FMul => pick(dbl, vop::VMULSS, vop::VMULSD),
            FDiv => pick(dbl, vop::VDIVSS, vop::VDIVSD),
            FMin => pick(dbl, vop::VMINSS, vop::VMINSD),
            _ => pick(dbl, vop::VMAXSS, vop::VMAXSD),
        };
        let y = self.vrm(b);
        let x = self.reg(a);
        self.release(a);
        self.release(b);
        let d = self.result(v);
        self.a.v3(vop, L::X, d, x, y);
    }
    fn sign_mem(&mut self, ty: Type, keep: bool) -> Mem {
        let sz = Sz::of(ty.scalar());
        let bits = 1u64 << (sz.bits() - 1);
        self.splat_mem(if keep { bits } else { bits - 1 }, sz, L::of(ty))
    }
    pub fn copysign(&mut self, v: Value, a: Value, b: Value) {
        let ty = self.inf(v).ty;
        let l = L::of(ty);
        let sign = self.sign_mem(ty, true);
        let rest = self.sign_mem(ty, false);
        let y = self.reg(b);
        self.a.v3(vop::VANDPS, l, V15, y, sign);
        let x = self.reg(a);
        self.a.v3(vop::VANDPS, l, V14, x, rest);
        self.release(a);
        self.release(b);
        let d = self.result(v);
        self.a.v3(vop::VORPS, l, d, V14, V15);
    }
    pub fn fun(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.inf(v).ty;
        let l = L::of(ty);
        let dbl = ty.scalar() == Type::F64;
        if matches!(op, FNeg | FAbs) {
            let m = self.sign_mem(ty, op == FNeg);
            let x = self.reg(a);
            self.release(a);
            let d = self.result(v);
            return self.a.v3(if op == FNeg { vop::VXORPS } else { vop::VANDPS }, l, d, x, m);
        }
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        let round = match op {
            FSqrt if ty.is_vector() => return self.a.v2(pick(dbl, vop::VSQRTPS, vop::VSQRTPD), l, d, x),
            FSqrt => return self.a.v3(pick(dbl, vop::VSQRTSS, vop::VSQRTSD), l, d, x, x),
            FFloor => 9,
            FCeil => 10,
            FTrunc => 11,
            FRound => 8,
            _ => unreachable!(),
        };
        if ty.is_vector() {
            self.a.v2i(pick(dbl, vop::VROUNDPS, vop::VROUNDPD), l, d, x, round);
        } else {
            self.a.v3i(pick(dbl, vop::VROUNDSS, vop::VROUNDSD), l, d, x, x, round);
        }
    }

    pub fn float_cast(&mut self, v: Value, op: CastOp, from: Type, to: Type, a: Value) {
        use CastOp::*;
        match op {
            FpExt | FpTrunc => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v3(if op == FpExt { vop::VCVTSS2SD } else { vop::VCVTSD2SS }, L::X, d, x, x);
            }
            SiToFp | UiToFp => {
                let r = self.rm_extended(a, op == SiToFp);
                let t = if from == Type::I64 && op == UiToFp { Some(self.gpr_temp()) } else { None };
                self.release(a);
                let d = self.result(v);
                self.int_to_float(op == SiToFp, from, to, r, d, t);
            }
            FpToSi | FpToUi => {
                let x = self.reg(a);
                let d = self.alloc_for(v);
                let t = self.gpr_temp();
                self.float_to_int(op == FpToSi, from, to, x, d, t);
                self.release(a);
                self.define(v, d);
            }
            _ => unreachable!(),
        }
    }
    fn rm_extended(&mut self, a: Value, signed: bool) -> Rm {
        let ty = self.inf(a).ty;
        if ty == Type::I64 || ty == Type::I32 && signed {
            return if ty == Type::I64 && !signed { Rm::R(self.reg(a)) } else { self.rm(a) };
        }
        Rm::R(self.extended(a, signed))
    }
    pub fn int_to_float(&mut self, signed: bool, from: Type, to: Type, r: Rm, d: Reg, t: Option<Reg>) {
        let dbl = to.scalar() == Type::F64;
        let op = pick(dbl, vop::VCVTSI2SS, vop::VCVTSI2SD);
        if from.scalar() == Type::I64 && !signed {
            let Rm::R(r) = r else { unreachable!() };
            let (stub, back) = (self.a.label(), self.a.label());
            self.a.test(Sz::Q, r, r);
            self.a.jcc(Cond::S, stub);
            self.a.v3(op.wide(), L::X, d, V15, r);
            self.a.bind(back);
            self.own.stubs.push(Stub::U64ToFloat { from: stub, back, r, t: t.unwrap(), d, double: dbl });
            return;
        }
        let wide = from.scalar() == Type::I64 || from.scalar() == Type::I32 && !signed;
        self.a.v3(op.wide_if(wide), L::X, d, V15, r);
    }
    pub fn float_to_int(&mut self, signed: bool, from: Type, to: Type, x: Reg, d: Reg, t: Reg) {
        let double = from.scalar() == Type::F64;
        let op = pick(double, vop::VCVTTSS2SI, vop::VCVTTSD2SI);
        let bits = to.scalar_bits();
        let (stub, back) = (self.a.label(), self.a.label());
        if bits == 1 {
            let one = self.fconst_mem(from.scalar(), if double { 1f64.to_bits() } else { 1f32.to_bits() as u64 });
            if signed {
                let sign = self.sign_mem(from.scalar(), true);
                self.a.v3(vop::VXORPS, L::X, V15, x, sign);
            } else {
                self.a.vmov(L::X, V15, x);
            }
            self.a.v2(pick(double, vop::VUCOMISS, vop::VUCOMISD), L::X, V15, one);
            self.a.setcc(Cond::Ae, d);
            return;
        }
        if !signed && bits == 64 {
            self.a.v2(op.wide(), L::X, d, x);
            self.a.test(Sz::Q, d, d);
            self.a.jcc(Cond::S, stub);
            self.a.bind(back);
            return self.own.stubs.push(Stub::FloatToU64 { from: stub, back, x, d, double });
        }
        let (min, max) = if signed { (i64::MIN >> (64 - bits), i64::MAX >> (64 - bits)) } else { (0, (u64::MAX >> (64 - bits)) as i64) };
        let sz = Sz::of(to);
        if signed && bits >= 32 {
            self.a.v2(op.wide_if(bits == 64), L::X, d, x);
            self.a.alu_imm(Alu::Cmp, sz, d, 1);
            self.a.jcc(Cond::O, stub);
        } else if signed {
            self.a.v2(op, L::X, d, x);
            self.a.movsx(sz, Sz::D, t, d);
            self.a.alu(Alu::Cmp, Sz::D, t, d);
            self.a.jcc(Cond::Ne, stub);
        } else {
            self.a.v2(op.wide(), L::X, d, x);
            self.a.movzx(sz, t, d);
            self.a.alu(Alu::Cmp, Sz::Q, t, d);
            self.a.jcc(Cond::Ne, stub);
        }
        self.a.bind(back);
        self.own.stubs.push(Stub::Saturate { from: stub, back, x, d, double, min, max });
    }

    pub fn emit_stubs(&mut self) {
        for k in 0..self.own.stubs.len() {
            let s = self.own.stubs[k];
            let a = &mut self.a;
            match s {
                Stub::Saturate { from, back, x, d, double, min, max } => {
                    let nan = a.label();
                    a.bind(from);
                    let cmp = pick(double, vop::VUCOMISS, vop::VUCOMISD);
                    a.v2(cmp, L::X, x, x);
                    a.jcc(Cond::P, nan);
                    a.v3(vop::VXORPS, L::X, V15, V15, V15);
                    a.v2(cmp, L::X, x, V15);
                    a.mov_imm(d, max);
                    a.jcc(Cond::A, back);
                    a.mov_imm(d, min);
                    a.jmp(back);
                    a.bind(nan);
                    a.zero(d);
                    a.jmp(back);
                }
                Stub::FloatToU64 { from, back, x, d, double } => {
                    let two63 = if double { 9223372036854775808f64.to_bits() } else { 9223372036854775808f32.to_bits() as u64 };
                    let m = Mem::rodata(a.const_data(&two63.to_le_bytes()[..if double { 8 } else { 4 }], if double { 8 } else { 4 }));
                    let (zero, top) = (a.label(), a.label());
                    a.bind(from);
                    a.v3(vop::VXORPS, L::X, V15, V15, V15);
                    a.v2(pick(double, vop::VUCOMISS, vop::VUCOMISD), L::X, x, V15);
                    a.jcc(Cond::P, zero);
                    a.jcc(Cond::Be, zero);
                    a.v3(pick(double, vop::VSUBSS, vop::VSUBSD), L::X, V15, x, m);
                    a.v2(pick(double, vop::VCVTTSS2SI, vop::VCVTTSD2SI).wide(), L::X, d, V15);
                    a.test(Sz::Q, d, d);
                    a.jcc(Cond::S, top);
                    a.bt_imm(Bt::Set, Sz::Q, d, 63);
                    a.jmp(back);
                    a.bind(top);
                    a.mov_imm(d, -1);
                    a.jmp(back);
                    a.bind(zero);
                    a.zero(d);
                    a.jmp(back);
                }
                Stub::U64ToFloat { from, back, r, t, d, double } => {
                    let even = a.label();
                    a.bind(from);
                    a.mov(Sz::Q, t, r);
                    a.shift_imm(Shift::Shr, Sz::Q, t, 1);
                    a.jcc(Cond::Ae, even);
                    a.alu_imm(Alu::Or, Sz::Q, t, 1);
                    a.bind(even);
                    a.v3(pick(double, vop::VCVTSI2SS, vop::VCVTSI2SD).wide(), L::X, d, V15, t);
                    a.v3(pick(double, vop::VADDSS, vop::VADDSD), L::X, d, d, d);
                    a.jmp(back);
                }
            }
        }
    }
}
