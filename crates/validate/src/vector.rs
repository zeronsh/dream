use crate::lift::{Lifter, Res, unsupported};
use crate::state::*;
use dream_ir::*;
use dream_x64::decode::{Arg, Decoded};
use dream_x64::{VShift, Vop, vop::*};

const I8: Type = Type::I8;
const I16: Type = Type::I16;
const I32: Type = Type::I32;
const I64: Type = Type::I64;
const F32: Type = Type::F32;
const F64: Type = Type::F64;

fn binary(o: Vop) -> Option<(BinOp, Type)> {
    use BinOp::*;
    Some(match o {
        VADDPS | VADDSS => (FAdd, F32),
        VADDPD | VADDSD => (FAdd, F64),
        VSUBPS | VSUBSS => (FSub, F32),
        VSUBPD | VSUBSD => (FSub, F64),
        VMULPS | VMULSS => (FMul, F32),
        VMULPD | VMULSD => (FMul, F64),
        VDIVPS | VDIVSS => (FDiv, F32),
        VDIVPD | VDIVSD => (FDiv, F64),
        VMINPS | VMINSS => (FMin, F32),
        VMINPD | VMINSD => (FMin, F64),
        VMAXPS | VMAXSS => (FMax, F32),
        VMAXPD | VMAXSD => (FMax, F64),
        VPADDB => (Add, I8),
        VPADDW => (Add, I16),
        VPADDD => (Add, I32),
        VPADDQ => (Add, I64),
        VPSUBB => (Sub, I8),
        VPSUBW => (Sub, I16),
        VPSUBD => (Sub, I32),
        VPSUBQ => (Sub, I64),
        VPADDSB => (SAddSat, I8),
        VPADDSW => (SAddSat, I16),
        VPADDUSB => (UAddSat, I8),
        VPADDUSW => (UAddSat, I16),
        VPSUBSB => (SSubSat, I8),
        VPSUBSW => (SSubSat, I16),
        VPSUBUSB => (USubSat, I8),
        VPSUBUSW => (USubSat, I16),
        VPMULLW => (Mul, I16),
        VPMULLD => (Mul, I32),
        VPMULLQ => (Mul, I64),
        VPMINSQ => (SMin, I64),
        VPMAXSQ => (SMax, I64),
        VPMINUQ => (UMin, I64),
        VPMAXUQ => (UMax, I64),
        VPROLVD => (Rotl, I32),
        VPROLVQ => (Rotl, I64),
        VPRORVD => (Rotr, I32),
        VPRORVQ => (Rotr, I64),
        VPMULHW => (SMulHi, I16),
        VPMULHUW => (UMulHi, I16),
        VPMINUB => (UMin, I8),
        VPMINUW => (UMin, I16),
        VPMINUD => (UMin, I32),
        VPMINSB => (SMin, I8),
        VPMINSW => (SMin, I16),
        VPMINSD => (SMin, I32),
        VPMAXUB => (UMax, I8),
        VPMAXUW => (UMax, I16),
        VPMAXUD => (UMax, I32),
        VPMAXSB => (SMax, I8),
        VPMAXSW => (SMax, I16),
        VPMAXSD => (SMax, I32),
        VPAND | VPANDQ | VANDPS | VANDPD => (And, I64),
        VPOR | VPORQ | VORPS | VORPD => (Or, I64),
        VPXOR | VPXORQ | VXORPS | VXORPD => (Xor, I64),
        _ => return None,
    })
}

fn scalar_op(o: Vop) -> bool {
    matches!(
        o,
        VADDSS | VADDSD | VSUBSS | VSUBSD | VMULSS | VMULSD | VDIVSS | VDIVSD | VMINSS | VMINSD | VMAXSS | VMAXSD | VSQRTSS | VSQRTSD | VROUNDSS | VROUNDSD | VCMPSS | VCMPSD | VCVTSS2SD | VCVTSD2SS
    )
}

fn fused(o: Vop) -> Option<(u8, bool, bool, bool, Type)> {
    let n = o.name()?;
    let rest = n.strip_prefix('V')?;
    let (negated, rest) = rest.strip_prefix("FN").map_or((false, rest.strip_prefix('F')?), |r| (true, r));
    let (minus, rest) = rest.strip_prefix("MADD").map(|r| (false, r)).or_else(|| rest.strip_prefix("MSUB").map(|r| (true, r)))?;
    let order = match rest.get(..3)? {
        "132" => 0,
        "213" => 1,
        "231" => 2,
        _ => return None,
    };
    let (packed, ty) = match &rest[3..] {
        "PS" => (true, F32),
        "PD" => (true, F64),
        "SS" => (false, F32),
        "SD" => (false, F64),
        _ => return None,
    };
    Some((order, negated, minus, packed, ty))
}

fn two_steps(table: u8) -> Option<(BinOp, BinOp, [usize; 3])> {
    const INPUTS: [u8; 3] = [0xf0, 0xcc, 0xaa];
    let apply = |o: BinOp, a: u8, b: u8| match o {
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        _ => a & !b,
    };
    let ops = [BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot];
    let orders = [[0, 1, 2], [1, 0, 2], [0, 2, 1], [2, 0, 1], [1, 2, 0], [2, 1, 0]];
    ops.iter()
        .flat_map(|i| ops.iter().map(move |o| (*i, *o)))
        .flat_map(|(i, o)| orders.map(|k| (i, o, k)))
        .find(|&(i, o, [x, y, z])| apply(o, apply(i, INPUTS[x], INPUTS[y]), INPUTS[z]) == table)
}

pub fn predicate(k: i64) -> Option<(Fcc, bool)> {
    const IS_QUIET: i64 = 16;
    Some(match k & !IS_QUIET {
        0 => (Fcc::Eq, false),
        1 => (Fcc::Lt, false),
        2 => (Fcc::Le, false),
        3 => (Fcc::Uno, false),
        4 => (Fcc::Ne, false),
        5 => (Fcc::Lt, true),
        6 => (Fcc::Le, true),
        7 => (Fcc::Ord, false),
        9 => (Fcc::Ge, true),
        10 => (Fcc::Gt, true),
        13 => (Fcc::Ge, false),
        14 => (Fcc::Gt, false),
        _ => return None,
    })
}
pub fn shifted(o: VShift) -> Option<(BinOp, Type)> {
    Some(match o {
        VShift::BytesRight | VShift::BytesLeft => return None,
        VShift::Wrl => (BinOp::LShr, I16),
        VShift::Wra => (BinOp::AShr, I16),
        VShift::Wll => (BinOp::Shl, I16),
        VShift::Drl => (BinOp::LShr, I32),
        VShift::Dra => (BinOp::AShr, I32),
        VShift::Dll => (BinOp::Shl, I32),
        VShift::Qrl => (BinOp::LShr, I64),
        VShift::Qll => (BinOp::Shl, I64),
        VShift::Qra => (BinOp::AShr, I64),
        VShift::RotateD => (BinOp::Rotl, I32),
        VShift::RotateQ => (BinOp::Rotl, I64),
    })
}

fn total(p: &Parts) -> u8 {
    p.iter().map(|p| p.1).sum()
}
fn packed(ty: Type, bytes: u8) -> Type {
    let n = bytes as u32 / ty.bytes();
    if n > 1 { ty.vec(n) } else { ty }
}

impl Lifter<'_> {
    pub fn defined(&self, parts: &[&Parts], one: u8) -> u8 {
        let mut n = total(parts[0]);
        for p in parts {
            let mut at = 0;
            for (p, len) in p.iter() {
                if *p == Piece::Undef {
                    n = n.min(at);
                    break;
                }
                at += len;
            }
        }
        if n < one { 0 } else { 1 << n.ilog2() }
    }
    pub fn lanes(&mut self, sources: Vec<Parts>, ty: Type, f: &mut dyn FnMut(&mut Self, &[Value], Type) -> Res<Value>) -> Res<Parts> {
        let sources: Vec<Parts> = sources.into_iter().map(|p| self.resolved(p)).collect();
        let whole = total(&sources[0]);
        let n = self.defined(&sources.iter().collect::<Vec<_>>(), ty.bytes() as u8);
        let one = ty.bytes() as u8;
        let holes = |s: &Parts, at: u8| part(s, at, one).iter().filter(|p| p.0 == Piece::Undef).map(|p| p.1).sum::<u8>();
        self.mixed |= (n..whole).step_by(one as usize).any(|at| sources.iter().any(|s| (1..one).contains(&holes(s, at))) || sources.iter().all(|s| holes(s, at) == 0));
        if n == 0 {
            return Ok(vec![(Piece::Undef, whole)]);
        }
        let all = packed(ty, n);
        let mut v = vec![];
        for s in &sources {
            v.push(self.typed(s, all)?);
        }
        let r = f(self, &v, all)?;
        let made = self.f.ty(r).bytes() as u8;
        let mut out = vec![(Piece::Val(r), made)];
        let left = (whole as u32 * made as u32 / n as u32) as u8 - made;
        if left > 0 {
            out.push((Piece::Undef, left));
        }
        Ok(out)
    }

    fn splat(&mut self, ty: Type, c: u64) -> Value {
        let one = ty.scalar();
        let v = self.int(one, c);
        if ty.is_vector() { self.ins(Inst::Splat(ty, v)) } else { v }
    }
    fn picked(&mut self, d: &Decoded, sources: &[usize], pick: impl Fn(u8) -> Option<(usize, u8)>, one: u8, count: u8) -> Res<()> {
        let mut read = vec![];
        for s in sources {
            read.push(self.read(d, *s)?);
        }
        let mut out = vec![];
        for k in 0..count {
            match pick(k) {
                Some((s, at)) => out.extend(part(&read[s], at * one, one)),
                None => out.push((Piece::Zero, one)),
            }
        }
        self.write(d, 0, joined(out))
    }
    fn low(&mut self, d: &Decoded, v: Parts) -> Res<()> {
        let n = total(&v);
        let mut out = v;
        let Arg::R(a) = d.arg(1) else { return unsupported(self.describe("a vector operand")) };
        out.extend(part(&self.reg_parts(a, 16), n, 16 - n));
        self.write(d, 0, joined(out))
    }

    pub fn vector(&mut self, d: &Decoded, o: Vop) -> Res<()> {
        let all = 16u8 << d.l as u8;
        if let Some((op, ty)) = binary(o) {
            if matches!(op, BinOp::And | BinOp::Or | BinOp::Xor) {
                return self.bitwise(d, op);
            }
            let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
            let single = scalar_op(o);
            let a = if single { part(&a, 0, ty.bytes() as u8) } else { a };
            let r = self.lanes(vec![a, b], ty, &mut |l, v, _| Ok(l.bin(op, v[0], v[1])))?;
            return if single { self.low(d, r) } else { self.write(d, 0, r) };
        }
        if let Some((order, negated, minus, whole, ty)) = fused(o) {
            let n = if whole { all } else { ty.bytes() as u8 };
            let (a, b, c) = (self.read(d, 0)?, self.read(d, 1)?, self.read(d, 2)?);
            let (a, b) = (part(&a, 0, n), part(&b, 0, n));
            let [x, y, z] = match order {
                0 => [a, c, b],
                1 => [b, a, c],
                _ => [b, c, a],
            };
            let r = self.lanes(vec![x, y, z], ty, &mut |l, v, _| {
                let x = if negated { l.ins(Inst::Un(UnOp::FNeg, v[0])) } else { v[0] };
                let z = if minus { l.ins(Inst::Un(UnOp::FNeg, v[2])) } else { v[2] };
                Ok(l.ins(Inst::Fma(x, v[1], z)))
            })?;
            if whole {
                return self.write(d, 0, r);
            }
            let Arg::R(own) = d.arg(0) else { unreachable!() };
            let mut out = r;
            out.extend(part(&self.reg_parts(own, 16), n, 16 - n));
            return self.write(d, 0, out);
        }
        match o {
            VMOVDQU8 | VMOVDQU16 | VMOVDQU32 | VMOVDQU64 | VMOVDQU8_ST | VMOVDQU16_ST | VMOVDQU32_ST | VMOVDQU64_ST | VMOVUPS | VMOVUPD | VMOVDQU | VMOVUPS_ST | VMOVUPD_ST | VMOVDQU_ST | VMOVD | VMOVD_ST | VMOVQ_GPR | VMOVQ_GPR_ST | VMOVQ | VMOVQ_ST => {
                let p = self.read(d, 1)?;
                self.write(d, 0, p)
            }
            VMOVSS | VMOVSD if d.args().len() == 2 => {
                let p = self.read(d, 1)?;
                self.write(d, 0, p)
            }
            VMOVSS_ST | VMOVSD_ST => {
                let p = self.read(d, 1)?;
                self.write(d, 0, p)
            }
            VMOVSS | VMOVSD => {
                let n = if o == VMOVSS { 4 } else { 8 };
                let p = self.read(d, 2)?;
                self.low(d, part(&p, 0, n))
            }
            VMOVAPS | VMOVAPD | VMOVDQA | VMOVAPS_ST | VMOVAPD_ST | VMOVDQA_ST | VMOVNTPS_ST | VMOVNTDQ_ST => match (d.arg(0), d.arg(1)) {
                (_, Arg::M(m)) => {
                    let ea = self.ea(d, m)?;
                    let p = self.load_parts(ea, all, all)?;
                    self.write(d, 0, p)
                }
                (Arg::M(m), Arg::R(r)) => {
                    let ea = self.ea(d, m)?;
                    let p = self.reg_parts(r, all);
                    self.store_parts(ea, &p, all)
                }
                _ => {
                    let p = self.read(d, 1)?;
                    self.write(d, 0, p)
                }
            },
            VPANDN | VPANDNQ | VANDNPS | VANDNPD => {
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let r = self.chunks(a, b, &mut |l, a, b| Ok(l.bin(BinOp::AndNot, b, a)))?;
                self.write(d, 0, r)
            }
            VSQRTPS | VSQRTPD | VPABSB | VPABSW | VPABSD | VPABSQ | VPOPCNTB | VPOPCNTW | VPOPCNTD | VPOPCNTQ | VPLZCNTD | VPLZCNTQ => {
                let (u, ty) = match o {
                    VSQRTPS => (UnOp::FSqrt, F32),
                    VSQRTPD => (UnOp::FSqrt, F64),
                    VPABSB => (UnOp::Abs, I8),
                    VPABSW => (UnOp::Abs, I16),
                    VPABSD => (UnOp::Abs, I32),
                    VPABSQ => (UnOp::Abs, I64),
                    VPLZCNTD => (UnOp::Clz, I32),
                    VPLZCNTQ => (UnOp::Clz, I64),
                    VPOPCNTB => (UnOp::Popcnt, I8),
                    VPOPCNTW => (UnOp::Popcnt, I16),
                    VPOPCNTD => (UnOp::Popcnt, I32),
                    _ => (UnOp::Popcnt, I64),
                };
                let a = self.read(d, 1)?;
                let r = self.lanes(vec![a], ty, &mut |l, v, _| Ok(l.ins(Inst::Un(u, v[0]))))?;
                self.write(d, 0, r)
            }
            VSQRTSS | VSQRTSD => {
                let a = self.read(d, 2)?;
                let r = self.lanes(vec![a], if o == VSQRTSS { F32 } else { F64 }, &mut |l, v, _| Ok(l.ins(Inst::Un(UnOp::FSqrt, v[0]))))?;
                self.low(d, r)
            }
            VROUNDPS | VROUNDPD | VROUNDSS | VROUNDSD => {
                let single = matches!(o, VROUNDSS | VROUNDSD);
                let k = if single { 2 } else { 1 };
                let Arg::I(mode) = d.arg(k + 1) else { unreachable!() };
                let u = match mode & 7 {
                    0 => UnOp::FRound,
                    1 => UnOp::FFloor,
                    2 => UnOp::FCeil,
                    3 => UnOp::FTrunc,
                    _ => return unsupported(self.describe("the current rounding mode")),
                };
                let a = self.read(d, k)?;
                let ty = if matches!(o, VROUNDPS | VROUNDSS) { F32 } else { F64 };
                let r = self.lanes(vec![a], ty, &mut |l, v, _| Ok(l.ins(Inst::Un(u, v[0]))))?;
                if single { self.low(d, r) } else { self.write(d, 0, r) }
            }
            VUCOMISS | VUCOMISD | VCOMISS | VCOMISD => {
                let ty = if matches!(o, VUCOMISS | VCOMISS) { F32 } else { F64 };
                let (a, b) = (self.read(d, 0)?, self.read(d, 1)?);
                let (a, b) = (self.typed(&a, ty)?, self.typed(&b, ty)?);
                self.s.flags = Flags::float(a, b);
                Ok(())
            }
            VCMPPS | VCMPPD | VCMPSS | VCMPSD => {
                let single = matches!(o, VCMPSS | VCMPSD);
                let ty = if matches!(o, VCMPPS | VCMPSS) { F32 } else { F64 };
                let Arg::I(k) = d.arg(3) else { unreachable!() };
                let Some((c, negated)) = predicate(k) else { return unsupported(self.describe("a comparison")) };
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let a = if single { part(&a, 0, ty.bytes() as u8) } else { a };
                let mask = Type::int_of_bytes(ty.bytes());
                let r = self.lanes(vec![a, b], ty, &mut |l, v, _| {
                    let r = l.ins(Inst::Fcmp(c, v[0], v[1]));
                    let r = if l.f.ty(r) == Type::B1 { l.cast(CastOp::Sext, mask, r) } else { r };
                    Ok(if negated { l.ins(Inst::Un(UnOp::Not, r)) } else { r })
                })?;
                if single { self.low(d, r) } else { self.write(d, 0, r) }
            }
            VPTEST => {
                let (a, b) = (self.read(d, 0)?, self.read(d, 1)?);
                let ty = I64.vec(all as u32 / 8);
                let (a, b) = (self.typed(&a, ty)?, self.typed(&b, ty)?);
                let both = self.bin(BinOp::And, a, b);
                let other = self.bin(BinOp::AndNot, b, a);
                let (z, c) = (self.ins(Inst::Reduce(RedOp::Or, both)), self.ins(Inst::Reduce(RedOp::Or, other)));
                self.s.flags = Flags { each: [Flag::Zero(c), Flag::Zero(z), Flag::Const(false), Flag::Const(false), Flag::Const(false)], compared: None, floats: None };
                Ok(())
            }
            VCVTSI2SS | VCVTSI2SD => {
                let p = self.read(d, 2)?;
                let v = self.scalar(&p, d.sz.bytes() as u8)?;
                let ty = if o == VCVTSI2SS { F32 } else { F64 };
                let r = self.cast(CastOp::SiToFp, ty, v);
                self.low(d, vec![(Piece::Val(r), ty.bytes() as u8)])
            }
            VCVTTSS2SI | VCVTTSD2SI => {
                let ty = if o == VCVTTSS2SI { F32 } else { F64 };
                let p = self.read(d, 1)?;
                let v = self.typed(&p, ty)?;
                let r = self.truncated(v, Type::int_of_bytes(d.sz.bytes()));
                self.write(d, 0, vec![(Piece::Val(r), d.sz.bytes() as u8)])
            }
            VCVTTPS2DQ | VCVTTPD2DQ => {
                let p = self.read(d, 1)?;
                let r = self.lanes(vec![p], if o == VCVTTPS2DQ { F32 } else { F64 }, &mut |l, v, t| Ok(l.truncated(v[0], packed(I32, (t.lanes() * 4) as u8))))?;
                self.write(d, 0, r)
            }
            VCVTSS2SD | VCVTSD2SS => {
                let p = self.read(d, 2)?;
                let (from, to, c) = if o == VCVTSS2SD { (F32, F64, CastOp::FpExt) } else { (F64, F32, CastOp::FpTrunc) };
                let v = self.typed(&p, from)?;
                let r = self.cast(c, to, v);
                self.low(d, vec![(Piece::Val(r), to.bytes() as u8)])
            }
            VCVTPS2PD | VCVTPD2PS | VCVTDQ2PS | VCVTDQ2PD | VCVTUDQ2PS | VCVTUDQ2PD | VCVTQQ2PD | VCVTUQQ2PD => {
                let (from, to, c) = match o {
                    VCVTPS2PD => (F32, F64, CastOp::FpExt),
                    VCVTPD2PS => (F64, F32, CastOp::FpTrunc),
                    VCVTDQ2PS => (I32, F32, CastOp::SiToFp),
                    VCVTUDQ2PS => (I32, F32, CastOp::UiToFp),
                    VCVTUDQ2PD => (I32, F64, CastOp::UiToFp),
                    VCVTQQ2PD => (I64, F64, CastOp::SiToFp),
                    VCVTUQQ2PD => (I64, F64, CastOp::UiToFp),
                    _ => (I32, F64, CastOp::SiToFp),
                };
                let p = part(&self.read(d, 1)?, 0, (all as u32 * from.bytes() / to.bytes()).min(all as u32) as u8);
                let r = self.lanes(vec![p], from, &mut |l, v, t| Ok(l.cast(c, packed(to, (t.lanes() * to.bytes()) as u8), v[0])))?;
                self.write(d, 0, r)
            }
            VPMOVSXBW | VPMOVSXBD | VPMOVSXBQ | VPMOVSXWD | VPMOVSXWQ | VPMOVSXDQ | VPMOVZXBW | VPMOVZXBD | VPMOVZXBQ | VPMOVZXWD | VPMOVZXWQ | VPMOVZXDQ => {
                let (from, to) = match o {
                    VPMOVSXBW | VPMOVZXBW => (I8, I16),
                    VPMOVSXBD | VPMOVZXBD => (I8, I32),
                    VPMOVSXBQ | VPMOVZXBQ => (I8, I64),
                    VPMOVSXWD | VPMOVZXWD => (I16, I32),
                    VPMOVSXWQ | VPMOVZXWQ => (I16, I64),
                    _ => (I32, I64),
                };
                let signed = matches!(o, VPMOVSXBW | VPMOVSXBD | VPMOVSXBQ | VPMOVSXWD | VPMOVSXWQ | VPMOVSXDQ);
                let p = part(&self.read(d, 1)?, 0, (all as u32 / to.bytes() * from.bytes()) as u8);
                let c = if signed { CastOp::Sext } else { CastOp::Zext };
                let r = self.lanes(vec![p], from, &mut |l, v, t| Ok(l.cast(c, packed(to, (t.lanes() * to.bytes()) as u8), v[0])))?;
                self.write(d, 0, r)
            }
            VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ | VPCMPGTB | VPCMPGTW | VPCMPGTD | VPCMPGTQ => {
                let ty = match o {
                    VPCMPEQB | VPCMPGTB => I8,
                    VPCMPEQW | VPCMPGTW => I16,
                    VPCMPEQD | VPCMPGTD => I32,
                    _ => I64,
                };
                let equal = matches!(o, VPCMPEQB | VPCMPEQW | VPCMPEQD | VPCMPEQQ);
                if equal && d.arg(1) == d.arg(2) {
                    let ones = vec![(Piece::Const(u64::MAX), 8); all as usize / 8];
                    return self.write(d, 0, ones);
                }
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let r = self.lanes(vec![a, b], ty, &mut |l, v, _| {
                    let r = l.cmp(if equal { Cc::Eq } else { Cc::Sgt }, v[0], v[1]);
                    Ok(if l.f.ty(r) == Type::B1 { l.cast(CastOp::Sext, ty, r) } else { r })
                })?;
                self.write(d, 0, r)
            }
            VPMULUDQ | VPMULDQ => {
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let r = self.lanes(vec![a, b], I64, &mut |l, v, t| {
                    let mut w = vec![];
                    for x in v {
                        w.push(if o == VPMULUDQ {
                            let m = l.splat(t, 0xffff_ffff);
                            l.bin(BinOp::And, *x, m)
                        } else {
                            let k = l.splat(t, 32);
                            let x = l.bin(BinOp::Shl, *x, k);
                            l.bin(BinOp::AShr, x, k)
                        });
                    }
                    Ok(l.bin(BinOp::Mul, w[0], w[1]))
                })?;
                self.write(d, 0, r)
            }
            VPMADDWD | VPMADDUBSW => {
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let (from, to) = if o == VPMADDWD { (I16, I32) } else { (I8, I16) };
                let (one, n) = (from.bytes() as u8, all / to.bytes() as u8);
                let mut half = [Value::NONE; 2];
                for (k, h) in half.iter_mut().enumerate() {
                    let pick = |p: &Parts| joined((0..n).flat_map(|i| part(p, (2 * i + k as u8) * one, one)).collect());
                    let ty = from.vec(n as u32);
                    let (x, y) = (self.typed(&pick(&a), ty)?, self.typed(&pick(&b), ty)?);
                    let x = self.cast(if o == VPMADDWD { CastOp::Sext } else { CastOp::Zext }, to.vec(n as u32), x);
                    let y = self.cast(CastOp::Sext, to.vec(n as u32), y);
                    *h = self.bin(BinOp::Mul, x, y);
                }
                let r = self.bin(if o == VPMADDWD { BinOp::Add } else { BinOp::SAddSat }, half[0], half[1]);
                self.write(d, 0, vec![(Piece::Val(r), all)])
            }
            VPSADBW => {
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let ty = I8.vec(all as u32);
                let (a, b) = (self.typed(&a, ty)?, self.typed(&b, ty)?);
                let (x, y) = (self.bin(BinOp::UMax, a, b), self.bin(BinOp::UMin, a, b));
                let v = self.bin(BinOp::Sub, x, y);
                let mut out = vec![];
                for k in 0..all / 8 {
                    let mut sum = self.int(I64, 0);
                    for i in 0..8 {
                        let e = self.ins(Inst::Extract(v, 8 * k + i));
                        let e = self.cast(CastOp::Zext, I64, e);
                        sum = self.bin(BinOp::Add, sum, e);
                    }
                    out.push((Piece::Val(sum), 8));
                }
                self.write(d, 0, out)
            }
            VPAVGB | VPAVGW => {
                let lane = if o == VPAVGB { I8 } else { I16 };
                let wide = if o == VPAVGB { I16 } else { I32 };
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let r = self.lanes(vec![a, b], lane, &mut |l, v, t| {
                    let to = wide.vec(t.lanes());
                    let (a, b, one) = (l.cast(CastOp::Zext, to, v[0]), l.cast(CastOp::Zext, to, v[1]), l.splat(to, 1));
                    let sum = l.bin(BinOp::Add, a, b);
                    let sum = l.bin(BinOp::Add, sum, one);
                    let half = l.bin(BinOp::LShr, sum, one);
                    Ok(l.cast(CastOp::Trunc, t, half))
                })?;
                self.write(d, 0, r)
            }
            VPACKSSWB | VPACKSSDW | VPACKUSWB | VPACKUSDW => {
                let (from, to) = if matches!(o, VPACKSSWB | VPACKUSWB) { (I16, I8) } else { (I32, I16) };
                let signed = matches!(o, VPACKSSWB | VPACKSSDW);
                let b = to.scalar_bits();
                let (lo, hi) = if signed { ((-1i64 << (b - 1)) as u64, (1u64 << (b - 1)) - 1) } else { (0, (1 << b) - 1) };
                let ty = from.vec(all as u32 / from.bytes());
                let mut halves = vec![];
                for k in [1, 2] {
                    let p = self.read(d, k)?;
                    let v = self.typed(&p, ty)?;
                    let (lo, hi) = (self.splat(ty, lo), self.splat(ty, hi));
                    let v = self.bin(BinOp::SMax, v, lo);
                    let v = self.bin(BinOp::SMin, v, hi);
                    let v = self.cast(CastOp::Trunc, to.vec(ty.lanes()), v);
                    halves.push(vec![(Piece::Val(v), all / 2)]);
                }
                let out = (0..all / 16).flat_map(|k| halves.iter().flat_map(move |h| part(h, 8 * k, 8))).collect();
                self.write(d, 0, joined(out))
            }
            VPMASKMOVD => self.load_some_lanes(d, I32),
            VPMASKMOVQ => self.load_some_lanes(d, I64),
            VMASKMOVPS => self.load_some_lanes(d, F32),
            VMASKMOVPD => self.load_some_lanes(d, F64),
            VBLENDVPS | VBLENDVPD | VPBLENDVB => {
                let ty = match o {
                    VBLENDVPS => I32,
                    VBLENDVPD => I64,
                    _ => I8,
                };
                let (a, b, m) = (self.read(d, 1)?, self.read(d, 2)?, self.read(d, 3)?);
                let r = self.lanes(vec![m, b, a], ty, &mut |l, v, t| {
                    let z = l.splat(t, 0);
                    let c = l.cmp(Cc::Slt, v[0], z);
                    Ok(l.ins(Inst::Select(c, v[1], v[2])))
                })?;
                self.write(d, 0, r)
            }
            VPMOVMSKB | VMOVMSKPS | VMOVMSKPD => {
                let ty = match o {
                    VPMOVMSKB => I8,
                    VMOVMSKPS => I32,
                    _ => I64,
                };
                let p = self.read(d, 1)?;
                let p = self.resolved(p);
                let n = self.defined(&[&p], ty.bytes() as u8);
                let bits = n / ty.bytes() as u8;
                if n < all && bits < 8 {
                    self.mixed |= p.iter().any(|p| p.0 != Piece::Undef);
                    return self.write(d, 0, vec![(Piece::Undef, 4)]);
                }
                let v = self.typed(&p, packed(ty, n))?;
                let r = vec![(Piece::Val(self.ins(Inst::Un(UnOp::MoveMask, v))), 4)];
                let known = if n < all { bits / 8 } else { 4 };
                let mut out = part(&r, 0, known);
                if known < 4 {
                    out.push((Piece::Undef, 4 - known));
                }
                self.write(d, 0, out)
            }
            VPSLLVW | VPSRLVW | VPSRAVW | VPSLLVD | VPSLLVQ | VPSRLVD | VPSRLVQ | VPSRAVD | VPSRAVQ => {
                let ty = match o {
                    VPSLLVW | VPSRLVW | VPSRAVW => I16,
                    VPSLLVQ | VPSRLVQ | VPSRAVQ => I64,
                    _ => I32,
                };
                let (a, c) = (self.read(d, 1)?, self.read(d, 2)?);
                let bits = ty.scalar_bits() as u64;
                let r = self.lanes(vec![a, c], ty, &mut |l, v, t| {
                    if matches!(o, VPSRAVW | VPSRAVD | VPSRAVQ) {
                        let most = l.splat(t, bits - 1);
                        let c = l.bin(BinOp::UMin, v[1], most);
                        return Ok(l.bin(BinOp::AShr, v[0], c));
                    }
                    let r = l.bin(if matches!(o, VPSLLVW | VPSLLVD | VPSLLVQ) { BinOp::Shl } else { BinOp::LShr }, v[0], v[1]);
                    let (n, z) = (l.splat(t, bits), l.splat(t, 0));
                    let fits = l.cmp(Cc::Ult, v[1], n);
                    Ok(l.ins(Inst::Select(fits, r, z)))
                })?;
                self.write(d, 0, r)
            }
            VPSLLW | VPSLLD | VPSLLQ | VPSRLW | VPSRLD | VPSRLQ | VPSRAW | VPSRAD => {
                let ty = match o {
                    VPSLLW | VPSRLW | VPSRAW => I16,
                    VPSLLD | VPSRLD | VPSRAD => I32,
                    _ => I64,
                };
                let op = match o {
                    VPSLLW | VPSLLD | VPSLLQ => BinOp::Shl,
                    VPSRLW | VPSRLD | VPSRLQ => BinOp::LShr,
                    _ => BinOp::AShr,
                };
                let c = self.read(d, 2)?;
                let c = self.scalar(&part(&c, 0, 8), 8)?;
                let bits = ty.scalar_bits() as u64;
                let n = self.int(I64, bits);
                let fits = self.cmp(Cc::Ult, c, n);
                let a = self.read(d, 1)?;
                let r = self.lanes(vec![a], ty, &mut |l, v, t| {
                    let k = if ty == I64 { c } else { l.cast(CastOp::Trunc, ty, c) };
                    let k = if t.is_vector() { l.ins(Inst::Splat(t, k)) } else { k };
                    let r = l.bin(op, v[0], k);
                    let other = if op == BinOp::AShr {
                        let most = l.splat(t, bits - 1);
                        l.bin(BinOp::AShr, v[0], most)
                    } else {
                        l.splat(t, 0)
                    };
                    Ok(l.ins(Inst::Select(fits, r, other)))
                })?;
                self.write(d, 0, r)
            }
            VPSHUFB => {
                let c = self.read(d, 2)?;
                let c = self.resolved(c);
                let known: Option<Vec<u8>> = (0..all)
                    .map(|k| match part(&c, k, 1)[..] {
                        [(Piece::Const(b), _)] => Some(b as u8),
                        [(Piece::Zero, _)] => Some(0),
                        _ => None,
                    })
                    .collect();
                if let Some(m) = known {
                    return self.picked(d, &[1], |k| if m[k as usize] & 128 != 0 { None } else { Some((0, k & 48 | m[k as usize] & 15)) }, 1, all);
                }
                let a = self.read(d, 1)?;
                let ty = I8.vec(all as u32);
                let undefined = |k: u8| part(&c, k, 1)[0].0 == Piece::Undef;
                let filled = joined((0..all).flat_map(|k| if undefined(k) { vec![(Piece::Zero, 1)] } else { part(&c, k, 1) }).collect());
                let (a, filled) = (self.typed(&a, ty)?, self.typed(&filled, ty)?);
                let r = vec![(Piece::Val(self.ins(Inst::ShuffleBytes(a, filled))), all)];
                let r = if (0..all).any(undefined) { joined((0..all).flat_map(|k| if undefined(k) { vec![(Piece::Undef, 1)] } else { part(&r, k, 1) }).collect()) } else { r };
                self.write(d, 0, r)
            }
            VGF2P8AFFINEQB => {
                let by = self.read(d, 2)?;
                let by = self.resolved(by);
                let turned = |k: u8| part(&by, k, 1)[..] == [(Piece::Const(1 << (k % 8)), 1)];
                if d.arg(3) == Arg::I(0) && !(0..all).all(turned) {
                    let one = self.read(d, 1)?;
                    let one = self.resolved(one);
                    if (0..all).all(|k| part(&one, k, 1)[..] == [(Piece::Const(1 << (k % 8)), 1)]) {
                        let rows = joined((0..all).flat_map(|k| part(&by, k ^ 7, 1)).collect());
                        let r = self.lanes(vec![rows], I64, &mut |l, v, ty| {
                            let mut x = v[0];
                            for (by, mask) in [(7, 0x00aa_00aa_00aa_00aa), (14, 0x0000_cccc_0000_cccc), (28, 0xf0f0_f0f0)] {
                                let (n, m) = (l.splat(ty, by), l.splat(ty, mask));
                                let high = l.ins(Inst::Bin(BinOp::LShr, x, n));
                                let both = l.ins(Inst::Bin(BinOp::Xor, x, high));
                                let t = l.ins(Inst::Bin(BinOp::And, both, m));
                                let low = l.ins(Inst::Bin(BinOp::Shl, t, n));
                                let both = l.ins(Inst::Bin(BinOp::Xor, t, low));
                                x = l.ins(Inst::Bin(BinOp::Xor, x, both));
                            }
                            Ok(x)
                        })?;
                        return self.write(d, 0, r);
                    }
                }
                if d.arg(3) != Arg::I(0) || !(0..all).all(turned) {
                    return unsupported(self.describe("a product with a matrix of bits"));
                }
                let a = self.read(d, 1)?;
                let r = self.lanes(vec![a], I8, &mut |l, v, _| Ok(l.ins(Inst::Un(UnOp::Bitrev, v[0]))))?;
                self.write(d, 0, r)
            }
            VAESENC | VAESENCLAST | VAESDEC | VAESDECLAST | VPCLMULQDQ => {
                let o = match (o, d.args().get(3)) {
                    (VAESENC, _) => DigestOp::AesEnc,
                    (VAESENCLAST, _) => DigestOp::AesEncLast,
                    (VAESDEC, _) => DigestOp::AesDec,
                    (VAESDECLAST, _) => DigestOp::AesDecLast,
                    (_, Some((Arg::I(0x00), _))) => DigestOp::ClmulLow,
                    (_, Some((Arg::I(0x11), _))) => DigestOp::ClmulHigh,
                    _ => return unsupported(self.describe("a product of other halves")),
                };
                let ty = if matches!(o, DigestOp::ClmulLow | DigestOp::ClmulHigh) { I64.vec(all as u32 / 8) } else { I8.vec(all as u32) };
                let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                let (a, b) = (self.typed(&a, ty)?, self.typed(&b, ty)?);
                let r = self.ins(Inst::Digest(o, a, b));
                self.write(d, 0, vec![(Piece::Val(r), all)])
            }
            VPMADD52LUQ | VPMADD52HUQ => {
                let ty = I64.vec(all as u32 / 8);
                let mut v = [0, 1, 2].map(|k| self.read(d, k)).into_iter().map(|p| p.and_then(|p| self.typed(&p, ty)));
                let (sum, a, b) = (v.next().unwrap()?, v.next().unwrap()?, v.next().unwrap()?);
                let r = self.ins(Inst::Digest(if o == VPMADD52LUQ { DigestOp::MulLow52 } else { DigestOp::MulHigh52 }, a, b));
                let r = self.bin(BinOp::Add, sum, r);
                self.write(d, 0, vec![(Piece::Val(r), all)])
            }
            VPMOVWB_ST | VPMOVDW_ST | VPMOVQD_ST | VPMOVDB_ST | VPMOVQW_ST | VPMOVQB_ST => {
                let (from, to) = match o {
                    VPMOVWB_ST => (I16, I8),
                    VPMOVDW_ST => (I32, I16),
                    VPMOVQD_ST => (I64, I32),
                    VPMOVDB_ST => (I32, I8),
                    VPMOVQW_ST => (I64, I16),
                    _ => (I64, I8),
                };
                let Arg::R(a) = d.arg(1) else { unreachable!() };
                let a = self.reg_parts(a, all);
                let r = self.lanes(vec![a], from, &mut |l, v, t| Ok(l.cast(CastOp::Trunc, packed(to, (t.lanes() * to.bytes()) as u8), v[0])))?;
                self.write(d, 0, r)
            }
            VPMOVUSWB_ST | VPMOVUSDB_ST | VPMOVUSDW_ST | VPMOVUSQD_ST | VPMOVSWB_ST | VPMOVSDB_ST | VPMOVSDW_ST | VPMOVSQD_ST => {
                let (from, to) = match o {
                    VPMOVUSWB_ST | VPMOVSWB_ST => (I16, I8),
                    VPMOVUSDW_ST | VPMOVSDW_ST => (I32, I16),
                    VPMOVUSQD_ST | VPMOVSQD_ST => (I64, I32),
                    _ => (I32, I8),
                };
                let is_signed = matches!(o, VPMOVSWB_ST | VPMOVSDB_ST | VPMOVSDW_ST | VPMOVSQD_ST);
                let Arg::R(a) = d.arg(1) else { unreachable!() };
                let a = self.reg_parts(a, all);
                let r = self.lanes(vec![a], from, &mut |l, v, t| {
                    let most = (1u64 << (to.bytes() * 8 - is_signed as u32)) - 1;
                    let high = l.splat(t, most);
                    let low = is_signed.then(|| l.splat(t, !most & u64::MAX >> (64 - from.bytes() * 8)));
                    let kept = match low {
                        Some(low) => {
                            let above = l.bin(BinOp::SMax, v[0], low);
                            l.bin(BinOp::SMin, above, high)
                        }
                        None => l.bin(BinOp::UMin, v[0], high),
                    };
                    Ok(l.cast(CastOp::Trunc, packed(to, (t.lanes() * to.bytes()) as u8), kept))
                })?;
                self.write(d, 0, r)
            }
            VPTERNLOGD | VPTERNLOGQ if matches!(d.arg(3), Arg::I(k) if k & 0xff == 0xff) => self.write(d, 0, vec![(Piece::Const(u64::MAX), 8); all as usize / 8]),
            VPTERNLOGD | VPTERNLOGQ => {
                let Arg::I(table) = d.arg(3) else { unreachable!() };
                let Some((inner, outer, order)) = two_steps(table as u8) else { return unsupported(self.describe("a function of three operands")) };
                let p = [self.read(d, 0)?, self.read(d, 1)?, self.read(d, 2)?];
                let [x, y, z] = order.map(|k| p[k].clone());
                let r = self.chunks(x, y, &mut |l, a, b| Ok(l.bin(inner, a, b)))?;
                let r = self.chunks(r, z, &mut |l, a, b| Ok(l.bin(outer, a, b)))?;
                self.write(d, 0, r)
            }
            VPERMB | VPERMW | VPERMD | VPERMPS | VPERMQV | VPERMT2B | VPERMT2W | VPERMT2D | VPERMT2Q => {
                let one = match o {
                    VPERMB | VPERMT2B => 1u8,
                    VPERMW | VPERMT2W => 2,
                    VPERMD | VPERMPS | VPERMT2D => 4,
                    _ => 8,
                };
                let two = matches!(o, VPERMT2B | VPERMT2W | VPERMT2D | VPERMT2Q);
                let c = self.read(d, 1)?;
                let c = self.resolved(c);
                let n = all / one;
                let known: Option<Vec<u8>> = (0..n)
                    .map(|k| match part(&c, one * k, one)[..] {
                        [(Piece::Const(b), _)] => Some(b as u8 & (2 * n - 1)),
                        [(Piece::Zero, _)] => Some(0),
                        _ => None,
                    })
                    .collect();
                let Some(m) = known else { return unsupported(self.describe("a permutation chosen at run time")) };
                if two {
                    return self.picked(d, &[0, 2], |k| Some(((m[k as usize] / n) as usize, m[k as usize] % n)), one, n);
                }
                self.picked(d, &[2], |k| Some((0, m[k as usize] % n)), one, n)
            }
            _ => self.arrange(d, o, all),
        }
    }

    fn truncated(&mut self, v: Value, to: Type) -> Value {
        let ty = self.f.ty(v);
        let one = ty.scalar();
        let bits = to.scalar_bits();
        let top = if one == F32 { (2f32.powi(bits as i32 - 1)).to_bits() as u64 } else { 2f64.powi(bits as i32 - 1).to_bits() };
        let k = self.ins(Inst::Fconst(one, top));
        let k = if ty.is_vector() { self.ins(Inst::Splat(ty, k)) } else { k };
        let r = self.cast(CastOp::FpToSi, to, v);
        let worst = self.splat(to, 1 << (bits - 1));
        let fine = self.ins(Inst::Fcmp(Fcc::Lt, v, k));
        if !ty.is_vector() {
            return self.ins(Inst::Select(fine, r, worst));
        }
        let mask = self.f.ty(fine);
        let fine = if mask == to { fine } else { self.cast(CastOp::Trunc, to, fine) };
        self.ins(Inst::Select(fine, r, worst))
    }

    fn chunks(&mut self, a: Parts, b: Parts, f: &mut dyn FnMut(&mut Self, Value, Value) -> Res<Value>) -> Res<Parts> {
        let (a, b) = (self.resolved(a), self.resolved(b));
        let n = total(&a);
        let mut out = vec![];
        let mut at = 0;
        while at < n {
            let undefined = |k: u8| part(&a, at, k).iter().chain(&part(&b, at, k)).any(|p| p.0 == Piece::Undef);
            let mut k = 1u8 << (n - at).ilog2();
            while k > 1 && (undefined(k) || at % k != 0) {
                k /= 2;
            }
            if undefined(k) {
                out.push((Piece::Undef, k));
            } else {
                let ty = if k < 8 { Type::int_of_bytes(k as u32) } else { packed(I64, k) };
                let (x, y) = (self.typed(&part(&a, at, k), ty)?, self.typed(&part(&b, at, k), ty)?);
                out.push((Piece::Val(f(self, x, y)?), k));
            }
            at += k;
        }
        Ok(out)
    }
    fn bitwise(&mut self, d: &Decoded, op: BinOp) -> Res<()> {
        let n = d.args()[0].1;
        if op == BinOp::Xor && d.arg(1) == d.arg(2) {
            return self.write(d, 0, vec![(Piece::Zero, n)]);
        }
        let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
        let r = self.chunks(a, b, &mut |l, a, b| Ok(l.bin(op, a, b)))?;
        self.write(d, 0, r)
    }

    fn arrange(&mut self, d: &Decoded, o: Vop, all: u8) -> Res<()> {
        let imm = d.args().iter().find_map(|a| if let Arg::I(k) = a.0 { Some(k as u8) } else { None }).unwrap_or(0);
        let two = |k: u8| imm >> (2 * k) & 3;
        match o {
            VMOVDDUP => {
                let p = self.read(d, 1)?;
                let out = (0..all / 8).flat_map(|k| part(&p, 8 * (k & !1), 8)).collect();
                self.write(d, 0, joined(out))
            }
            VMOVSHDUP => self.picked(d, &[1], |k| Some((0, k | 1)), 4, all / 4),
            VMOVSLDUP => self.picked(d, &[1], |k| Some((0, k & !1)), 4, all / 4),
            VMOVLHPS => self.picked(d, &[1, 2], |k| Some((k as usize, 0)), 8, 2),
            VMOVHLPS => self.picked(d, &[1, 2], |k| Some((1 - k as usize, 1)), 8, 2),
            VMOVLPD => self.picked(d, &[1, 2], |k| Some(if k == 0 { (1, 0) } else { (0, 1) }), 8, 2),
            VMOVHPD => self.picked(d, &[1, 2], |k| Some((k as usize, 0)), 8, 2),
            VMOVLPD_ST | VMOVHPD_ST => {
                let Arg::R(r) = d.arg(1) else { unreachable!() };
                let p = part(&self.reg_parts(r, 16), if o == VMOVHPD_ST { 8 } else { 0 }, 8);
                self.write(d, 0, p)
            }
            VPSHUFD | VPERMILPS => self.picked(d, &[1], |k| Some((0, k & !3 | two(k & 3))), 4, all / 4),
            VPSHUFLW => self.picked(d, &[1], |k| Some((0, if k & 4 == 0 { k & !7 | two(k & 3) } else { k })), 2, all / 2),
            VPSHUFHW => self.picked(d, &[1], |k| Some((0, if k & 4 != 0 { k & !3 | two(k & 3) } else { k })), 2, all / 2),
            VPERMILPD => self.picked(d, &[1], |k| Some((0, k & !1 | imm >> k & 1)), 8, all / 8),
            VPERMQ | VPERMPD => self.picked(d, &[1], |k| Some((0, k & !3 | two(k & 3))), 8, all / 8),
            VSHUFPS => self.picked(d, &[1, 2], |k| Some(((k >> 1 & 1) as usize, k & !3 | two(k & 3))), 4, all / 4),
            VSHUFPD => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !1 | imm >> k & 1)), 8, all / 8),
            VBLENDPS | VPBLENDD => self.picked(d, &[1, 2], |k| Some(((imm >> k & 1) as usize, k)), 4, all / 4),
            VBLENDPD => self.picked(d, &[1, 2], |k| Some(((imm >> k & 1) as usize, k)), 8, all / 8),
            VPBLENDW => self.picked(d, &[1, 2], |k| Some(((imm >> (k & 7) & 1) as usize, k)), 2, all / 2),
            VPALIGNR => self.picked(
                d,
                &[1, 2],
                |k| {
                    let at = (k & 15) as u16 + imm as u16;
                    match at {
                        0..16 => Some((1, k & 48 | at as u8)),
                        16..32 => Some((0, k & 48 | (at - 16) as u8)),
                        _ => None,
                    }
                },
                1,
                all,
            ),
            VPERM2F128 | VPERM2I128 => self.picked(d, &[1, 2], |k| if imm >> (4 * k + 3) & 1 != 0 { None } else { Some(((imm >> (4 * k + 1) & 1) as usize, imm >> (4 * k) & 1)) }, 16, 2),
            VUNPCKLPS | VPUNPCKLDQ => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !3 | k >> 1 & 1)), 4, all / 4),
            VUNPCKHPS | VPUNPCKHDQ => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !3 | 2 | k >> 1 & 1)), 4, all / 4),
            VUNPCKLPD | VPUNPCKLQDQ => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !1)), 8, all / 8),
            VUNPCKHPD | VPUNPCKHQDQ => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k | 1)), 8, all / 8),
            VPUNPCKLBW => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !15 | k >> 1 & 7)), 1, all),
            VPUNPCKHBW => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !15 | 8 | k >> 1 & 7)), 1, all),
            VPUNPCKLWD => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !7 | k >> 1 & 3)), 2, all / 2),
            VPUNPCKHWD => self.picked(d, &[1, 2], |k| Some(((k & 1) as usize, k & !7 | 4 | k >> 1 & 3)), 2, all / 2),
            VBROADCASTSS | VPBROADCASTD => self.picked(d, &[1], |_| Some((0, 0)), 4, all / 4),
            VBROADCASTSD | VPBROADCASTQ => self.picked(d, &[1], |_| Some((0, 0)), 8, all / 8),
            VPBROADCASTB => self.picked(d, &[1], |_| Some((0, 0)), 1, all),
            VPBROADCASTW => self.picked(d, &[1], |_| Some((0, 0)), 2, all / 2),
            VPBROADCASTB_GPR => self.picked(d, &[1], |_| Some((0, 0)), 1, all),
            VPBROADCASTW_GPR => self.picked(d, &[1], |_| Some((0, 0)), 2, all / 2),
            VPBROADCASTD_GPR => self.picked(d, &[1], |_| Some((0, 0)), 4, all / 4),
            VPBROADCASTQ_GPR => self.picked(d, &[1], |_| Some((0, 0)), 8, all / 8),
            VALIGND | VALIGNQ => {
                let one = if o == VALIGND { 4 } else { 8 };
                let n = all / one;
                let by = imm % n;
                self.picked(d, &[1, 2], |k| Some(if k + by < n { (1, k + by) } else { (0, k + by - n) }), one, n)
            }
            VSHUFI64X2 | VSHUFI32X4 => {
                let n = all / 16;
                let bits = n.trailing_zeros() as u8;
                self.picked(d, &[1, 2], |k| Some(((k >= n / 2) as usize, imm >> (bits * k) & (n - 1))), 16, n)
            }
            VINSERTI64X4 => self.picked(d, &[1, 2], |k| Some(if k == imm & 1 { (1, 0) } else { (0, k) }), 32, 2),
            VEXTRACTI64X4_ST => self.taken(d, 32, imm & 1),
            VBROADCASTF128 | VBROADCASTI128 => self.picked(d, &[1], |_| Some((0, 0)), 16, all / 16),
            VINSERTF128 | VINSERTI128 => self.picked(d, &[1, 2], |k| Some(if k == imm & (all / 16 - 1) { (1, 0) } else { (0, k) }), 16, all / 16),
            VEXTRACTF128_ST | VEXTRACTI128_ST => self.taken(d, 16, imm & (all / 16 - 1)),
            VPEXTRB_ST => self.taken(d, 1, imm & 15),
            VPEXTRW_ST => self.taken(d, 2, imm & 7),
            VPEXTRD_ST | VEXTRACTPS_ST => self.taken(d, 4, imm & 3),
            VPEXTRQ_ST => self.taken(d, 8, imm & 1),
            VPINSRB => self.picked(d, &[1, 2], |k| Some(if k == imm & 15 { (1, 0) } else { (0, k) }), 1, 16),
            VPINSRW => self.picked(d, &[1, 2], |k| Some(if k == imm & 7 { (1, 0) } else { (0, k) }), 2, 8),
            VPINSRD => self.picked(d, &[1, 2], |k| Some(if k == imm & 3 { (1, 0) } else { (0, k) }), 4, 4),
            VPINSRQ => self.picked(d, &[1, 2], |k| Some(if k == imm & 1 { (1, 0) } else { (0, k) }), 8, 2),
            VINSERTPS => {
                let from = if matches!(d.arg(2), Arg::M(_)) { 0 } else { imm >> 6 };
                let Arg::R(a) = d.arg(1) else { unreachable!() };
                let a = self.reg_parts(a, 16);
                let b = match d.arg(2) {
                    Arg::R(r) => self.reg_parts(r, 16),
                    _ => self.read(d, 2)?,
                };
                let out = (0..4).flat_map(|k| if imm >> k & 1 != 0 { vec![(Piece::Zero, 4)] } else if k == imm >> 4 & 3 { part(&b, 4 * from, 4) } else { part(&a, 4 * k, 4) }).collect();
                self.write(d, 0, joined(out))
            }
            _ => unsupported(self.describe("an instruction that is not modelled")),
        }
    }
    fn taken(&mut self, d: &Decoded, n: u8, k: u8) -> Res<()> {
        let p = self.read(d, 1)?;
        let mut p = part(&p, n * k, n);
        if n < 4 && matches!(d.arg(0), Arg::R(_)) {
            p.push((Piece::Zero, 4 - n));
        }
        self.write(d, 0, p)
    }

    pub fn vector_shift(&mut self, d: &Decoded, o: VShift) -> Res<()> {
        let all = 16u8 << d.l as u8;
        let Arg::I(k) = d.arg(2) else { unreachable!() };
        let k = k as u64;
        let by = k.min(16) as u8;
        let Some((op, ty)) = shifted(o) else {
            return match o {
                VShift::BytesRight => self.picked(d, &[1], |i| if (i & 15) + by < 16 { Some((0, i + by)) } else { None }, 1, all),
                _ => self.picked(d, &[1], |i| if i & 15 >= by { Some((0, i - by)) } else { None }, 1, all),
            };
        };
        let bits = ty.scalar_bits() as u64;
        let k = if op == BinOp::Rotl { k % bits } else { k };
        if k >= bits && op != BinOp::AShr {
            return self.write(d, 0, vec![(Piece::Zero, all)]);
        }
        let a = self.read(d, 1)?;
        let r = self.lanes(vec![a], ty, &mut |l, v, t| {
            let c = l.splat(t, k.min(bits - 1));
            Ok(l.bin(op, v[0], c))
        })?;
        self.write(d, 0, r)
    }
}
