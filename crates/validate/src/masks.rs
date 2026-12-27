use crate::lift::{Ea, Lifter, Res, unsupported};
use crate::state::*;
use dream_ir::*;
use dream_x64::abi::Reg;
use dream_x64::decode::{Arg, Decoded, Op};
use dream_x64::{Masking, Vop, vop::*};
use std::cmp::Ordering;

fn lane(o: Vop) -> Option<Type> {
    if matches!(o, VPUNPCKLDQ | VPUNPCKHDQ | VCVTPS2DQ | VCVTTPS2DQ | VCVTTPD2DQ | VCVTPD2DQ) {
        return Some(Type::I32);
    }
    let n = o.name()?;
    let n = n.trim_end_matches("_ST").trim_end_matches("_K").trim_end_matches("_GPR");
    Some(match n {
        "VMOVUPS" | "VMOVDQU" | "VPAND" | "VPOR" | "VPXOR" | "VPANDN" => Type::I32,
        "VMOVUPD" | "VMOVDQU64" | "VPERMQV" => Type::I64,
        "VMOVDQU16" => Type::I16,
        "VMOVDQU8" | "VPALIGNR" => Type::I8,
        n if n.starts_with("VP") || n.starts_with("VALIGN") => match n.as_bytes()[n.len() - 1] {
            b'B' => Type::I8,
            b'W' => Type::I16,
            b'D' => Type::I32,
            b'Q' => Type::I64,
            _ => return None,
        },
        n if n.ends_with("PS") || n == "VBROADCASTSS" => Type::I32,
        n if n.ends_with("PD") || n == "VBROADCASTSD" => Type::I64,
        _ => return None,
    })
}

fn compared(o: Vop) -> Option<(Type, bool)> {
    Some(match o {
        VPCMPB_K => (Type::I8, true),
        VPCMPW_K => (Type::I16, true),
        VPCMPD_K => (Type::I32, true),
        VPCMPQ_K => (Type::I64, true),
        VPCMPUB_K => (Type::I8, false),
        VPCMPUW_K => (Type::I16, false),
        VPCMPUD_K => (Type::I32, false),
        VPCMPUQ_K => (Type::I64, false),
        _ => return None,
    })
}
fn tested(o: Vop) -> Option<(Type, Cc)> {
    Some(match o {
        VPTESTMB => (Type::I8, Cc::Ne),
        VPTESTMW => (Type::I16, Cc::Ne),
        VPTESTMD => (Type::I32, Cc::Ne),
        VPTESTMQ => (Type::I64, Cc::Ne),
        VPTESTNMB => (Type::I8, Cc::Eq),
        VPTESTNMW => (Type::I16, Cc::Eq),
        VPTESTNMD => (Type::I32, Cc::Eq),
        VPTESTNMQ => (Type::I64, Cc::Eq),
        _ => return None,
    })
}
fn ones(n: u32) -> u64 {
    u64::MAX >> (64 - n)
}
fn bytes_for(lanes: u32) -> u8 {
    lanes.div_ceil(8) as u8
}

impl Lifter<'_> {
    pub fn uses_masks(&self, d: &Decoded) -> bool {
        d.how != Masking::NONE || d.args().iter().any(|(a, _)| matches!(a, Arg::R(r) if r.is_mask()))
    }

    fn mask_type(lanes: u32) -> Type {
        Type::I8.vec(lanes)
    }
    pub fn pattern(&mut self, ty: Type, f: impl Fn(u32) -> u8) -> Value {
        let c = self.f.consts.push((0..ty.bytes()).map(f).collect::<Vec<u8>>().into());
        self.ins(Inst::Vconst(ty, c))
    }
    fn known_mask(&mut self, k: Reg, lanes: u32) -> Option<u64> {
        let p = self.reg_parts(k, bytes_for(lanes));
        let p = self.resolved(p);
        let mut bits = 0u64;
        let mut at = 0;
        for (p, n) in p {
            match p {
                Piece::Const(c) => bits |= c << (8 * at),
                Piece::Zero => {}
                _ => return None,
            }
            at += n as u32;
        }
        Some(bits & ones(lanes))
    }
    fn mask_value(&mut self, k: Reg, lanes: u32) -> Res<Value> {
        let ty = Self::mask_type(lanes);
        if let Some(c) = self.known_mask(k, lanes) {
            return Ok(self.pattern(ty, |i| if c >> i & 1 != 0 { 0xff } else { 0 }));
        }
        let p = self.reg_parts(k, 8);
        let p = self.resolved(p);
        if let (Piece::Val(v) | Piece::Slice(v, 0), n) = p[0]
            && let Some(&m) = self.lanes_of.get(&v)
        {
            let own = self.f.ty(m).lanes();
            let rest = lanes <= 8 * n as u32 || p[1..].iter().all(|p| p.0 == Piece::Zero);
            if own == lanes && own <= 8 * n as u32 {
                return Ok(m);
            }
            if rest && own <= 8 * n as u32 {
                let zero = self.pattern(Self::mask_type(own), |_| 0);
                let picks: Vec<u8> = (0..lanes).map(|i| i.min(own) as u8).collect();
                let c = self.f.consts.push(picks.into());
                return Ok(self.ins(Inst::Shuffle(m, zero, c)));
            }
        }
        let n = bytes_for(lanes);
        let bits = self.scalar(&part(&p, 0, n), n)?;
        let spread = if n == 1 {
            self.ins(Inst::Splat(ty, bits))
        } else {
            let from = Type::I8.vec(n as u32);
            let x = self.as_ty(bits, from);
            let c = self.f.consts.push((0..lanes).map(|i| (i / 8) as u8).collect::<Vec<u8>>().into());
            self.ins(Inst::Shuffle(x, x, c))
        };
        let each = self.pattern(ty, |i| 1 << (i % 8));
        let x = self.bin(BinOp::And, spread, each);
        Ok(self.cmp(Cc::Eq, x, each))
    }
    fn set_mask(&mut self, k: Reg, m: Value) {
        let bits = self.ins(Inst::Un(UnOp::MoveMask, m));
        self.lanes_of.insert(bits, m);
        let n = self.f.ty(bits).bytes() as u8;
        self.write_mask(k, vec![(Piece::Val(bits), n)]);
    }
    pub fn write_mask(&mut self, k: Reg, mut parts: Parts) {
        let n: u8 = parts.iter().map(|p| p.1).sum();
        self.written.add(k);
        if n < 8 {
            parts.push((Piece::Zero, 8 - n));
        }
        self.s.masks[k.enc() as usize] = joined(parts);
    }

    fn fits(&mut self, m: Value, ty: Type) -> Value {
        let to = Type::int_of_bytes(ty.bytes()).vec(self.f.ty(m).lanes());
        match self.f.ty(m).bytes().cmp(&to.bytes()) {
            Ordering::Equal => m,
            Ordering::Less => self.cast(CastOp::Sext, to, m),
            Ordering::Greater => self.cast(CastOp::Trunc, to, m),
        }
    }
    fn chosen(&mut self, k: Reg, ty: Type, new: Parts, old: Option<Parts>) -> Res<Parts> {
        let one = ty.bytes() as u8;
        let whole: u8 = new.iter().map(|p| p.1).sum();
        let lanes = (whole / one) as u32;
        let old = old.unwrap_or_else(|| vec![(Piece::Zero, whole)]);
        if let Some(bits) = self.known_mask(k, lanes) {
            let out = (0..lanes as u8).flat_map(|i| part(if bits >> i & 1 != 0 { &new } else { &old }, i * one, one)).collect();
            return Ok(joined(out));
        }
        self.lanes(vec![new, old], ty, &mut |l, v, t| {
            let m = l.mask_value(k, lanes)?;
            let n = t.lanes();
            if n < 2 {
                return unsupported(l.describe("one lane under a mask"));
            }
            let m = if n == lanes {
                m
            } else {
                let c = l.f.consts.push((0..n as u8).collect::<Vec<u8>>().into());
                l.ins(Inst::Shuffle(m, m, c))
            };
            let m = l.fits(m, ty);
            Ok(l.ins(Inst::Select(m, v[0], v[1])))
        })
    }

    fn address(&mut self, ea: Ea) -> Res<(Value, i32)> {
        match ea {
            Ea::At(p, o) => Ok((p, o)),
            Ea::Cell(f) if self.in_slot(f) => Ok((self.slot_address(f)?, 0)),
            _ => unsupported(self.describe("a cell of the frame under a mask")),
        }
    }
    pub fn load_some_lanes(&mut self, d: &Decoded, ty: Type) -> Res<()> {
        let Arg::M(m) = d.arg(2) else { return unsupported(self.describe("a load of some lanes")) };
        let whole = d.args()[0].1;
        let lanes = whole as u32 / ty.bytes();
        let (ty, each) = (ty.vec(lanes), Type::int_of_bytes(ty.bytes()).vec(lanes));
        let ea = self.ea(d, m)?;
        let (p, o) = self.address(ea)?;
        let asked = self.read(d, 1)?;
        let asked = self.typed(&asked, each)?;
        let zero = self.pattern(each, |_| 0);
        let mask = self.cmp(Cc::Slt, asked, zero);
        let v = self.ins(Inst::MaskLoad(ty, mask, p, o, Mem::align(1).with(Mem::AHEAD)));
        self.write(d, 0, vec![(Piece::Val(v), whole)])
    }
    pub fn under_mask(&mut self, d: &Decoded) -> Res<()> {
        if d.args().iter().any(|(a, _)| matches!(a, Arg::R(r) if r.is_mask())) {
            let Op::Vec(o) = d.op else { return unsupported(self.describe("a mask")) };
            return self.mask_op(d, o);
        }
        let k = Reg::k(d.how.k);
        let mut plain = *d;
        plain.how = Masking::NONE;
        let ty = match d.op {
            Op::Vec(o) => lane(o),
            Op::VecShift(o) => crate::vector::shifted(o).map(|s| s.1),
            _ => None,
        };
        let Some(ty) = ty else { return unsupported(self.describe("an instruction under a mask")) };
        match (d.arg(0), d.op) {
            (Arg::M(m), Op::Vec(VMOVUPS_ST | VMOVDQU8_ST | VMOVDQU16_ST | VMOVDQU_ST | VMOVDQU64_ST)) => {
                let whole = d.args()[0].1;
                let ea = self.ea(d, m)?;
                let (p, o) = self.address(ea)?;
                let v = self.read(d, 1)?;
                let lanes = whole as u32 / ty.bytes();
                let v = self.typed(&v, ty.vec(lanes))?;
                let m = self.mask_value(k, lanes)?;
                let m = self.fits(m, ty);
                self.ins2(Inst::MaskStore(v, m, p, o, Mem::align(1)));
                Ok(())
            }
            (Arg::R(r), op) if r.is_vec() => {
                let whole = d.args()[0].1;
                let old = (!d.how.zero).then(|| self.reg_parts(r, whole));
                if let (Op::Vec(VMOVUPS | VMOVDQU8 | VMOVDQU16 | VMOVDQU | VMOVDQU64), Arg::M(m)) = (op, d.arg(1))
                    && let ea @ (Ea::At(..) | Ea::Cell(_)) = self.ea(d, m)?
                {
                    let lanes = whole as u32 / ty.bytes();
                    let (p, o) = self.address(ea)?;
                    let mask = self.mask_value(k, lanes)?;
                    let mask = self.fits(mask, ty);
                    let v = self.ins(Inst::MaskLoad(ty.vec(lanes), mask, p, o, Mem::align(1).with(Mem::AHEAD)));
                    let v = vec![(Piece::Val(v), whole)];
                    let v = if d.how.zero { v } else { self.chosen(k, ty, v, old)? };
                    self.write_vec(r, v);
                    return Ok(());
                }
                if let Op::Vec(VPBLENDMB | VPBLENDMW | VPBLENDMD | VPBLENDMQ) = op {
                    let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
                    let v = self.chosen(k, ty, b, (!d.how.zero).then_some(a))?;
                    self.write_vec(r, v);
                    return Ok(());
                }
                if let (Op::Vec(VPCOMPRESSD_ST | VPCOMPRESSQ_ST), true) = (op, d.how.zero) {
                    let wide = ty.vec(whole as u32 / ty.bytes());
                    let from = self.read(d, 1)?;
                    let from = self.typed(&from, wide)?;
                    let mask = self.mask_value(k, wide.lanes())?;
                    let mask = self.fits(mask, ty);
                    let none = self.pattern(wide, |_| 0);
                    let mask = self.cmp(Cc::Ne, mask, none);
                    let v = self.ins(Inst::Digest(DigestOp::PackLanes, from, mask));
                    self.write_vec(r, vec![(Piece::Val(v), whole)]);
                    return Ok(());
                }
                self.step(&plain)?;
                let new = self.reg_parts(r, whole);
                let v = self.chosen(k, ty, new, old)?;
                self.write_vec(r, v);
                Ok(())
            }
            _ => unsupported(self.describe("an instruction under a mask")),
        }
    }

    fn mask_op(&mut self, d: &Decoded, o: Vop) -> Res<()> {
        let within = (d.how.k != 0).then(|| Reg::k(d.how.k));
        if let Some((ty, signed)) = compared(o) {
            let Arg::I(imm) = d.arg(3) else { unreachable!() };
            let c = match (imm & 7, signed) {
                (0, _) => Cc::Eq,
                (1, true) => Cc::Slt,
                (1, false) => Cc::Ult,
                (2, true) => Cc::Sle,
                (2, false) => Cc::Ule,
                (4, _) => Cc::Ne,
                (5, true) => Cc::Sge,
                (5, false) => Cc::Uge,
                (6, true) => Cc::Sgt,
                (6, false) => Cc::Ugt,
                _ => return unsupported(self.describe("a comparison that is always the same")),
            };
            return self.compares(d, ty, within, &mut |l, v, _| Ok(l.cmp(c, v[0], v[1])));
        }
        if let Some((ty, c)) = tested(o) {
            return self.compares(d, ty, within, &mut |l, v, t| {
                let x = if v[0] == v[1] { v[0] } else { l.bin(BinOp::And, v[0], v[1]) };
                let zero = l.pattern(t, |_| 0);
                Ok(l.cmp(c, x, zero))
            });
        }
        let n = match o.name().unwrap().trim_end_matches("_TO_GPR").trim_end_matches("_GPR").trim_end_matches("_ST").bytes().last().unwrap() {
            b'B' => 8u32,
            b'W' => 16,
            b'D' => 32,
            _ => 64,
        };
        let bytes = (n / 8) as u8;
        match o {
            VCMPPS_K | VCMPPD_K => {
                let Arg::I(imm) = d.arg(3) else { unreachable!() };
                let Some((c, negated)) = crate::vector::predicate(imm) else { return unsupported(self.describe("a comparison")) };
                let ty = if o == VCMPPS_K { Type::F32 } else { Type::F64 };
                self.compares(d, ty, within, &mut |l, v, _| {
                    let r = l.ins(Inst::Fcmp(c, v[0], v[1]));
                    Ok(if negated { l.ins(Inst::Un(UnOp::Not, r)) } else { r })
                })
            }
            VPMOVB2M | VPMOVW2M | VPMOVD2M | VPMOVQ2M => {
                let ty = match o {
                    VPMOVB2M => Type::I8,
                    VPMOVW2M => Type::I16,
                    VPMOVD2M => Type::I32,
                    _ => Type::I64,
                };
                let Arg::R(k) = d.arg(0) else { unreachable!() };
                let a = self.read(d, 1)?;
                self.lanes_to_mask(k, vec![a], ty, None, &mut |l, v, t| {
                    let zero = l.pattern(t, |_| 0);
                    Ok(l.cmp(Cc::Slt, v[0], zero))
                })
            }
            VPMOVM2B | VPMOVM2W | VPMOVM2D | VPMOVM2Q => {
                let ty = lane(o).unwrap();
                let (Arg::R(r), Arg::R(k)) = (d.arg(0), d.arg(1)) else { unreachable!() };
                let whole = d.args()[0].1;
                let m = self.mask_value(k, whole as u32 / ty.bytes())?;
                let v = self.fits(m, ty);
                self.write_vec(r, vec![(Piece::Val(v), whole)]);
                Ok(())
            }
            KMOVB | KMOVW | KMOVD | KMOVQ | KMOVB_GPR | KMOVW_GPR | KMOVD_GPR | KMOVQ_GPR => {
                let Arg::R(k) = d.arg(0) else { unreachable!() };
                let p = self.read(d, 1)?;
                self.write_mask(k, part(&p, 0, bytes));
                Ok(())
            }
            KMOVB_ST | KMOVW_ST | KMOVD_ST | KMOVQ_ST => {
                let Arg::R(k) = d.arg(1) else { unreachable!() };
                let p = self.reg_parts(k, bytes);
                self.write(d, 0, p)
            }
            KMOVB_TO_GPR | KMOVW_TO_GPR | KMOVD_TO_GPR | KMOVQ_TO_GPR => {
                let Arg::R(k) = d.arg(1) else { unreachable!() };
                let mut p = self.reg_parts(k, bytes);
                if bytes < 4 {
                    p.push((Piece::Zero, 4 - bytes));
                }
                self.write(d, 0, p)
            }
            KNOTB | KNOTW | KNOTD | KNOTQ => {
                let (Arg::R(r), Arg::R(k)) = (d.arg(0), d.arg(1)) else { unreachable!() };
                if let Some(c) = self.known_mask(k, n) {
                    self.write_mask(r, part(&[(Piece::Const(!c), 8)], 0, bytes));
                    return Ok(());
                }
                let m = self.mask_value(k, n)?;
                let m = self.ins(Inst::Un(UnOp::Not, m));
                self.set_mask(r, m);
                Ok(())
            }
            KANDB | KANDW | KANDD | KANDQ | KANDNB | KANDNW | KANDND | KANDNQ | KORB | KORW | KORD | KORQ | KXORB | KXORW | KXORD | KXORQ | KXNORB | KXNORW | KXNORD | KXNORQ => {
                let (Arg::R(r), Arg::R(a), Arg::R(b)) = (d.arg(0), d.arg(1), d.arg(2)) else { unreachable!() };
                let name = o.name().unwrap();
                let (op, inverted) = match &name[..name.len() - 1] {
                    "KAND" => (BinOp::And, false),
                    "KANDN" => (BinOp::AndNot, false),
                    "KOR" => (BinOp::Or, false),
                    "KXOR" => (BinOp::Xor, false),
                    _ => (BinOp::Xor, true),
                };
                if a == b && op == BinOp::Xor {
                    self.write_mask(r, part(&[(Piece::Const(if inverted { u64::MAX } else { 0 }), 8)], 0, bytes));
                    return Ok(());
                }
                let (a, b) = if op == BinOp::AndNot { (b, a) } else { (a, b) };
                let lanes = self.own_lanes(a, b, op, inverted).unwrap_or(n);
                let (x, y) = (self.mask_value(a, lanes)?, self.mask_value(b, lanes)?);
                let m = self.bin(op, x, y);
                let m = if inverted { self.ins(Inst::Un(UnOp::Not, m)) } else { m };
                self.set_mask(r, m);
                Ok(())
            }
            KSHIFTRB | KSHIFTRW | KSHIFTRD | KSHIFTRQ | KSHIFTLB | KSHIFTLW | KSHIFTLD | KSHIFTLQ => {
                let (Arg::R(r), Arg::R(k), Arg::I(by)) = (d.arg(0), d.arg(1), d.arg(2)) else { unreachable!() };
                let (m, by) = (self.mask_value(k, n)?, by as u8 as u32);
                let zero = self.pattern(self.f.ty(m), |_| 0);
                let left = o.name().unwrap().starts_with("KSHIFTL");
                let pick = |i: u32| if left { i.checked_sub(by) } else { Some(i + by).filter(|i| *i < n) };
                let c = self.f.consts.push((0..n).map(|i| pick(i).unwrap_or(n) as u8).collect::<Vec<u8>>().into());
                let m = self.ins(Inst::Shuffle(m, zero, c));
                self.set_mask(r, m);
                Ok(())
            }
            KUNPCKBW | KUNPCKWD | KUNPCKDQ => {
                let (Arg::R(r), Arg::R(high), Arg::R(low)) = (d.arg(0), d.arg(1), d.arg(2)) else { unreachable!() };
                let (x, y) = (self.mask_value(low, n / 2)?, self.mask_value(high, n / 2)?);
                let each = [x, y].map(|m| self.f.ty(m).scalar_bytes()).into_iter().fold(64 / n, u32::min);
                let to = Type::int_of_bytes(each).vec(n / 2);
                let [x, y] = [x, y].map(|m| self.fits(m, to.scalar()));
                let c = self.f.consts.push((0..n as u8).collect::<Vec<u8>>().into());
                let m = self.ins(Inst::Shuffle(x, y, c));
                self.set_mask(r, m);
                Ok(())
            }
            KORTESTB | KORTESTW | KORTESTD | KORTESTQ => {
                let (Arg::R(a), Arg::R(b)) = (d.arg(0), d.arg(1)) else { unreachable!() };
                let (p, q) = (self.reg_parts(a, bytes), self.reg_parts(b, bytes));
                let x = self.scalar(&p, bytes)?;
                let x = if a == b {
                    x
                } else {
                    let y = self.scalar(&q, bytes)?;
                    self.bin(BinOp::Or, x, y)
                };
                let inverse = self.ins(Inst::Un(UnOp::Not, x));
                self.s.flags = Flags { each: [Flag::Zero(inverse), Flag::Zero(x), Flag::Const(false), Flag::Const(false), Flag::Const(false)], compared: None, floats: None };
                Ok(())
            }
            _ => unsupported(self.describe("an operation on masks that is not modelled")),
        }
    }
    fn own_lanes(&mut self, a: Reg, b: Reg, op: BinOp, inverted: bool) -> Option<u32> {
        let mut of = |k: Reg| {
            let p = self.reg_parts(k, 8);
            let p = self.resolved(p);
            match p[0] {
                (Piece::Val(v) | Piece::Slice(v, 0), n) if p[1..].iter().all(|p| p.0 == Piece::Zero) => {
                    let m = *self.lanes_of.get(&v)?;
                    let lanes = self.f.ty(m).lanes();
                    (lanes <= 8 * n as u32).then_some(lanes)
                }
                _ => None,
            }
        };
        let (x, y) = (of(a), of(b));
        match (x, y) {
            _ if inverted => None,
            (Some(x), Some(y)) => Some(x.max(y)),
            (Some(x), None) | (None, Some(x)) if op == BinOp::And => Some(x),
            (Some(x), None) if op == BinOp::AndNot => Some(x),
            _ => None,
        }
    }

    fn compares(&mut self, d: &Decoded, ty: Type, within: Option<Reg>, f: &mut dyn FnMut(&mut Self, &[Value], Type) -> Res<Value>) -> Res<()> {
        let Arg::R(k) = d.arg(0) else { unreachable!() };
        let (a, b) = (self.read(d, 1)?, self.read(d, 2)?);
        self.lanes_to_mask(k, vec![a, b], ty, within, f)
    }
    fn lanes_to_mask(&mut self, k: Reg, sources: Vec<Parts>, ty: Type, within: Option<Reg>, f: &mut dyn FnMut(&mut Self, &[Value], Type) -> Res<Value>) -> Res<()> {
        let sources: Vec<Parts> = sources.into_iter().map(|p| self.resolved(p)).collect();
        let whole: u8 = sources[0].iter().map(|p| p.1).sum();
        let all = whole as u32 / ty.bytes();
        let good = self.defined(&sources.iter().collect::<Vec<_>>(), ty.bytes() as u8) as u32 / ty.bytes();
        let limit = match within {
            Some(w) => self.known_mask(w, all),
            None => Some(ones(all)),
        };
        let lanes = if good == all {
            all
        } else if good >= 2 && limit.is_some_and(|l| l & !ones(good) == 0) {
            good
        } else {
            return unsupported(self.describe("a comparison of undefined lanes"));
        };
        let t = ty.vec(lanes);
        let mut v = vec![];
        for s in &sources {
            v.push(self.typed(s, t)?);
        }
        let r = f(self, &v, t)?;
        let to = Self::mask_type(lanes);
        let r = if self.f.ty(r) == to { r } else { self.cast(CastOp::Trunc, to, r) };
        let r = match within {
            Some(_) if limit.is_some_and(|l| l & ones(lanes) == ones(lanes)) => r,
            Some(w) => {
                let w = self.mask_value(w, lanes)?;
                self.bin(BinOp::And, r, w)
            }
            None => r,
        };
        self.set_mask(k, r);
        Ok(())
    }
}
