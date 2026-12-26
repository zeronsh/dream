use crate::analyze::*;
use super::float::pick;
use crate::machine::*;
use crate::x64::*;
use dream_ir::*;
use dream_x64::*;
use dream_x64::Mem;

const X0: Reg = V14;
const X1: Reg = V15;

fn by_size(sz: Sz, ops: [Option<Vop>; 4]) -> Option<Vop> {
    ops[sz as usize]
}
fn min_max(op: BinOp, sz: Sz) -> Option<Vop> {
    use vop::*;
    match op {
        BinOp::SMin => by_size(sz, [Some(VPMINSB), Some(VPMINSW), Some(VPMINSD), None]),
        BinOp::SMax => by_size(sz, [Some(VPMAXSB), Some(VPMAXSW), Some(VPMAXSD), None]),
        BinOp::UMin => by_size(sz, [Some(VPMINUB), Some(VPMINUW), Some(VPMINUD), None]),
        BinOp::UMax => by_size(sz, [Some(VPMAXUB), Some(VPMAXUW), Some(VPMAXUD), None]),
        _ => None,
    }
}
fn simple_bin(op: BinOp, ty: Type) -> Option<Vop> {
    use vop::*;
    let sz = Sz::of(ty.scalar());
    let dbl = ty.scalar() == Type::F64;
    if ty.scalar() == Type::B1 {
        return match op {
            BinOp::And | BinOp::Mul | BinOp::UMin | BinOp::SMax => Some(VPAND),
            BinOp::Or | BinOp::UMax | BinOp::SMin => Some(VPOR),
            BinOp::Xor | BinOp::Add | BinOp::Sub => Some(VPXOR),
            _ => None,
        };
    }
    match op {
        BinOp::Add => by_size(sz, [Some(VPADDB), Some(VPADDW), Some(VPADDD), Some(VPADDQ)]),
        BinOp::Sub => by_size(sz, [Some(VPSUBB), Some(VPSUBW), Some(VPSUBD), Some(VPSUBQ)]),
        BinOp::Mul => by_size(sz, [None, Some(VPMULLW), Some(VPMULLD), None]),
        BinOp::And => Some(VPAND),
        BinOp::Or => Some(VPOR),
        BinOp::Xor => Some(VPXOR),
        BinOp::SMulHi => by_size(sz, [None, Some(VPMULHW), None, None]),
        BinOp::UMulHi => by_size(sz, [None, Some(VPMULHUW), None, None]),
        BinOp::SAddSat => by_size(sz, [Some(VPADDSB), Some(VPADDSW), None, None]),
        BinOp::SSubSat => by_size(sz, [Some(VPSUBSB), Some(VPSUBSW), None, None]),
        BinOp::UAddSat => by_size(sz, [Some(VPADDUSB), Some(VPADDUSW), None, None]),
        BinOp::USubSat => by_size(sz, [Some(VPSUBUSB), Some(VPSUBUSW), None, None]),
        BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax => min_max(op, sz),
        BinOp::FAdd => Some(pick(dbl, VADDPS, VADDPD)),
        BinOp::FSub => Some(pick(dbl, VSUBPS, VSUBPD)),
        BinOp::FMul => Some(pick(dbl, VMULPS, VMULPD)),
        BinOp::FDiv => Some(pick(dbl, VDIVPS, VDIVPD)),
        BinOp::FMin => Some(pick(dbl, VMINPS, VMINPD)),
        BinOp::FMax => Some(pick(dbl, VMAXPS, VMAXPD)),
        _ => None,
    }
}
fn equal_op(sz: Sz) -> Vop {
    [vop::VPCMPEQB, vop::VPCMPEQW, vop::VPCMPEQD, vop::VPCMPEQQ][sz as usize]
}
fn greater_op(sz: Sz) -> Vop {
    [vop::VPCMPGTB, vop::VPCMPGTW, vop::VPCMPGTD, vop::VPCMPGTQ][sz as usize]
}

impl Vectors for Compiler64<'_> {
    fn vec_cmp(&mut self, v: Value, cc: Cc, a: Value, b: Value) {
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let l = L::of(ty);
        let sz = Sz::of(ty.scalar());
        let mut x = self.reg(a);
        let mut y = self.reg(b);
        self.release(a);
        self.release(b);
        let mut cc = cc;
        if matches!(cc, Cc::Slt | Cc::Ult | Cc::Sge | Cc::Uge) {
            std::mem::swap(&mut x, &mut y);
            cc = cc.swap();
        }
        if ty.scalar() == Type::B1 {
            let zero = self.splat_mem(0, Sz::B, l);
            let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
            self.a.v3(vop::VPCMPGTB, l, X0, x, zero);
            self.a.v3(vop::VPCMPGTB, l, X1, y, zero);
            (x, y) = if signed { (X0, X1) } else { (X1, X0) };
            cc = match cc {
                Cc::Ugt => Cc::Sgt,
                Cc::Ule => Cc::Sle,
                c => c,
            };
        }
        let invert = match cc {
            Cc::Eq | Cc::Ne => {
                self.a.v3(equal_op(sz), l, X0, x, y);
                cc == Cc::Ne
            }
            Cc::Sgt | Cc::Sle => {
                self.a.v3(greater_op(sz), l, X0, x, y);
                cc == Cc::Sle
            }
            _ if sz == Sz::Q => {
                self.wide_greater(l, x, y, true);
                cc == Cc::Ule
            }
            _ => {
                let m = min_max(BinOp::UMin, sz).unwrap();
                self.a.v3(m, l, X0, x, y);
                self.a.v3(equal_op(sz), l, X0, X0, x);
                cc == Cc::Ugt
            }
        };
        let d = self.result(v);
        if invert {
            self.a.v3(vop::VPCMPEQD, l, X1, X1, X1);
            self.a.v3(vop::VPXOR, l, d, X0, X1);
        } else {
            self.a.vmov(l, d, X0);
        }
    }
    fn vec_fcmp(&mut self, v: Value, cc: Fcc, a: Value, b: Value) {
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let l = L::of(ty);
        let y = self.full_operand(b);
        let x = self.reg(a);
        self.release(a);
        self.release(b);
        let d = self.result(v);
        self.a.v3i(pick(ty.scalar() == Type::F64, vop::VCMPPS, vop::VCMPPD), l, d, x, y, fcc_imm(cc));
    }
    fn splat(&mut self, v: Value, ty: Type, a: Value) {
        self.check_width(ty);
        let l = L::of(ty);
        let sz = Sz::of(ty.scalar());
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        let op = [vop::VPBROADCASTB, vop::VPBROADCASTW, vop::VPBROADCASTD, vop::VPBROADCASTQ][sz as usize];
        if x.is_vec() {
            self.a.v2(op, l, d, x);
        } else {
            self.a.v2(if sz == Sz::Q { vop::VMOVQ_GPR } else { vop::VMOVD }, L::X, d, x);
            self.a.v2(op, l, d, d);
        }
    }
    fn extract(&mut self, v: Value, a: Value, lane: u8) {
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let sz = Sz::of(ty.scalar());
        let per = 16 / sz.bytes() as u8;
        let mut x = self.reg(a);
        self.release(a);
        if lane >= per {
            self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X0, x, 1);
            x = X0;
        }
        let k = lane % per;
        let d = self.result(v);
        if ty.scalar().is_float() {
            match (sz, k) {
                (_, 0) => self.a.vmov(L::X, d, x),
                (Sz::D, _) => self.a.v2i(vop::VPERMILPS, L::X, d, x, k),
                _ => self.a.v2i(vop::VPERMILPD, L::X, d, x, k),
            }
            return;
        }
        match sz {
            Sz::B => self.a.v_st_imm(vop::VPEXTRB_ST, L::X, d, x, k),
            Sz::W => self.a.v_st_imm(vop::VPEXTRW_ST, L::X, d, x, k),
            Sz::D if k == 0 => self.a.v_st(vop::VMOVD_ST, L::X, d, x),
            Sz::D => self.a.v_st_imm(vop::VPEXTRD_ST, L::X, d, x, k),
            Sz::Q if k == 0 => self.a.v_st(vop::VMOVQ_GPR_ST, L::X, d, x),
            Sz::Q => self.a.v_st_imm(vop::VPEXTRQ_ST, L::X, d, x, k),
        }
    }
    fn insert(&mut self, v: Value, a: Value, x: Value, lane: u8) {
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let sz = Sz::of(ty.scalar());
        let per = 16 / sz.bytes() as u8;
        let k = lane % per;
        let s = self.reg(x);
        let r = self.reg(a);
        self.release(a);
        self.release(x);
        let high = lane >= per;
        let base = if high {
            self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X0, r, 1);
            X0
        } else {
            r
        };
        let wide = ty.bytes() > 16;
        let d = self.result(v);
        let t = if wide { X0 } else { d };
        match (sz, s.is_vec()) {
            (Sz::D, true) => self.a.v3i(vop::VINSERTPS, L::X, t, base, s, k << 4),
            (_, true) if k == 0 => self.a.v3(vop::VMOVSD, L::X, t, base, s),
            (_, true) => self.a.v3(vop::VMOVLHPS, L::X, t, base, s),
            (Sz::B, _) => self.a.v3i(vop::VPINSRB, L::X, t, base, s, k),
            (Sz::W, _) => self.a.v3i(vop::VPINSRW, L::X, t, base, s, k),
            (Sz::D, _) => self.a.v3i(vop::VPINSRD, L::X, t, base, s, k),
            (Sz::Q, _) => self.a.v3i(vop::VPINSRQ, L::X, t, base, s, k),
        }
        if wide {
            if high {
                self.a.v3i(vop::VINSERTI128, L::Y, d, r, X0, 1);
            } else {
                self.a.v3i(vop::VPBLENDD, L::Y, d, r, X0, 0x0f);
            }
        }
    }
    fn shuffle(&mut self, v: Value, a: Value, b: Value, mask: ConstId) {
        let f = self.f;
        let from = self.inf(a).ty;
        let ty = self.inf(v).ty;
        self.check_width(ty);
        self.check_width(from);
        let sb = ty.scalar_bytes() as usize;
        let lanes = from.lanes() as usize;
        let mask = &f.consts[mask];
        let mut bytes = [0u8; 32];
        for (i, &m) in mask.iter().enumerate() {
            let (src, lane) = if (m as usize) < lanes { (0, m as usize) } else { (32, m as usize - lanes) };
            for k in 0..sb {
                bytes[i * sb + k] = (src + lane * sb + k) as u8;
            }
        }
        let n = ty.bytes() as usize;
        let (x, y) = (self.reg(a), self.reg(b));
        let t = self.vec_temp();
        if from.bytes() == 32 && n == 32 && sb >= 4 && (bytes.iter().all(|b| *b < 32) || bytes.iter().all(|b| *b >= 32)) {
            let src = if bytes[0] < 32 { x } else { y };
            let mut idx = [0u8; 32];
            for (d, s) in idx.chunks_mut(4).zip(bytes.chunks(4)) {
                d[0] = (s[0] & 31) / 4;
            }
            let m = self.bytes_mem(&idx);
            self.a.v2(vop::VMOVUPS, L::Y, X0, m);
            self.a.v3(vop::VPERMD, L::Y, t, X0, src);
        } else {
            for half in (0..n.div_ceil(16)).rev() {
                let want = &bytes[half * 16..(half * 16 + 16).min(n)];
                let mut any = false;
                for part in 0..4u8 {
                    if !want.iter().any(|b| b / 16 == part) {
                        continue;
                    }
                    let mut m = [0x80u8; 16];
                    for (d, s) in m.iter_mut().zip(want) {
                        if s / 16 == part {
                            *d = s % 16;
                        }
                    }
                    let mut src = if part < 2 { x } else { y };
                    if part & 1 != 0 {
                        self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X1, src, 1);
                        src = X1;
                    }
                    let m = self.bytes_mem(&m);
                    if any {
                        self.a.v3(vop::VPSHUFB, L::X, X1, src, m);
                        self.a.v3(vop::VPOR, L::X, X0, X0, X1);
                    } else {
                        self.a.v3(vop::VPSHUFB, L::X, X0, src, m);
                        any = true;
                    }
                }
                if half == 1 {
                    self.a.vmov(L::X, t, X0);
                } else if n > 16 {
                    self.a.v3i(vop::VINSERTI128, L::Y, t, X0, t, 1);
                } else {
                    self.a.vmov(L::X, t, X0);
                }
            }
        }
        self.release(a);
        self.release(b);
        self.define(v, t);
    }
    fn shuffle_bytes(&mut self, v: Value, a: Value, b: Value) {
        let l = L::of(self.inf(v).ty);
        let y = self.full_operand(b);
        let x = self.reg(a);
        self.release(a);
        self.release(b);
        let d = self.result(v);
        self.a.v3(vop::VPSHUFB, l, d, x, y);
    }
    fn digest(&mut self, v: Value, op: DigestOp, a: Value, b: Value) {
        let y = self.reg(b);
        if matches!(op, DigestOp::ShaMsg1 | DigestOp::ShaMsg2 | DigestOp::Crc32c) {
            let d = self.take(a, v);
            match op {
                DigestOp::Crc32c => self.a.crc32(Sz::Q, d, y),
                DigestOp::ShaMsg1 => self.a.sha256msg1(d, y),
                _ => self.a.sha256msg2(d, y),
            }
            self.release(b);
            return self.define(v, d);
        }
        if matches!(op, DigestOp::ExtractBits | DigestOp::DepositBits) {
            let w = Sz::of(self.inf(v).ty);
            let x = self.reg(a);
            self.release(a);
            self.release(b);
            let d = self.result(v);
            return self.a.bmi3(if op == DigestOp::ExtractBits { vop::PEXT } else { vop::PDEP }, w, d, x, y);
        }
        let l = L::of(self.inf(v).ty);
        let x = self.reg(a);
        if matches!(op, DigestOp::MulLow52 | DigestOp::MulHigh52) {
            let d = self.alloc_for(v);
            self.a.v3(vop::VPXORQ, l, d, d, d);
            self.a.v3(if op == DigestOp::MulLow52 { vop::VPMADD52LUQ } else { vop::VPMADD52HUQ }, l, d, x, y);
            self.release(a);
            self.release(b);
            return self.define(v, d);
        }
        self.release(a);
        self.release(b);
        let d = self.result(v);
        match op {
            DigestOp::ClmulLow => self.a.v3i(vop::VPCLMULQDQ, l, d, x, y, 0x00),
            DigestOp::ClmulHigh => self.a.v3i(vop::VPCLMULQDQ, l, d, x, y, 0x11),
            DigestOp::AesEnc => self.a.v3(vop::VAESENC, l, d, x, y),
            DigestOp::AesEncLast => self.a.v3(vop::VAESENCLAST, l, d, x, y),
            DigestOp::AesDec => self.a.v3(vop::VAESDEC, l, d, x, y),
            DigestOp::AesDecLast => self.a.v3(vop::VAESDECLAST, l, d, x, y),
            _ => panic!("{op} has no instruction on this processor"),
        }
    }
    fn sha(&mut self, v: Value, op: ShaOp, a: Value, b: Value, c: Value) {
        assert!(op == ShaOp::Rounds, "{op} has no instruction on this processor");
        self.into_fixed(c, Reg::v(0));
        let y = self.reg(b);
        let d = self.take(a, v);
        self.a.sha256rnds2(d, y);
        self.release(b);
        self.release(c);
        self.define(v, d);
    }
    fn reduce(&mut self, v: Value, op: RedOp, a: Value) {
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let bin = op.bin();
        let Some(vop) = simple_bin(bin, ty) else { return self.lanes_reduce(v, bin, a) };
        let x = self.reg(a);
        self.release(a);
        let mut cur = x;
        let mut width = ty.bytes();
        while width > ty.scalar_bytes() {
            let half = width / 2;
            if half == 16 {
                self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X1, cur, 1);
            } else {
                self.a.v_shift(VShift::BytesRight, L::X, X1, cur, half as u8);
            }
            self.a.v3(vop, L::X, X0, cur, X1);
            cur = X0;
            width = half;
        }
        let d = self.result(v);
        if d.is_vec() {
            self.a.vmov(L::X, d, cur);
        } else {
            self.a.v_st(vop::VMOVQ_GPR_ST, L::X, d, cur);
        }
    }
}

impl Compiler64<'_> {
    fn check_width(&self, ty: Type) {
        assert!(ty.bytes() <= 32, "@{}: vectors of {} bytes are not supported by the debug backend", self.m.decls[self.id].name, ty.bytes());
    }
    fn full_operand(&mut self, v: Value) -> Rm {
        if self.inf(v).ty.bytes() < 16 { Rm::R(self.reg(v)) } else { self.vrm(v) }
    }
    fn splat_const(&self, v: Value) -> Option<u64> {
        let i = self.inf(v);
        if i.kind != Kind::Vconst {
            return None;
        }
        let b = &self.f.consts[ConstId(i.aux as u32)];
        let n = i.ty.scalar_bytes() as usize;
        if !b.chunks(n).all(|c| c == &b[..n]) {
            return None;
        }
        let mut w = [0; 8];
        w[..n].copy_from_slice(&b[..n]);
        Some(u64::from_le_bytes(w))
    }

    pub fn vec_bin(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        self.check_width(ty);
        let l = L::of(ty);
        let sz = Sz::of(ty.scalar());
        if let Some(vop) = simple_bin(op, ty) {
            let y = self.full_operand(b);
            let x = self.reg(a);
            self.release(a);
            self.release(b);
            let d = self.result(v);
            return self.a.v3(vop, l, d, x, y);
        }
        match op {
            FCopysign => self.copysign(v, a, b),
            AndNot => {
                let y = self.full_operand(a);
                let x = self.reg(b);
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.v3(vop::VPANDN, l, d, x, y);
            }
            Mul if sz == Sz::B => {
                let (x, y) = (self.reg(a), self.reg(b));
                let low = self.splat_mem(0xff, Sz::W, l);
                let t = self.vec_temp();
                self.a.v_shift(VShift::Wrl, l, X0, x, 8);
                self.a.v_shift(VShift::Wrl, l, X1, y, 8);
                self.a.v3(vop::VPMULLW, l, X0, X0, X1);
                self.a.v_shift(VShift::Wll, l, X0, X0, 8);
                self.a.v3(vop::VPMULLW, l, X1, x, y);
                self.a.v3(vop::VPAND, l, X1, X1, low);
                self.a.v3(vop::VPOR, l, t, X0, X1);
                self.release(a);
                self.release(b);
                self.define(v, t);
            }
            Mul => {
                let (x, y) = (self.reg(a), self.reg(b));
                let t = self.vec_temp();
                self.a.v_shift(VShift::Qrl, l, X0, x, 32);
                self.a.v3(vop::VPMULUDQ, l, X0, X0, y);
                self.a.v_shift(VShift::Qrl, l, X1, y, 32);
                self.a.v3(vop::VPMULUDQ, l, X1, X1, x);
                self.a.v3(vop::VPADDQ, l, X0, X0, X1);
                self.a.v_shift(VShift::Qll, l, X0, X0, 32);
                self.a.v3(vop::VPMULUDQ, l, X1, x, y);
                self.a.v3(vop::VPADDQ, l, t, X0, X1);
                self.release(a);
                self.release(b);
                self.define(v, t);
            }
            Shl | LShr | AShr if self.vec_shift(v, op, a, b) => {}
            SMin | SMax | UMin | UMax if sz == Sz::Q => {
                let (x, y) = (self.reg(a), self.reg(b));
                self.wide_greater(l, x, y, matches!(op, UMin | UMax));
                self.release(a);
                self.release(b);
                let d = self.result(v);
                let (p, q) = if matches!(op, SMin | UMin) { (x, y) } else { (y, x) };
                if self.before_avx { self.blend(d, p, q) } else { self.a.v4(vop::VBLENDVPD, l, d, p, q, X0) }
            }
            _ => self.lanes_bin(v, op, a, b),
        }
    }
    fn wide_greater(&mut self, l: L, x: Reg, y: Reg, unsigned: bool) {
        if unsigned {
            let sign = self.splat_mem(1 << 63, Sz::Q, l);
            self.a.v3(vop::VPXOR, l, X0, x, sign);
            self.a.v3(vop::VPXOR, l, X1, y, sign);
            self.a.v3(vop::VPCMPGTQ, l, X0, X0, X1);
        } else {
            self.a.v3(vop::VPCMPGTQ, l, X0, x, y);
        }
    }
    fn vec_shift(&mut self, v: Value, op: BinOp, a: Value, b: Value) -> bool {
        let ty = self.inf(v).ty;
        let l = L::of(ty);
        let sz = Sz::of(ty.scalar());
        let bits = ty.scalar_bits();
        if bits == 1 {
            return false;
        }
        if let Some(c) = self.splat_const(b) {
            let c = (c as u32 & (bits - 1)) as u8;
            let form = match (sz, op) {
                (Sz::B, BinOp::AShr) => return false,
                (Sz::B, BinOp::Shl) => VShift::Wll,
                (Sz::B, _) => VShift::Wrl,
                (Sz::W, BinOp::Shl) => VShift::Wll,
                (Sz::W, BinOp::LShr) => VShift::Wrl,
                (Sz::W, _) => VShift::Wra,
                (Sz::D, BinOp::Shl) => VShift::Dll,
                (Sz::D, BinOp::LShr) => VShift::Drl,
                (Sz::D, _) => VShift::Dra,
                (Sz::Q, BinOp::Shl) => VShift::Qll,
                (Sz::Q, BinOp::LShr) => VShift::Qrl,
                (Sz::Q, _) => return false,
            };
            let mask = if sz == Sz::B {
                let m = if op == BinOp::Shl { 0xffu8 << c } else { 0xff >> c };
                Some(self.splat_mem(m as u64, Sz::B, l))
            } else {
                None
            };
            let x = self.reg(a);
            self.release(a);
            self.release(b);
            let d = self.result(v);
            self.a.v_shift(form, l, d, x, c);
            if let Some(m) = mask {
                self.a.v3(vop::VPAND, l, d, d, m);
            }
            return true;
        }
        if sz < Sz::D || self.before_avx {
            return false;
        }
        let q = sz == Sz::Q;
        let x = self.reg(a);
        let y = self.reg(b);
        let m = self.splat_mem(bits as u64 - 1, sz, l);
        self.a.v3(vop::VPAND, l, X1, y, m);
        self.release(a);
        self.release(b);
        let d = self.result(v);
        match op {
            BinOp::Shl => self.a.v3(pick(q, vop::VPSLLVD, vop::VPSLLVQ), l, d, x, X1),
            BinOp::LShr => self.a.v3(pick(q, vop::VPSRLVD, vop::VPSRLVQ), l, d, x, X1),
            _ if !q => self.a.v3(vop::VPSRAVD, l, d, x, X1),
            _ => {
                let sign = self.splat_mem(1 << 63, Sz::Q, l);
                self.a.v3(vop::VPSRLVQ, l, d, x, X1);
                self.load_vec(X0, if l == L::Y { Type::I64.vec(4) } else { Type::I64.vec(2) }, sign);
                self.a.v3(vop::VPSRLVQ, l, X0, X0, X1);
                self.a.v3(vop::VPXOR, l, d, d, X0);
                self.a.v3(vop::VPSUBQ, l, d, d, X0);
            }
        }
        true
    }

    pub fn vec_un(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.inf(a).ty;
        self.check_width(ty);
        let l = L::of(ty);
        let sz = Sz::of(ty.scalar());
        let bool_lanes = ty.scalar() == Type::B1;
        match op {
            MoveMask => {
                let x = self.reg(a);
                self.release(a);
                if bool_lanes {
                    self.a.v_shift(VShift::Wll, l, X0, x, 7);
                    let d = self.result(v);
                    self.a.v2(vop::VPMOVMSKB, l, d, X0);
                    return self.trim_mask(d, ty.lanes(), 16 << l as u32);
                }
                let d = self.result(v);
                match sz {
                    Sz::B => {
                        self.a.v2(vop::VPMOVMSKB, l, d, x);
                        self.trim_mask(d, ty.lanes(), 16 << l as u32);
                    }
                    Sz::W => {
                        if l == L::Y {
                            self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X0, x, 1);
                            self.a.v3(vop::VPACKSSWB, L::X, X0, x, X0);
                        } else {
                            self.a.v3(vop::VPACKSSWB, L::X, X0, x, x);
                        }
                        self.a.v2(vop::VPMOVMSKB, L::X, d, X0);
                        self.trim_mask(d, ty.lanes(), 16);
                    }
                    Sz::D => {
                        self.a.v2(vop::VMOVMSKPS, l, d, x);
                        self.trim_mask(d, ty.lanes(), 4 << l as u32);
                    }
                    Sz::Q => self.a.v2(vop::VMOVMSKPD, l, d, x),
                }
            }
            FNeg | FAbs | FSqrt | FFloor | FCeil | FTrunc | FRound => self.fun(v, op, a),
            Not if bool_lanes => {
                let ones = self.splat_mem(1, Sz::B, l);
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v3(vop::VPXOR, l, d, x, ones);
            }
            Not => {
                let x = self.reg(a);
                self.release(a);
                self.a.v3(vop::VPCMPEQD, l, X0, X0, X0);
                let d = self.result(v);
                self.a.v3(vop::VPXOR, l, d, x, X0);
            }
            Neg if !bool_lanes => {
                let x = self.reg(a);
                self.release(a);
                self.a.v3(vop::VPXOR, l, X0, X0, X0);
                let d = self.result(v);
                self.a.v3(simple_bin(BinOp::Sub, ty).unwrap(), l, d, X0, x);
            }
            Abs if sz != Sz::Q && !bool_lanes => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v2([vop::VPABSB, vop::VPABSW, vop::VPABSD][sz as usize], l, d, x);
            }
            Abs if sz == Sz::Q => {
                let x = self.reg(a);
                self.release(a);
                self.a.v3(vop::VPXOR, l, X0, X0, X0);
                self.a.v3(vop::VPCMPGTQ, l, X0, X0, x);
                let d = self.result(v);
                self.a.v3(vop::VPXOR, l, d, x, X0);
                self.a.v3(vop::VPSUBQ, l, d, d, X0);
            }
            Bswap if sz >= Sz::W => {
                let n = sz.bytes() as usize;
                let mut m = [0u8; 32];
                for (i, b) in m.iter_mut().enumerate() {
                    *b = ((i % 16) ^ (n - 1)) as u8;
                }
                let m = self.bytes_mem(&m[..16 << l as usize]);
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v3(vop::VPSHUFB, l, d, x, m);
            }
            Popcnt if sz == Sz::B && !bool_lanes => {
                let low = self.splat_mem(0x0f, Sz::B, l);
                let mut table = [0u8; 32];
                table.iter_mut().enumerate().for_each(|(i, b)| *b = (i % 16).count_ones() as u8);
                let table = self.bytes_mem(&table[..16 << l as usize]);
                let x = self.reg(a);
                let t = self.vec_temp();
                self.a.v2(vop::VMOVUPS, l, t, table);
                self.a.v3(vop::VPAND, l, X0, x, low);
                self.a.v_shift(VShift::Drl, l, X1, x, 4);
                self.a.v3(vop::VPAND, l, X1, X1, low);
                self.a.v3(vop::VPSHUFB, l, X0, t, X0);
                self.a.v3(vop::VPSHUFB, l, X1, t, X1);
                self.a.v3(vop::VPADDB, l, t, X0, X1);
                self.release(a);
                self.define(v, t);
            }
            _ => self.lanes_un(v, op, a),
        }
    }
    fn trim_mask(&mut self, d: Reg, lanes: u32, have: u32) {
        if lanes < have {
            self.a.alu_imm(Alu::And, Sz::D, d, (1 << lanes) - 1);
        }
    }

    pub fn vec_select(&mut self, v: Value, c: Value, a: Value, b: Value) {
        let ty = self.inf(v).ty;
        self.check_width(ty);
        let l = L::of(ty);
        let m = self.reg(c);
        let x = self.reg(a);
        let y = self.reg(b);
        self.release(a);
        self.release(b);
        let m = if self.inf(c).ty.scalar() == Type::B1 {
            self.a.v_shift(VShift::Wll, l, X0, m, 7);
            X0
        } else {
            m
        };
        self.release(c);
        let d = self.result(v);
        if self.before_avx {
            self.a.v3(vop::VPXOR, l, X1, X1, X1);
            self.a.v3(vop::VPCMPGTB, l, X0, X1, m);
            return self.blend(d, y, x);
        }
        self.a.v4(vop::VPBLENDVB, l, d, y, x, m);
    }
    fn blend(&mut self, d: Reg, off: Reg, on: Reg) {
        self.a.v3(vop::VPANDN, L::X, X1, X0, off);
        self.a.v3(vop::VPAND, L::X, X0, X0, on);
        self.a.v3(vop::VPOR, L::X, d, X0, X1);
    }

    pub fn vec_cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        self.check_width(from);
        self.check_width(to);
        let (fs, ts) = (from.scalar(), to.scalar());
        let l = L::of(to);
        let bools = fs == Type::B1 || ts == Type::B1;
        match op {
            Zext | Sext if !bools => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v2(widen_op(Sz::of(fs), Sz::of(ts), op == Sext), l, d, x);
            }
            Trunc if !bools => {
                let x = self.reg(a);
                self.release(a);
                let (fb, tb) = (from.scalar_bytes() as usize, to.scalar_bytes() as usize);
                let mut m = [0x80u8; 48];
                for lane in 0..from.lanes() as usize {
                    let at = lane * fb;
                    let half = at / 16;
                    for k in 0..tb {
                        m[half * 16 + lane * tb + k] = (at % 16 + k) as u8;
                    }
                }
                let low = self.bytes_mem(&m[..16]);
                if from.bytes() > 16 {
                    let high = self.bytes_mem(&m[16..32]);
                    self.a.v_st_imm(vop::VEXTRACTI128_ST, L::Y, X0, x, 1);
                    self.a.v3(vop::VPSHUFB, L::X, X1, x, low);
                    self.a.v3(vop::VPSHUFB, L::X, X0, X0, high);
                    let d = self.result(v);
                    self.a.v3(vop::VPOR, L::X, d, X0, X1);
                } else {
                    let d = self.result(v);
                    self.a.v3(vop::VPSHUFB, L::X, d, x, low);
                }
            }
            FpExt => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v2(vop::VCVTPS2PD, l, d, x);
            }
            FpTrunc => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.v2(vop::VCVTPD2PS, L::of(from), d, x);
            }
            SiToFp | UiToFp if !bools && (matches!(fs, Type::I8 | Type::I16) || fs == Type::I32 && op == SiToFp) => {
                let mut x = self.reg(a);
                self.release(a);
                if fs != Type::I32 {
                    let wide = L::of(Type::I32.vec(from.lanes()));
                    self.a.v2(widen_op(Sz::of(fs), Sz::D, op == SiToFp), wide, X0, x);
                    x = X0;
                }
                let d = self.result(v);
                self.a.v2(if ts == Type::F64 { vop::VCVTDQ2PD } else { vop::VCVTDQ2PS }, l, d, x);
            }
            FpToSi if fs == Type::F32 && ts == Type::I32 => {
                let x = self.reg(a);
                self.release(a);
                let limit = self.splat_mem(2147483648f32.to_bits() as u64, Sz::D, l);
                self.a.v2(vop::VCVTTPS2DQ, l, X0, x);
                self.a.v3i(vop::VCMPPS, l, X1, x, limit, fcc_imm(Fcc::Ge));
                self.a.v3(vop::VPXOR, l, X0, X0, X1);
                self.a.v3i(vop::VCMPPS, l, X1, x, x, fcc_imm(Fcc::Ord));
                let d = self.result(v);
                self.a.v3(vop::VPAND, l, d, X0, X1);
            }
            _ => self.lanes_cast(v, op, to, a),
        }
    }




    fn lanes_area(&mut self) -> [i32; 3] {
        if self.own.lanes_slot < 0 {
            let at = (self.frame + 31) & !31;
            self.frame = at + 96;
            self.own.lanes_slot = at;
        }
        [self.own.lanes_slot, self.own.lanes_slot + 32, self.own.lanes_slot + 64]
    }
    fn lane_mem(&self, area: i32, ty: Type, i: u32) -> Mem {
        self.frame_mem(area + (i * ty.scalar_bytes()) as i32)
    }
    fn load_lane(&mut self, r: Reg, ty: Type, m: Mem) {
        self.load_mem_to(r, ty.scalar(), m);
    }
    fn store_lane(&mut self, m: Mem, ty: Type, r: Reg) {
        if r.is_vec() { self.store_vec(m, ty.scalar(), r) } else { self.a.mov_store(Sz::of(ty.scalar()), m, r) }
    }
    fn spread(&mut self, v: Value, area: i32) {
        let r = self.reg(v);
        let ty = self.inf(v).ty;
        self.store_slot(area, Type::I8.vec(ty.bytes().max(8)), r);
    }
    fn gather(&mut self, v: Value, area: i32) {
        let ty = self.inf(v).ty;
        let d = self.result(v);
        self.load_slot(d, Type::I8.vec(ty.bytes().max(8)), area);
    }
    fn lane_regs(&mut self) {
        self.unlock();
        for r in [Reg::RAX, Reg::RCX, Reg::RDX] {
            self.claim(r);
        }
    }
    fn lanes_bin(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        let ty = self.inf(v).ty;
        let [x, y, z] = self.lanes_area();
        self.spread(a, x);
        self.spread(b, y);
        self.release(a);
        self.release(b);
        self.lane_regs();
        let t = self.gpr_temp();
        for i in 0..ty.lanes() {
            let m = self.lane_mem(x, ty, i);
            self.load_lane(Reg::RAX, ty, m);
            let m = self.lane_mem(y, ty, i);
            self.load_lane(Reg::RCX, ty, m);
            self.lane_bin(op, ty.scalar(), t);
            let m = self.lane_mem(z, ty, i);
            self.store_lane(m, ty, Reg::RAX);
        }
        self.gather(v, z);
    }
    fn lanes_un(&mut self, v: Value, op: UnOp, a: Value) {
        let ty = self.inf(v).ty;
        let [x, _, z] = self.lanes_area();
        self.spread(a, x);
        self.release(a);
        self.lane_regs();
        for i in 0..ty.lanes() {
            let m = self.lane_mem(x, ty, i);
            self.load_lane(Reg::RAX, ty, m);
            self.lane_un(op, ty.scalar());
            let m = self.lane_mem(z, ty, i);
            self.store_lane(m, ty, Reg::RAX);
        }
        self.gather(v, z);
    }
    fn lanes_reduce(&mut self, v: Value, op: BinOp, a: Value) {
        let ty = self.inf(a).ty;
        let [x, ..] = self.lanes_area();
        self.spread(a, x);
        self.release(a);
        self.lane_regs();
        let t = self.gpr_temp();
        let mut half = ty.lanes();
        while half > 1 {
            half /= 2;
            for i in 0..half {
                let m = self.lane_mem(x, ty, i);
                self.load_lane(Reg::RAX, ty, m);
                let m = self.lane_mem(x, ty, i + half);
                self.load_lane(Reg::RCX, ty, m);
                self.lane_bin(op, ty.scalar(), t);
                let m = self.lane_mem(x, ty, i);
                self.store_lane(m, ty, Reg::RAX);
            }
        }
        self.define(v, Reg::RAX);
    }
    fn lanes_cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        let (fs, ts) = (from.scalar(), to.scalar());
        let [x, _, z] = self.lanes_area();
        self.spread(a, x);
        self.release(a);
        self.lane_regs();
        let vt = self.vec_temp();
        for i in 0..from.lanes() {
            let m = self.lane_mem(x, from, i);
            let out = self.lane_mem(z, to, i);
            match op {
                Zext | Sext | Trunc => {
                    if op == Sext && fs != Type::B1 {
                        self.a.movsx(Sz::of(fs), Sz::Q, Reg::RAX, m);
                    } else {
                        self.a.movzx(Sz::of(fs), Reg::RAX, m);
                        if op == Sext {
                            self.a.unary(Un1::Neg, Sz::Q, Reg::RAX);
                        }
                    }
                    if ts == Type::B1 {
                        self.a.alu_imm(Alu::And, Sz::D, Reg::RAX, 1);
                    }
                    self.store_lane(out, to, Reg::RAX);
                }
                SiToFp | UiToFp => {
                    let signed = op == SiToFp;
                    if signed && fs != Type::B1 {
                        self.a.movsx(Sz::of(fs), Sz::Q, Reg::RAX, m);
                    } else {
                        self.a.movzx(Sz::of(fs), Reg::RAX, m);
                        if signed {
                            self.a.unary(Un1::Neg, Sz::Q, Reg::RAX);
                        }
                    }
                    self.int_to_float(signed, fs, ts, Rm::R(Reg::RAX), vt, Some(Reg::RCX));
                    self.store_lane(out, to, vt);
                }
                FpToSi | FpToUi => {
                    self.load_lane(vt, from, m);
                    self.float_to_int(op == FpToSi, fs, ts, vt, Reg::RAX, Reg::RCX);
                    self.store_lane(out, to, Reg::RAX);
                }
                _ => unreachable!("{op} has no lane form"),
            }
        }
        self.gather(v, z);
    }

    fn lane_extend(&mut self, ty: Type, signed: bool) {
        let sz = Sz::of(ty);
        for r in [Reg::RAX, Reg::RCX] {
            if ty == Type::B1 {
                self.a.movzx(Sz::B, r, r);
                if signed {
                    self.a.unary(Un1::Neg, Sz::Q, r);
                }
            } else if signed {
                self.a.movsx(sz, Sz::Q, r, r);
            } else {
                self.a.movzx(sz, r, r);
            }
        }
    }
    fn lane_bin(&mut self, op: BinOp, ty: Type, t: Reg) {
        use BinOp::*;
        let (a, c, d) = (Reg::RAX, Reg::RCX, Reg::RDX);
        let bits = ty.scalar_bits();
        let sz = Sz::of(ty);
        let w = sz.at_least_d();
        let signed = matches!(op, SDiv | SRem | AShr | SMin | SMax | SAddSat | SSubSat | SMulHi);
        self.lane_extend(ty, signed);
        match op {
            Add => self.a.alu(Alu::Add, Sz::Q, a, c),
            Sub => self.a.alu(Alu::Sub, Sz::Q, a, c),
            And => self.a.alu(Alu::And, Sz::Q, a, c),
            Or => self.a.alu(Alu::Or, Sz::Q, a, c),
            Xor => self.a.alu(Alu::Xor, Sz::Q, a, c),
            AndNot if self.before_avx => {
                self.a.unary(Un1::Not, Sz::Q, c);
                self.a.alu(Alu::And, Sz::Q, a, c);
            }
            AndNot => self.a.bmi3(vop::ANDN, Sz::Q, a, c, a),
            Mul => self.a.imul(Sz::Q, a, c),
            Shl | LShr | AShr => {
                self.a.alu_imm(Alu::And, Sz::D, c, bits as i32 - 1);
                self.a.shift_cl(
                    match op {
                        Shl => Shift::Shl,
                        LShr => Shift::Shr,
                        _ => Shift::Sar,
                    },
                    Sz::Q,
                    a,
                );
            }
            Rotl | Rotr if bits == 1 => {}
            Rotl | Rotr => self.a.shift_cl(if op == Rotl { Shift::Rol } else { Shift::Ror }, sz, a),
            UDiv | URem => {
                self.a.zero(d);
                self.a.unary(Un1::Div, w, c);
                if op == URem {
                    self.a.mov(Sz::Q, a, d);
                }
            }
            SDiv | SRem => {
                self.a.sign_extend_acc(w);
                self.a.unary(Un1::Idiv, w, c);
                if op == SRem {
                    self.a.mov(Sz::Q, a, d);
                }
            }
            SMin | SMax | UMin | UMax => {
                self.a.alu(Alu::Cmp, Sz::Q, a, c);
                let cc = match op {
                    SMin => Cond::G,
                    SMax => Cond::L,
                    UMin => Cond::A,
                    _ => Cond::B,
                };
                self.a.cmov(cc, Sz::Q, a, c);
            }
            SAddSat | SSubSat => {
                let alu = if op == SAddSat { Alu::Add } else { Alu::Sub };
                if bits == 64 {
                    self.a.mov(Sz::Q, t, a);
                    self.a.shift_imm(Shift::Sar, Sz::Q, t, 63);
                    self.a.bt_imm(Bt::Flip, Sz::Q, t, 63);
                    self.a.unary(Un1::Not, Sz::Q, t);
                    self.a.alu(alu, Sz::Q, a, c);
                    self.a.cmov(Cond::O, Sz::Q, a, t);
                } else {
                    self.a.alu(alu, Sz::Q, a, c);
                    for (bound, cc) in [(i64::MAX >> (64 - bits), Cond::G), (i64::MIN >> (64 - bits), Cond::L)] {
                        self.a.mov_imm(t, bound);
                        self.a.alu(Alu::Cmp, Sz::Q, a, t);
                        self.a.cmov(cc, Sz::Q, a, t);
                    }
                }
            }
            UAddSat => {
                self.a.alu(Alu::Add, Sz::Q, a, c);
                self.a.mov_imm(t, (u64::MAX >> (64 - bits)) as i64);
                if bits != 64 {
                    self.a.alu(Alu::Cmp, Sz::Q, a, t);
                }
                self.a.cmov(if bits == 64 { Cond::B } else { Cond::A }, Sz::Q, a, t);
            }
            USubSat => {
                self.a.mov_imm(t, 0);
                self.a.alu(Alu::Sub, Sz::Q, a, c);
                self.a.cmov(Cond::B, Sz::Q, a, t);
            }
            SMulHi | UMulHi if bits == 64 => {
                self.a.unary(if signed { Un1::Imul } else { Un1::Mul }, Sz::Q, c);
                self.a.mov(Sz::Q, a, d);
            }
            SMulHi | UMulHi => {
                self.a.imul(Sz::Q, a, c);
                self.a.shift_imm(Shift::Shr, Sz::Q, a, bits as u8);
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
        if bits == 1 {
            self.a.alu_imm(Alu::And, Sz::D, a, 1);
        }
    }
    fn lane_un(&mut self, op: UnOp, ty: Type) {
        use UnOp::*;
        let a = Reg::RAX;
        let bits = ty.scalar_bits();
        let w = Sz::of(ty).at_least_d();
        if bits == 1 {
            if matches!(op, Not | Clz | Ctz) {
                self.a.alu_imm(Alu::Xor, Sz::D, a, 1);
            }
            return;
        }
        match op {
            Clz => {
                if self.before_avx { self.bit_search(true, w, a, Rm::R(a), Reg::RDX) } else { self.a.lzcnt(w, a, a) }
                if bits < 32 {
                    self.a.alu_imm(Alu::Sub, Sz::D, a, 32 - bits as i32);
                }
            }
            Ctz => {
                if bits < 32 {
                    self.a.bt_imm(Bt::Set, Sz::D, a, bits as u8);
                }
                if self.before_avx { self.bit_search(false, w, a, Rm::R(a), Reg::RDX) } else { self.a.tzcnt(w, a, a) }
            }
            Popcnt => self.a.popcnt(w, a, a),
            Bswap => {}
            Bitrev => {
                let keep = self.locked;
                self.reverse_bits(a, w);
                self.locked = keep;
                if bits < 32 {
                    self.a.shift_imm(Shift::Shr, Sz::D, a, 32 - bits as u8);
                }
            }
            _ => unreachable!("{op} has a vector form"),
        }
    }
}

fn fcc_imm(cc: Fcc) -> u8 {
    match cc {
        Fcc::Eq => 0,
        Fcc::Ne => 4,
        Fcc::Lt => 0x11,
        Fcc::Le => 0x12,
        Fcc::Gt => 0x1e,
        Fcc::Ge => 0x1d,
        Fcc::Ord => 7,
        Fcc::Uno => 3,
    }
}
fn widen_op(from: Sz, to: Sz, signed: bool) -> Vop {
    use vop::*;
    match (from, to, signed) {
        (Sz::B, Sz::W, true) => VPMOVSXBW,
        (Sz::B, Sz::D, true) => VPMOVSXBD,
        (Sz::B, Sz::Q, true) => VPMOVSXBQ,
        (Sz::W, Sz::D, true) => VPMOVSXWD,
        (Sz::W, Sz::Q, true) => VPMOVSXWQ,
        (Sz::D, Sz::Q, true) => VPMOVSXDQ,
        (Sz::B, Sz::W, false) => VPMOVZXBW,
        (Sz::B, Sz::D, false) => VPMOVZXBD,
        (Sz::B, Sz::Q, false) => VPMOVZXBQ,
        (Sz::W, Sz::D, false) => VPMOVZXWD,
        (Sz::W, Sz::Q, false) => VPMOVZXWQ,
        (Sz::D, Sz::Q, false) => VPMOVZXDQ,
        _ => unreachable!("not a widening"),
    }
}
