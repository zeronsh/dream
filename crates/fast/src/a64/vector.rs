use crate::a64::*;

const ALL: Arr = Arr::B16;

fn lane_log2(ty: Type) -> u32 {
    ty.scalar_bytes().ilog2()
}
fn same(op: BinOp, ty: Type) -> Option<Vec3> {
    let wide = ty.scalar_bytes() == 8;
    if ty.scalar() == Type::B1 {
        return match op {
            BinOp::And | BinOp::Mul | BinOp::UMin | BinOp::SMax => Some(AND_V),
            BinOp::Or | BinOp::UMax | BinOp::SMin | BinOp::UAddSat | BinOp::SAddSat => Some(ORR_V),
            BinOp::Xor | BinOp::Add | BinOp::Sub => Some(EOR_V),
            BinOp::AndNot | BinOp::USubSat | BinOp::SSubSat => Some(BIC_V),
            _ => None,
        };
    }
    Some(match op {
        BinOp::Add => ADD_V,
        BinOp::Sub => SUB_V,
        BinOp::Mul if !wide => MUL_V,
        BinOp::And => AND_V,
        BinOp::Or => ORR_V,
        BinOp::Xor => EOR_V,
        BinOp::AndNot => BIC_V,
        BinOp::SMin if !wide => SMIN,
        BinOp::SMax if !wide => SMAX,
        BinOp::UMin if !wide => UMIN,
        BinOp::UMax if !wide => UMAX,
        BinOp::SAddSat => SQADD,
        BinOp::SSubSat => SQSUB,
        BinOp::UAddSat => UQADD,
        BinOp::USubSat => UQSUB,
        BinOp::FAdd => FADD,
        BinOp::FSub => FSUB,
        BinOp::FMul => FMUL,
        BinOp::FDiv => FDIV,
        _ => return None,
    })
}
fn chosen(op: BinOp) -> Option<(Vec3, bool)> {
    Some(match op {
        BinOp::SMin => (CMGT, true),
        BinOp::SMax => (CMGT, false),
        BinOp::UMin => (CMHI, true),
        BinOp::UMax => (CMHI, false),
        BinOp::FMin => (FCMGT, true),
        BinOp::FMax => (FCMGT, false),
        _ => return None,
    })
}
fn across_op(op: RedOp) -> Option<Across> {
    Some(match op {
        RedOp::Add => ADDV,
        RedOp::SMin => SMINV,
        RedOp::SMax => SMAXV,
        RedOp::UMin => UMINV,
        RedOp::UMax => UMAXV,
        _ => return None,
    })
}

impl Vectors for Compiler64<'_> {
    fn vec_cmp(&mut self, v: Value, cc: Cc, a: Value, b: Value) {
        let ty = self.inf(a).ty;
        let arr = self.arr(ty);
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let o = match if signed && ty.scalar() == Type::B1 { cc.swap() } else { cc } {
            Cc::Eq | Cc::Ne => (CMEQ, x, y),
            Cc::Sgt => (CMGT, x, y),
            Cc::Sge => (CMGE, x, y),
            Cc::Ugt => (CMHI, x, y),
            Cc::Uge => (CMHS, x, y),
            Cc::Slt => (CMGT, y, x),
            Cc::Sle => (CMGE, y, x),
            Cc::Ult => (CMHI, y, x),
            Cc::Ule => (CMHS, y, x),
        };
        self.a.v3(o.0, arr, d, o.1, o.2);
        if cc == Cc::Ne {
            self.a.v2(NOT, arr_bytes(arr), d, d);
        }
    }
    fn vec_fcmp(&mut self, v: Value, cc: Fcc, a: Value, b: Value) {
        let arr = self.arr(self.inf(a).ty);
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        match cc {
            Fcc::Eq | Fcc::Ne => self.a.v3(FCMEQ, arr, d, x, y),
            Fcc::Gt => self.a.v3(FCMGT, arr, d, x, y),
            Fcc::Ge => self.a.v3(FCMGE, arr, d, x, y),
            Fcc::Lt => self.a.v3(FCMGT, arr, d, y, x),
            Fcc::Le => self.a.v3(FCMGE, arr, d, y, x),
            Fcc::Ord | Fcc::Uno => {
                self.a.v3(FCMGE, arr, V31, x, y);
                self.a.v3(FCMGT, arr, d, y, x);
                self.a.v3(ORR_V, ALL, d, d, V31);
            }
        }
        if matches!(cc, Fcc::Ne | Fcc::Uno) {
            self.a.v2(NOT, ALL, d, d);
        }
    }
    fn splat(&mut self, v: Value, ty: Type, a: Value) {
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        self.a.dup(self.arr(ty), d, x);
    }
    fn extract(&mut self, v: Value, a: Value, lane: u8) {
        let ty = self.inf(a).ty;
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        if d.is_vec() {
            self.a.s_dup_lane(lane_log2(ty), d, x, lane as u32);
        } else {
            self.a.umov(lane_log2(ty), d, x, lane as u32);
        }
    }
    fn insert(&mut self, v: Value, a: Value, x: Value, lane: u8) {
        let size = lane_log2(self.inf(a).ty);
        let s = self.reg(x);
        let d = self.take(a, v);
        if s.is_vec() {
            self.a.ins_lane(size, d, lane as u32, s, 0);
        } else {
            self.a.ins(size, d, lane as u32, s);
        }
        self.release(x);
        self.define(v, d);
    }
    fn shuffle(&mut self, v: Value, a: Value, b: Value, mask: ConstId) {
        let f = self.f;
        let from = self.inf(a).ty;
        let ty = self.inf(v).ty;
        let size = ty.scalar_bytes() as usize;
        let lanes = from.lanes() as usize;
        let mask = &f.consts[mask];
        let (x, y) = (self.reg(a), self.reg(b));
        let n = ty.bytes() as usize;
        let source = |m: u8| if (m as usize) < lanes || x == y { 0 } else { 1 };
        let one = mask.iter().all(|m| source(*m) == source(mask[0]));
        if one {
            let s = if source(mask[0]) == 0 { x } else { y };
            let lane = |k: usize| mask[k] as usize % lanes;
            let whole = (0..mask.len()).all(|k| lane(k) == k);
            let same = (0..mask.len()).all(|k| lane(k) == lane(0));
            if whole || same {
                let d = self.replace(v, a, b);
                return if whole { self.copy(d, s, ty) } else { self.a.dup_lane(self.arr(ty), d, s, lane(0) as u32) };
            }
        }
        let table = |want: usize| {
            let mut t = [0xffu8; 16];
            for (k, m) in mask.iter().enumerate().filter(|m| source(*m.1) == want) {
                for i in 0..size {
                    t[k * size + i] = ((*m as usize % lanes) * size + i) as u8;
                }
            }
            t
        };
        let first = source(mask[0]);
        let t = self.vec_temp();
        let width = n.max(8);
        self.vector_bytes(V31, &table(first)[..width]);
        self.a.tbl(true, false, t, if first == 0 { x } else { y }, 1, V31);
        if !one {
            self.vector_bytes(V31, &table(1 - first)[..width]);
            self.a.tbl(true, true, t, if first == 0 { y } else { x }, 1, V31);
        }
        self.release(a);
        self.release(b);
        self.define(v, t);
    }
    fn shuffle_bytes(&mut self, v: Value, a: Value, b: Value) {
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        self.a.movi(true, V31, imm::modified(0x8f8f_8f8f_8f8f_8f8f).unwrap());
        self.a.v3(AND_V, ALL, V31, V31, y);
        self.a.tbl(true, false, d, x, 1, V31);
    }
    fn digest(&mut self, v: Value, op: DigestOp, a: Value, b: Value) {
        use DigestOp::*;
        let changed = match op {
            ShaMsg1 => Some((SHA256SU0, None)),
            Sha512Msg1 => Some((SHA512SU0, None)),
            AesKeyed => Some((AESE, Some(AESMC))),
            AesKeyedLast => Some((AESE, None)),
            AesUnkeyed => Some((AESD, Some(AESIMC))),
            AesUnkeyedLast => Some((AESD, None)),
            _ => None,
        };
        if let Some((code, then)) = changed {
            let (a, b) = if !matches!(op, ShaMsg1 | Sha512Msg1) && !self.dying(a, 1) && self.dying(b, 1) { (b, a) } else { (a, b) };
            let y = self.reg(b);
            let d = self.take(a, v);
            self.a.crypto2(code, d, y);
            then.into_iter().for_each(|c| self.a.crypto2(c, d, d));
            self.release(b);
            return self.define(v, d);
        }
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        match op {
            DigestOp::Crc32c => self.a.wide3(CRC32CX, d, x, y),
            DigestOp::ClmulLow => self.a.long3(PMULL, Arr::D1, d, x, y),
            DigestOp::ClmulHigh => self.a.long3(PMULL, Arr::D2, d, x, y),
            _ => panic!("{op} has no instruction on this processor"),
        }
    }
    fn sha(&mut self, v: Value, op: ShaOp, a: Value, b: Value, c: Value) {
        let code = match op {
            ShaOp::Hash => SHA256H,
            ShaOp::HashSecond => SHA256H2,
            ShaOp::Schedule => SHA256SU1,
            ShaOp::Hash512 => SHA512H,
            ShaOp::HashSecond512 => SHA512H2,
            ShaOp::Schedule512 => SHA512SU1,
            ShaOp::Rounds => panic!("{op} has no instruction on this processor"),
        };
        let (y, z) = (self.reg(b), self.reg(c));
        let d = self.take(a, v);
        self.a.crypto3(code, d, y, z);
        self.release(b);
        self.release(c);
        self.define(v, d);
    }
    fn reduce(&mut self, v: Value, op: RedOp, a: Value) {
        let ty = self.inf(a).ty;
        let arr = self.arr(ty);
        let x = self.reg(a);
        let scalar = ty.scalar_bytes();
        if let Some(o) = across_op(op)
            && ty.scalar() != Type::B1
            && ty.bytes() >= 8
            && ty.lanes() >= 4
        {
            self.release(a);
            let d = self.result(v);
            self.a.across(o, arr, V31, x);
            return self.a.fmov(Width::W, d, V31);
        }
        let op = op.bin();
        if scalar == 8 && !op.is_float() {
            self.release(a);
            let d = self.result(v);
            self.a.umov(3, FAR, x, 0);
            self.a.umov(3, TEMP, x, 1);
            return self.scalar_word(op, d);
        }
        let (high, mask) = (self.vec_temp(), self.vec_temp());
        let (mut cur, mut spare) = (x, [V31, mask]);
        let mut width = ty.bytes();
        while width > scalar {
            let half = width / 2;
            self.a.ext(width == 16, high, cur, cur, half);
            let to = spare[0];
            match (same(op, ty), chosen(op)) {
                (Some(o), _) => self.a.v3(o, arr, to, cur, high),
                (_, Some(c)) => self.choose(c, arr, to, cur, high),
                _ => unreachable!("no such reduction"),
            }
            cur = to;
            spare.swap(0, 1);
            width = half;
        }
        self.release(a);
        let d = self.result(v);
        if d.is_vec() { self.a.vmov(d, cur) } else { self.a.fmov(Width::W, d, cur) }
    }
}

fn arr_bytes(arr: Arr) -> Arr {
    Arr::new(0, arr.q() != 0)
}

impl Compiler64<'_> {
    #[inline]
    pub fn arr(&self, ty: Type) -> Arr {
        assert!(ty.bytes() <= 16, "@{}: a vector of {} bytes was not split", self.m.decls[self.id].name, ty.bytes());
        Arr::new(lane_log2(ty), ty.bytes() == 16)
    }
    fn choose(&mut self, (greater, smaller): (Vec3, bool), arr: Arr, d: Reg, x: Reg, y: Reg) {
        if smaller {
            self.a.v3(greater, arr, d, y, x);
        } else {
            self.a.v3(greater, arr, d, x, y);
        }
        self.a.v3(BSL, ALL, d, x, y);
    }
    fn scalar_word(&mut self, op: BinOp, d: Reg) {
        use BinOp::*;
        let w = Width::X;
        match op {
            Add => self.a.alu(ADD, w, d, FAR, TEMP),
            Mul => self.a.alu(MUL, w, d, FAR, TEMP),
            And => self.a.alu(AND, w, d, FAR, TEMP),
            Or => self.a.alu(ORR, w, d, FAR, TEMP),
            Xor => self.a.alu(EOR, w, d, FAR, TEMP),
            _ => {
                self.a.alu(SUBS, w, Reg::ZR, FAR, TEMP);
                let c = match op {
                    SMin => Cond::Lt,
                    SMax => Cond::Gt,
                    UMin => Cond::Lo,
                    _ => Cond::Hi,
                };
                self.a.sel(CSEL, w, d, FAR, TEMP, c);
            }
        }
    }
    fn splat_of(&self, v: Value) -> Option<u64> {
        let i = self.inf(v);
        if i.kind != Kind::Vconst {
            return None;
        }
        let bytes = &self.f.consts[ConstId(i.aux as u32)];
        let n = i.ty.scalar_bytes() as usize;
        let mut lane = [0; 8];
        lane[..n].copy_from_slice(&bytes[..n]);
        bytes.chunks(n).all(|c| c == &bytes[..n]).then(|| u64::from_le_bytes(lane))
    }
    fn every_byte(&mut self, r: Reg, b: u8) {
        self.a.movi(true, r, imm::modified(b as u64 * 0x0101_0101_0101_0101).unwrap());
    }

    pub fn vec_bin(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        let arr = self.arr(ty);
        let bits = ty.scalar_bytes() * 8;
        if ty.scalar() == Type::B1 && same(op, ty).is_none() {
            if matches!(op, URem | SRem | SMulHi | UMulHi) {
                let d = self.replace(v, a, b);
                return self.every_byte(d, 0);
            }
            let d = self.take(a, v);
            self.release(b);
            return self.define(v, d);
        }
        if let Some(c) = self.splat_of(b).filter(|_| matches!(op, Shl | LShr | AShr | Rotl | Rotr)) {
            let c = c as u32 & (bits - 1);
            let x = self.reg(a);
            let d = self.replace(v, a, b);
            let left = match op {
                Rotl => c,
                Rotr => bits - c & (bits - 1),
                Shl => return self.a.v_shl(SHL, arr, d, x, c),
                _ if c == 0 => return self.copy(d, x, ty),
                LShr => return self.a.v_shr(USHR, arr, d, x, c),
                _ => return self.a.v_shr(SSHR, arr, d, x, c),
            };
            if left == 0 {
                return self.copy(d, x, ty);
            }
            self.a.v_shr(USHR, arr, V31, x, bits - left);
            self.a.v_shl(SLI, arr, V31, x, left);
            return self.a.vmov(d, V31);
        }
        let x = self.reg(a);
        let y = self.reg(b);
        if let Some(o) = same(op, ty) {
            let d = self.replace(v, a, b);
            return self.a.v3(o, arr, d, x, y);
        }
        match op {
            FCopysign => {
                let d = self.replace(v, a, b);
                self.copysign(ty, d, x, y);
            }
            Shl | LShr | AShr => {
                let d = self.replace(v, a, b);
                self.every_byte(V31, bits as u8 - 1);
                self.a.v3(AND_V, ALL, V31, V31, y);
                if op != Shl {
                    self.a.v2(NEG, ALL, V31, V31);
                }
                self.a.v3(if op == AShr { SSHL } else { USHL }, arr, d, x, V31);
            }
            Rotl | Rotr => {
                let (t, u) = (self.vec_temp(), self.vec_temp());
                let mut by = y;
                if op == Rotr {
                    self.a.v2(NEG, ALL, u, y);
                    by = u;
                }
                self.every_byte(V31, bits as u8 - 1);
                self.a.v3(AND_V, ALL, V31, V31, by);
                self.a.v3(USHL, arr, t, x, V31);
                self.every_byte(u, bits as u8);
                self.a.v3(SUB_V, ALL, V31, V31, u);
                self.a.v3(USHL, arr, V31, x, V31);
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.v3(ORR_V, ALL, d, t, V31);
            }
            SMulHi | UMulHi if bits < 64 => {
                let t = self.vec_temp();
                let o = if op == SMulHi { SMULL_V } else { UMULL_V };
                let half = Arr::new(arr.size(), false);
                self.a.long3(o, half, V31, x, y);
                if arr.q() != 0 {
                    self.a.long3(o, arr, t, x, y);
                } else {
                    self.a.vmov(t, V31);
                }
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.permute(UZP2, arr.full(), d, V31, t);
            }
            _ if chosen(op).is_some() => {
                self.choose(chosen(op).unwrap(), arr, V31, x, y);
                let d = self.replace(v, a, b);
                self.a.vmov(d, V31);
            }
            _ => self.lane_by_lane(v, op, ty, a, b, x, y),
        }
    }
    fn lane_by_lane(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value, x: Reg, y: Reg) {
        use BinOp::*;
        let size = lane_log2(ty);
        let w = width_of(ty);
        let signed = matches!(op, SDiv | SRem | SMulHi);
        let q = self.gpr_temp();
        for lane in 0..ty.lanes() {
            for (r, s) in [(FAR, x), (TEMP, y)] {
                if signed && size < 2 {
                    self.a.smov(Width::W, size, r, s, lane);
                } else {
                    self.a.umov(size, r, s, lane);
                }
            }
            let mut out = FAR;
            match op {
                Mul => self.a.alu(MUL, w, FAR, FAR, TEMP),
                SMulHi => self.a.wide3(SMULH, FAR, FAR, TEMP),
                UMulHi => self.a.wide3(UMULH, FAR, FAR, TEMP),
                _ => {
                    self.a.alu(if signed { SDIV } else { UDIV }, w, q, FAR, TEMP);
                    out = q;
                    if matches!(op, URem | SRem) {
                        self.a.mul4(MSUB, w, FAR, q, TEMP, FAR);
                        out = FAR;
                    }
                }
            }
            self.a.ins(size, V31, lane, out);
        }
        let d = self.replace(v, a, b);
        self.a.vmov(d, V31);
    }
    pub fn vec_un(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.inf(a).ty;
        if op == MoveMask {
            return self.move_mask(v, a);
        }
        let arr = self.arr(ty);
        let bytes = arr_bytes(arr);
        let size = lane_log2(ty);
        if ty.scalar() == Type::B1 && !matches!(op, Not | Clz | Ctz) || op == Bswap && size == 0 {
            let d = self.take(a, v);
            return self.define(v, d);
        }
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        if ty.scalar() == Type::B1 {
            self.every_byte(V31, 1);
            return self.a.v3(EOR_V, ALL, d, x, V31);
        }
        let turn = [None, Some(REV16_V), Some(REV32_V), Some(REV64)][size as usize];
        let reverse = |s: &mut Self| {
            let from = match turn {
                Some(o) => {
                    s.a.v2(o, bytes, d, x);
                    d
                }
                None => x,
            };
            s.a.v2(RBIT_V, bytes, d, from);
        };
        match op {
            Neg => self.a.v2(NEG, arr, d, x),
            Not => self.a.v2(NOT, bytes, d, x),
            Abs => self.a.v2(ABS, arr, d, x),
            FNeg => self.a.v2(FNEG, arr, d, x),
            FAbs => self.a.v2(FABS, arr, d, x),
            FSqrt => self.a.v2(FSQRT, arr, d, x),
            FFloor => self.a.v2(FRINTM, arr, d, x),
            FCeil => self.a.v2(FRINTP, arr, d, x),
            FTrunc => self.a.v2(FRINTZ, arr, d, x),
            FRound => self.a.v2(FRINTN, arr, d, x),
            Bswap => self.a.v2(turn.unwrap(), bytes, d, x),
            Bitrev => reverse(self),
            Popcnt => {
                self.a.v2(CNT, bytes, d, x);
                for k in 0..size {
                    self.a.v2(UADDLP, Arr::new(k, arr.q() != 0), d, d);
                }
            }
            Clz | Ctz if size < 3 => {
                let from = if op == Ctz {
                    reverse(self);
                    d
                } else {
                    x
                };
                self.a.v2(CLZ_V, arr, d, from);
            }
            Clz | Ctz => {
                for lane in 0..2 {
                    self.a.umov(3, FAR, x, lane);
                    if op == Ctz {
                        self.a.alu2(RBIT, Width::X, FAR, FAR);
                    }
                    self.a.alu2(CLZ, Width::X, FAR, FAR);
                    self.a.ins(3, V31, lane, FAR);
                }
                self.a.vmov(d, V31);
            }
            _ => unreachable!(),
        }
    }
    fn move_mask(&mut self, v: Value, a: Value) {
        let ty = self.inf(a).ty;
        let arr = self.arr(ty);
        let x = self.reg(a);
        let size = ty.scalar_bytes() as usize;
        let t = self.vec_temp();
        if ty.scalar() == Type::B1 {
            self.a.v2(NEG, arr, V31, x);
        } else {
            self.a.v2(CMLT0, arr, V31, x);
        }
        let mut weights = [0u8; 16];
        for lane in 0..ty.lanes() as usize {
            weights[lane * size] = 1 << (lane & 7);
        }
        self.vector_bytes(t, &weights[..ty.bytes().max(8) as usize]);
        self.a.v3(AND_V, ALL, V31, V31, t);
        let mut sum = arr;
        if ty.lanes() == 16 {
            self.a.ext(true, t, V31, V31, 8);
            self.a.permute(ZIP1, Arr::B16, V31, V31, t);
            sum = Arr::H8;
        }
        if sum.size() == 3 || sum == Arr::S2 {
            self.a.v3(ADDP, sum, V31, V31, V31);
        } else {
            self.a.across(ADDV, sum, V31, V31);
        }
        self.release(a);
        let d = self.result(v);
        self.a.fmov(Width::W, d, V31);
    }
    pub fn vec_select(&mut self, v: Value, c: Value, a: Value, b: Value) {
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.take(c, v);
        if self.inf(c).ty.scalar() == Type::B1 {
            self.a.v2(NEG, ALL, d, d);
        }
        self.a.v3(BSL, ALL, d, x, y);
        self.release(a);
        self.release(b);
        self.define(v, d);
    }
    pub fn vec_cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        let (s, t) = (lane_log2(from), lane_log2(to));
        let truth = from.scalar() == Type::B1;
        let x = self.reg(a);
        if matches!(op, SiToFp | UiToFp) && s == 3 && t == 2 {
            let d = self.alloc_for(v);
            for lane in 0..2 {
                self.a.umov(3, FAR, x, lane);
                self.a.from_int(if op == SiToFp { SCVTF_G } else { UCVTF_G }, Width::X, false, V31, FAR);
                self.a.ins_lane(2, d, lane, V31, 0);
            }
            self.release(a);
            return self.define(v, d);
        }
        self.release(a);
        let d = self.result(v);
        let mut cur = x;
        let full = to.bytes() == 16;
        match op {
            Zext | Sext | SiToFp | UiToFp => {
                let signed = matches!(op, Sext | SiToFp);
                if truth && signed {
                    self.a.v2(NEG, ALL, d, cur);
                    cur = d;
                }
                for k in s..t {
                    self.a.v_shl(if signed { SSHLL } else { USHLL }, Arr::new(k, false), d, cur, 0);
                    cur = d;
                }
                if to.is_float() {
                    self.a.v2(if signed { SCVTF } else { UCVTF }, Arr::new(t, full), d, cur);
                } else {
                    self.copy(d, cur, to);
                }
            }
            Trunc => {
                for k in (t..s).rev() {
                    self.a.v2(XTN, Arr::new(k, false), d, cur);
                    cur = d;
                }
                if to.scalar() == Type::B1 {
                    self.every_byte(V31, 1);
                    self.a.v3(AND_V, ALL, d, cur, V31);
                }
            }
            FpExt => self.a.v2(FCVTL, Arr::S2, d, x),
            FpTrunc => self.a.v2(FCVTN, Arr::S2, d, x),
            FpToSi | FpToUi => {
                let signed = op == FpToSi;
                let arr = self.arr(from);
                if to.scalar() == Type::B1 {
                    let one = if signed { -1.0f64 } else { 1.0 };
                    self.a.v_fmov_imm(arr.full(), V31, imm::float64(one.to_bits()).unwrap());
                    let (p, q) = if signed { (V31, x) } else { (x, V31) };
                    self.a.v3(FCMGE, arr, d, p, q);
                    for k in (0..s).rev() {
                        self.a.v2(XTN, Arr::new(k, false), d, d);
                    }
                    self.every_byte(V31, 1);
                    return self.a.v3(AND_V, ALL, d, d, V31);
                }
                let mut size = s;
                if t > s {
                    self.a.v2(FCVTL, Arr::S2, d, cur);
                    cur = d;
                    size = 3;
                }
                let arr = Arr::new(size, from.bytes().max(to.bytes()) == 16);
                self.a.v2(if signed { FCVTZS } else { FCVTZU }, arr, d, cur);
                for k in (t..size).rev() {
                    self.a.v2(if signed { SQXTN } else { UQXTN }, Arr::new(k, false), d, d);
                }
            }
            _ => unreachable!(),
        }
    }
}
