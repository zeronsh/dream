use crate::a64::*;

impl Integers<A64> for Compiler64<'_> {
    fn bin(&mut self, v: Value, op: BinOp, mut a: Value, mut b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        if ty.is_vector() {
            return self.vec_bin(v, op, a, b);
        }
        if op.is_float() {
            return self.fbin(v, op, a, b);
        }
        if op.commutative() && self.inf(a).kind.is_remat() && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        if ty == Type::B1 {
            return self.bin_b1(v, op, a, b);
        }
        let w = width_of(ty);
        let bits = ty.scalar_bits();
        let narrow = bits < 32;
        match op {
            Add | Sub => {
                if let Some(c) = self.iconst_of(b)
                    && let Some((alu, field)) = add_field(w, if op == Sub { c.wrapping_neg() } else { c })
                {
                    let x = self.reg(a);
                    let d = self.replace(v, a, b);
                    return self.a.alu_imm12(alu, w, d, x, field);
                }
                self.alu(v, if op == Add { ADD } else { SUB }, w, a, b);
            }
            And | Or | Xor | AndNot => {
                if let Some(c) = self.iconst_of(b)
                    && let Some(field) = imm::logical(masked(if op == AndNot { !c } else { c }, w), w.bits())
                {
                    let x = self.reg(a);
                    let d = self.replace(v, a, b);
                    return self.a.logic_field(logic_op(op, false), w, d, x, field);
                }
                self.alu(v, logic_op(op, true), w, a, b);
            }
            Mul => {
                if let Some(c) = self.iconst_of(b) {
                    let c = masked(c, w);
                    if c.is_power_of_two() {
                        let x = self.reg(a);
                        let d = self.replace(v, a, b);
                        return self.a.lsl(w, d, x, c.trailing_zeros());
                    }
                    if c > 2 && (c - 1).is_power_of_two() {
                        let x = self.reg(a);
                        let d = self.replace(v, a, b);
                        return self.a.alu_shift(ADD, w, d, x, x, Shift::Lsl, (c - 1).trailing_zeros());
                    }
                }
                self.alu(v, MUL, w, a, b);
            }
            Shl | LShr | AShr => {
                if let Some(c) = self.iconst_of(b) {
                    let c = c as u32 & (bits - 1);
                    let x = self.reg(a);
                    let d = self.replace(v, a, b);
                    return match op {
                        Shl => self.a.lsl(w, d, x, c),
                        LShr => self.a.field(UBFM, w, d, x, c, bits - c),
                        _ => self.a.field(SBFM, w, d, x, c, bits - c),
                    };
                }
                let y = self.reg(b);
                let x = self.reg(a);
                let d = self.replace(v, a, b);
                let shift = match op {
                    Shl => LSLV,
                    LShr => LSRV,
                    _ => ASRV,
                };
                if narrow {
                    self.a.logic_field(AND, w, FAR, y, imm::logical(bits as u64 - 1, 32).unwrap());
                    self.extend(TEMP, x, ty, op == AShr);
                    return self.a.alu(shift, w, d, TEMP, FAR);
                }
                self.a.alu(shift, w, d, x, y);
            }
            Rotl | Rotr => self.rotate(v, op, ty, a, b),
            UDiv | SDiv | URem | SRem => self.divide(v, op, ty, a, b),
            SMin | SMax | UMin | UMax => {
                let y = self.reg(b);
                let x = self.reg(a);
                self.compare_regs(ty, matches!(op, SMin | SMax), x, y);
                let d = self.replace(v, a, b);
                let c = match op {
                    SMin => Cond::Lt,
                    SMax => Cond::Gt,
                    UMin => Cond::Lo,
                    _ => Cond::Hi,
                };
                self.a.sel(CSEL, w, d, x, y, c);
            }
            SAddSat | SSubSat | UAddSat | USubSat => {
                let y = self.reg(b);
                let x = self.reg(a);
                let alu = if matches!(op, SAddSat | UAddSat) { ADDS } else { SUBS };
                let d = self.replace(v, a, b);
                self.raised(alu, w, bits, FAR, x, y);
                match op {
                    UAddSat => self.a.sel(CSINV, w, FAR, FAR, Reg::ZR, Cond::Lo),
                    USubSat => self.a.sel(CSEL, w, FAR, FAR, Reg::ZR, Cond::Hs),
                    _ => {
                        self.a.asr(w, TEMP, FAR, w.bits() - 1);
                        self.a.logic_field(EOR, w, TEMP, TEMP, imm::logical(1 << (w.bits() - 1), w.bits()).unwrap());
                        self.a.sel(CSEL, w, FAR, TEMP, FAR, Cond::Vs);
                    }
                }
                self.a.lsr(w, d, FAR, w.bits() - bits);
            }
            SMulHi | UMulHi => {
                let signed = op == SMulHi;
                let y = self.reg(b);
                let x = self.reg(a);
                let d = self.replace(v, a, b);
                match bits {
                    64 => self.a.wide3(if signed { SMULH } else { UMULH }, d, x, y),
                    32 => {
                        self.a.wide3(if signed { SMULL } else { UMULL }, d, x, y);
                        self.a.lsr(Width::X, d, d, 32);
                    }
                    _ => {
                        self.extend(FAR, x, ty, signed);
                        self.extend(TEMP, y, ty, signed);
                        self.a.alu(MUL, w, FAR, FAR, TEMP);
                        self.a.lsr(w, d, FAR, bits);
                    }
                }
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }
    fn un(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.inf(a).ty;
        if ty.is_vector() {
            return self.vec_un(v, op, a);
        }
        if ty.is_float() {
            return self.fun(v, op, a);
        }
        let bits = ty.scalar_bits();
        let w = width_of(ty);
        let narrow = bits < 32;
        if bits == 1 && !matches!(op, Not | Clz | Ctz) || bits == 8 && op == Bswap {
            let d = self.take(a, v);
            return self.define(v, d);
        }
        let x = self.reg(a);
        self.release(a);
        let d = self.result(v);
        if bits == 1 {
            return self.a.logic_field(EOR, w, d, x, imm::logical(1, 32).unwrap());
        }
        match op {
            Neg => self.a.alu(SUB, w, d, Reg::ZR, x),
            Not => self.a.alu(ORN, w, d, Reg::ZR, x),
            Abs => {
                let mut s = x;
                if narrow {
                    self.extend(FAR, x, ty, true);
                    s = FAR;
                }
                self.a.alu_imm12(SUBS, w, Reg::ZR, s, 0);
                self.a.sel(CSNEG, w, d, s, s, Cond::Pl);
            }
            Clz if narrow => {
                self.a.lsl(w, FAR, x, 32 - bits);
                self.a.logic_field(ORR, w, FAR, FAR, imm::logical(1 << (31 - bits), 32).unwrap());
                self.a.alu2(CLZ, w, d, FAR);
            }
            Clz => self.a.alu2(CLZ, w, d, x),
            Ctz => {
                let mut s = x;
                if narrow {
                    self.a.logic_field(ORR, w, FAR, x, imm::logical(1 << bits, 32).unwrap());
                    s = FAR;
                }
                self.a.alu2(RBIT, w, d, s);
                self.a.alu2(CLZ, w, d, d);
            }
            Popcnt => {
                let mut s = x;
                if narrow {
                    self.extend(FAR, x, ty, false);
                    s = FAR;
                }
                self.a.fmov(w, V31, s);
                self.a.v2(CNT, Arr::B8, V31, V31);
                self.a.across(ADDV, Arr::B8, V31, V31);
                self.a.fmov(Width::W, d, V31);
            }
            Bswap if bits == 16 => self.a.alu2(REV16, w, d, x),
            Bswap => self.a.rev(w, d, x),
            Bitrev => {
                self.a.alu2(RBIT, w, d, x);
                if narrow {
                    self.a.lsr(w, d, d, 32 - bits);
                }
            }
            _ => unreachable!(),
        }
    }
    fn cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        if op == Bitcast {
            if from.is_gpr() == to.is_gpr() {
                let d = self.take(a, v);
                return self.define(v, d);
            }
            let x = self.reg(a);
            self.release(a);
            let d = self.result(v);
            return self.a.fmov(if from.bytes() == 8 { Width::X } else { Width::W }, d, x);
        }
        if from.is_vector() {
            return self.vec_cast(v, op, to, a);
        }
        match op {
            Zext | Sext => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.extend(d, x, from, op == Sext);
            }
            Trunc if to == Type::B1 => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.logic_field(AND, Width::W, d, x, imm::logical(1, 32).unwrap());
            }
            Trunc | Exact | PtrToInt | IntToPtr => {
                let d = self.take(a, v);
                self.define(v, d);
            }
            _ => self.float_cast(v, op, from, to, a),
        }
    }
    fn compare(&mut self, mut cc: Cc, mut a: Value, mut b: Value) -> Cnd {
        let ty = self.inf(a).ty;
        if ty == Type::B1 && matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) {
            cc = cc.swap();
        }
        let bits = ty.scalar_bits();
        let w = width_of(ty);
        if self.inf(a).kind.is_remat() && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
            cc = cc.swap();
        }
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let c = self.iconst_of(b).map(|c| match (bits, signed && bits > 1) {
            (64, _) => c,
            (_, true) => c << (64 - bits) >> (64 - bits),
            _ => c & ((1 << bits) - 1),
        });
        let x = self.reg(a);
        let found = match (c, cc) {
            (Some(0), Cc::Eq | Cc::Ne) => match bits {
                1 => Cnd::Bit { reg: x, bit: 0, set: cc == Cc::Ne },
                8 | 16 => {
                    self.a.logic_field(ANDS, w, Reg::ZR, x, imm::logical((1 << bits) - 1, 32).unwrap());
                    Cnd::Is(cond_of(cc))
                }
                _ => Cnd::Zero { width: w, reg: x, not: cc == Cc::Ne },
            },
            (Some(0), Cc::Slt | Cc::Sge) if bits > 1 => Cnd::Bit { reg: x, bit: bits - 1, set: cc == Cc::Slt },
            (Some(c), _) => {
                let mut s = x;
                if bits < 32 {
                    self.extend(TEMP, x, ty, signed && bits > 1);
                    s = TEMP;
                }
                self.compare_imm(w, s, c);
                Cnd::Is(cond_of(cc))
            }
            (None, _) => {
                let y = self.reg(b);
                self.compare_regs(ty, signed && bits > 1, x, y);
                Cnd::Is(cond_of(cc))
            }
        };
        self.release(a);
        self.release(b);
        found
    }
    fn truth(&mut self, c: Value) -> Cnd {
        Cnd::Bit { reg: self.reg(c), bit: 0, set: true }
    }
    fn set_condition(&mut self, v: Value, c: Cnd) {
        let d = self.alloc_for(v);
        match c {
            Cnd::Const(b) => self.a.movz(Width::W, d, b as u16, 0),
            Cnd::Bit { reg, bit, set } => {
                self.a.field(UBFM, Width::X, d, reg, bit, 1);
                if !set {
                    self.a.logic_field(EOR, Width::W, d, d, imm::logical(1, 32).unwrap());
                }
            }
            c => {
                let Cnd::Is(c) = self.flags(c) else { unreachable!() };
                self.a.cset(d, c);
            }
        }
        self.define(v, d);
    }
    fn select(&mut self, v: Value, c: Value, a: Value, b: Value) {
        if self.inf(c).ty.is_vector() {
            return self.vec_select(v, c, a, b);
        }
        let ty = self.inf(v).ty;
        if a == b {
            let d = self.take(a, v);
            self.release(b);
            let _ = self.condition(c);
            return self.define(v, d);
        }
        let (x, y) = (self.reg_or_zero(a), self.reg_or_zero(b));
        let k = self.condition(c);
        let k = match self.flags(k) {
            Cnd::Is(k) => k,
            Cnd::Const(true) => Cond::Al,
            _ => Cond::Nv,
        };
        let d = self.replace(v, a, b);
        if k >= Cond::Al {
            return self.copy(d, if k == Cond::Al { x } else { y }, ty);
        }
        if ty.is_gpr() {
            self.a.sel(CSEL, width_of(ty), d, x, y, k);
        } else if ty.bytes() <= 8 {
            self.a.fcsel(true, d, x, y, k);
        } else {
            self.a.sel(CSINV, Width::X, FAR, Reg::ZR, Reg::ZR, k.negate());
            self.a.dup(Arr::D2, V31, FAR);
            self.a.v3(BSL, Arr::B16, V31, x, y);
            self.a.vmov(d, V31);
        }
    }
    fn checked(&mut self, v: Value, op: CkOp, mut a: Value, mut b: Value) -> (Reg, Cnd) {
        let ty = self.inf(a).ty;
        let bits = ty.scalar_bits();
        let w = width_of(ty);
        if !matches!(op, CkOp::SSub | CkOp::USub) && self.inf(a).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        let x = self.reg(a);
        match op {
            CkOp::SAdd | CkOp::UAdd | CkOp::SSub | CkOp::USub => {
                let adds = op.wrapping() == BinOp::Add;
                let small = self.iconst_of(b).filter(|_| bits >= 32);
                let field = small.and_then(|c| match op {
                    CkOp::SAdd | CkOp::SSub => add_field(w, if adds { c } else { c.wrapping_neg() }).filter(|_| masked(c, w) != 1 << (bits - 1)),
                    _ => imm::arithmetic(masked(c, w)).map(|f| (if adds { ADD } else { SUB }, f)),
                });
                let y = if field.is_some() { Reg::ZR } else { self.reg(b) };
                let d = self.replaced(v, a, b);
                if let Some((alu, field)) = field {
                    self.a.alu_imm12(if alu == ADD { ADDS } else { SUBS }, w, d, x, field);
                } else {
                    let raised = if bits < 32 { FAR } else { d };
                    self.raised(if adds { ADDS } else { SUBS }, w, bits, raised, x, y);
                    if bits < 32 {
                        self.a.lsr(w, d, FAR, 32 - bits);
                    }
                }
                let c = match op {
                    CkOp::SAdd | CkOp::SSub => Cond::Vs,
                    CkOp::UAdd => Cond::Hs,
                    _ => Cond::Lo,
                };
                (d, Cnd::Is(c))
            }
            CkOp::SMul | CkOp::UMul => {
                let signed = op == CkOp::SMul;
                let y = self.reg(b);
                let d = self.replaced(v, a, b);
                match (bits, signed) {
                    (64, _) => {
                        self.a.wide3(if signed { SMULH } else { UMULH }, TEMP, x, y);
                        self.a.alu(MUL, Width::X, d, x, y);
                        if !signed {
                            return (d, Cnd::Zero { width: Width::X, reg: TEMP, not: true });
                        }
                        self.a.alu_shift(SUBS, Width::X, Reg::ZR, TEMP, d, Shift::Asr, 63);
                    }
                    (32, true) => {
                        self.a.wide3(SMULL, d, x, y);
                        self.a.alu_extend(SUBS, Width::X, Reg::ZR, d, d, Extend::Sxtw, 0);
                    }
                    (32, false) => {
                        self.a.wide3(UMULL, d, x, y);
                        self.a.logic_field(ANDS, Width::X, Reg::ZR, d, imm::logical(!0 << 32, 64).unwrap());
                    }
                    _ => {
                        self.extend(FAR, x, ty, signed);
                        self.extend(TEMP, y, ty, signed);
                        self.a.alu(MUL, Width::W, d, FAR, TEMP);
                        let e = match (bits, signed) {
                            (8, true) => Extend::Sxtb,
                            (8, false) => Extend::Uxtb,
                            (_, true) => Extend::Sxth,
                            (_, false) => Extend::Uxth,
                        };
                        self.a.alu_extend(SUBS, Width::W, Reg::ZR, d, d, e, 0);
                    }
                }
                (d, Cnd::Is(Cond::Ne))
            }
        }
    }
    fn carry(&mut self, v: Value, subtracts: bool, a: Value, b: Value, c: Value) -> (Reg, Cnd) {
        let (x, y, held) = (self.reg(a), self.reg(b), self.reg(c));
        let d = self.alloc_for(v);
        self.a.field(UBFM, Width::W, FAR, held, 0, 1);
        if subtracts {
            self.a.alu(SUBS, Width::W, Reg::ZR, Reg::ZR, FAR);
        } else {
            self.a.alu_imm12(SUBS, Width::W, Reg::ZR, FAR, imm::arithmetic(1).unwrap());
        }
        self.a.alu(if subtracts { SBCS } else { ADCS }, Width::X, d, x, y);
        self.release(a);
        self.release(b);
        self.release(c);
        (d, Cnd::Is(if subtracts { Cond::Lo } else { Cond::Hs }))
    }
    fn mul_wide(&mut self, v: Value, signed: bool, a: Value, b: Value) {
        let (x, y) = (self.reg(a), self.reg(b));
        let high = Value(v.0 + 1);
        let lo = self.alloc_for(v);
        let hi = self.alloc_for(high);
        if self.inf(v).uses != 0 {
            self.a.alu(MUL, Width::X, lo, x, y);
        }
        if self.inf(high).uses != 0 {
            self.a.wide3(if signed { SMULH } else { UMULH }, hi, x, y);
        }
        self.release(a);
        self.release(b);
        self.define(v, lo);
        self.define(high, hi);
    }
    #[inline]
    fn defers_address(&self, v: Value, index: Value, scale: u32) -> bool {
        let i = self.inf(v);
        if i.flags & ESCAPES != 0 {
            return false;
        }
        index.is_none() || self.inf(index).kind == Kind::Iconst || i.uses == 1 && scale.is_power_of_two()
    }
    fn address(&mut self, v: Value, base: Value, index: Value, scale: u32, disp: i32, _: InstId) {
        let t = self.address_parts(base, index, scale, disp as i64);
        self.release(base);
        if index.is_some() {
            self.release(index);
        }
        let d = self.result(v);
        self.finish_address(d, t);
    }
}

pub fn masked(c: i64, w: Width) -> u64 {
    if w == Width::W { c as u32 as u64 } else { c as u64 }
}
fn add_field(w: Width, c: i64) -> Option<(Alu, u32)> {
    let c = if w == Width::W { c as i32 as i64 } else { c };
    if let Some(field) = imm::arithmetic(c as u64) {
        return Some((ADD, field));
    }
    imm::arithmetic(c.wrapping_neg() as u64).map(|field| (SUB, field))
}
fn logic_op(op: BinOp, registers: bool) -> Alu {
    match op {
        BinOp::And => AND,
        BinOp::Or => ORR,
        BinOp::Xor => EOR,
        _ if registers => BIC,
        _ => AND,
    }
}

impl Compiler64<'_> {
    #[inline]
    pub fn replace(&mut self, v: Value, a: Value, b: Value) -> Reg {
        self.release(a);
        self.release(b);
        self.result(v)
    }
    pub fn replaced(&mut self, v: Value, a: Value, b: Value) -> Reg {
        let d = self.alloc_for(v);
        self.release(a);
        self.release(b);
        d
    }
    #[inline]
    fn alu(&mut self, v: Value, op: Alu, w: Width, a: Value, b: Value) {
        let x = self.reg(a);
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        self.a.alu(op, w, d, x, y);
    }
    fn reg_or_zero(&mut self, v: Value) -> Reg {
        if self.iconst_of(v) == Some(0) && self.reg_of(v).is_none() { Reg::ZR } else { self.reg(v) }
    }
    #[inline]
    pub fn extend(&mut self, d: Reg, x: Reg, ty: Type, signed: bool) {
        match (ty.scalar_bits(), signed) {
            (64, _) => self.copy(d, x, ty),
            (32, false) => self.a.mov(Width::W, d, x),
            (1, false) => self.a.logic_field(AND, Width::W, d, x, imm::logical(1, 32).unwrap()),
            (bits, false) => self.a.field(UBFM, Width::W, d, x, 0, bits),
            (bits, true) => self.a.field(SBFM, Width::X, d, x, 0, bits),
        }
    }
    pub fn compare_imm(&mut self, w: Width, x: Reg, c: i64) {
        match add_field(w, c) {
            Some((ADD, field)) => self.a.alu_imm12(SUBS, w, Reg::ZR, x, field),
            Some((_, field)) => self.a.alu_imm12(ADDS, w, Reg::ZR, x, field),
            None => {
                self.a.mov_imm(FAR, masked(c, w));
                self.a.alu(SUBS, w, Reg::ZR, x, FAR);
            }
        }
    }
    pub fn add_imm(&mut self, w: Width, d: Reg, x: Reg, c: i64, t: Reg) {
        match add_field(w, c) {
            Some((op, field)) => self.a.alu_imm12(op, w, d, x, field),
            None => {
                self.a.mov_imm(t, masked(c, w));
                self.a.alu(ADD, w, d, x, t);
            }
        }
    }
    pub fn compare_regs(&mut self, ty: Type, signed: bool, x: Reg, y: Reg) {
        let bits = ty.scalar_bits();
        if bits >= 32 {
            return self.a.alu(SUBS, width_of(ty), Reg::ZR, x, y);
        }
        self.extend(FAR, x, ty, signed);
        let e = match (bits, signed) {
            (16, true) => Extend::Sxth,
            (16, false) => Extend::Uxth,
            (_, true) => Extend::Sxtb,
            (_, false) => Extend::Uxtb,
        };
        self.a.alu_extend(SUBS, Width::W, Reg::ZR, FAR, y, e, 0);
    }
    fn raised(&mut self, op: Alu, w: Width, bits: u32, d: Reg, x: Reg, y: Reg) {
        if bits >= 32 {
            return self.a.alu(op, w, d, x, y);
        }
        self.a.lsl(w, FAR, x, 32 - bits);
        self.a.alu_shift(op, w, d, FAR, y, Shift::Lsl, 32 - bits);
    }
    fn bin_b1(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let alu = match op {
            Add | Sub | Xor => EOR,
            Mul | And | UMin | SMax => AND,
            Or | UMax | SMin | UAddSat | SAddSat => ORR,
            AndNot | USubSat | SSubSat => BIC,
            URem | SRem | SMulHi | UMulHi => {
                let d = self.replace(v, a, b);
                return self.a.movz(Width::W, d, 0, 0);
            }
            _ => {
                let d = self.take(a, v);
                self.release(b);
                return self.define(v, d);
            }
        };
        self.alu(v, alu, Width::W, a, b);
    }
    fn rotate(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        let bits = ty.scalar_bits();
        let w = width_of(ty);
        let left = op == BinOp::Rotl;
        let x = self.reg(a);
        if let Some(c) = self.iconst_of(b) {
            let c = (if left { c.wrapping_neg() } else { c }) as u32 & (bits - 1);
            let d = self.replace(v, a, b);
            if bits >= 32 {
                return self.a.extr(w, d, x, x, c);
            }
            self.doubled(ty, x);
            return self.a.lsr(w, d, TEMP, c);
        }
        let y = self.reg(b);
        let d = self.replace(v, a, b);
        let mut by = y;
        if left {
            self.a.alu(SUB, Width::W, FAR, Reg::ZR, y);
            by = FAR;
        }
        if bits >= 32 {
            return self.a.alu(RORV, w, d, x, by);
        }
        self.a.logic_field(AND, w, FAR, by, imm::logical(bits as u64 - 1, 32).unwrap());
        self.doubled(ty, x);
        self.a.alu(LSRV, w, d, TEMP, FAR);
    }
    fn doubled(&mut self, ty: Type, x: Reg) {
        self.extend(TEMP, x, ty, false);
        self.a.alu_shift(ORR, Width::W, TEMP, TEMP, TEMP, Shift::Lsl, ty.scalar_bits());
    }
    fn divide(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let bits = ty.scalar_bits();
        let w = width_of(ty);
        let signed = matches!(op, SDiv | SRem);
        let mut x = self.reg(a);
        if let Some(c) = self.iconst_of(b)
            && !signed
        {
            let c = c as u64 & (u64::MAX >> (64 - bits));
            if c.is_power_of_two() {
                let d = self.replace(v, a, b);
                let by = c.trailing_zeros();
                return match (op, by) {
                    (UDiv, _) => self.a.field(UBFM, w, d, x, by, bits - by),
                    (_, 0) => self.a.movz(Width::W, d, 0, 0),
                    _ => self.a.field(UBFM, w, d, x, 0, by),
                };
            }
        }
        let mut y = self.reg(b);
        let d = self.replaced(v, a, b);
        if bits < 32 {
            self.extend(FAR, x, ty, signed);
            self.extend(TEMP, y, ty, signed);
            (x, y) = (FAR, TEMP);
        }
        self.a.alu(if signed { SDIV } else { UDIV }, w, d, x, y);
        if matches!(op, URem | SRem) {
            self.a.mul4(MSUB, w, d, d, y, x);
        }
        self.define(v, d);
    }
}
