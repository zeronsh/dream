use crate::rv64::*;

impl Integers<Rv64> for CompilerRv<'_> {
    fn bin(&mut self, v: Value, op: BinOp, mut a: Value, mut b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        if op.is_float() {
            return self.fbin(v, op, a, b);
        }
        if op.commutative() && self.inf(a).kind.is_remat() && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        if ty == Type::B1 {
            return self.bin_b1(v, op, a, b);
        }
        let bits = ty.scalar_bits();
        let (word, narrow) = (bits == 32, bits < 32);
        match op {
            Add | Sub | And | Or | Xor | AndNot => {
                if let Some(c) = self.iconst_of(b).map(|c| known_bits(ty, c))
                    && let Some((form, c)) = with_constant(op, word, c)
                {
                    let x = self.reg(a);
                    let d = self.replace(v, a, b);
                    return self.a.rri(form, d, x, c);
                }
                let form = match op {
                    Add if word => ADDW,
                    Add => ADD,
                    Sub if word => SUBW,
                    Sub => SUB,
                    And | AndNot => AND,
                    Or => OR,
                    _ => XOR,
                };
                let x = self.reg(a);
                let mut y = self.reg(b);
                if op == AndNot {
                    self.a.rri(XORI, T, y, -1);
                    y = T;
                }
                let d = self.replace(v, a, b);
                self.a.rrr(form, d, x, y);
            }
            Mul => {
                if let Some(c) = self.iconst_of(b).map(|c| known_bits(ty, c))
                    && c.count_ones() == 1
                {
                    let x = self.reg(a);
                    let d = self.replace(v, a, b);
                    return self.a.shift(if word { SLLIW } else { SLLI }, d, x, c.trailing_zeros());
                }
                let (x, y) = (self.reg(a), self.reg(b));
                let d = self.replace(v, a, b);
                self.a.rrr(if word { MULW } else { MUL }, d, x, y);
            }
            Shl | LShr | AShr => {
                let mut x = self.reg(a);
                if let Some(c) = self.iconst_of(b) {
                    let mut c = c as u32 & (bits - 1);
                    let d = self.replace(v, a, b);
                    if narrow && op != Shl {
                        self.a.shift(SLLI, d, x, 64 - bits);
                        c += 64 - bits;
                        x = d;
                    }
                    let form = match op {
                        Shl if word => SLLIW,
                        Shl => SLLI,
                        LShr if word => SRLIW,
                        LShr => SRLI,
                        _ if word => SRAIW,
                        _ => SRAI,
                    };
                    return self.a.shift(form, d, x, c);
                }
                let mut y = self.reg(b);
                if narrow {
                    if op != Shl {
                        self.extend(T, x, ty, op == AShr);
                        x = T;
                    }
                    self.a.rri(ANDI, U, y, bits as i32 - 1);
                    y = U;
                }
                let d = self.replace(v, a, b);
                let form = match op {
                    Shl if word => SLLW,
                    Shl => SLL,
                    LShr if word => SRLW,
                    LShr => SRL,
                    _ if word => SRAW,
                    _ => SRA,
                };
                self.a.rrr(form, d, x, y);
            }
            Rotl | Rotr => self.rotate(v, op, ty, a, b),
            UDiv | SDiv | URem | SRem => self.divide(v, op, ty, a, b),
            SMin | SMax | UMin | UMax => {
                let (x, y) = (self.reg(a), self.reg(b));
                let (s, t) = self.both_extended(ty, x, y, matches!(op, SMin | SMax));
                let c = match op {
                    SMin => Cnd::Is(BLT, s, t),
                    SMax => Cnd::Is(BLT, t, s),
                    UMin => Cnd::Is(BLTU, s, t),
                    _ => Cnd::Is(BLTU, t, s),
                };
                let d = self.replace(v, a, b);
                self.pick(d, c, x, y);
            }
            SAddSat | SSubSat | UAddSat | USubSat => self.saturate(v, op, ty, a, b),
            SMulHi | UMulHi => {
                let signed = op == SMulHi;
                let (x, y) = (self.reg(a), self.reg(b));
                let d = self.replace(v, a, b);
                if bits == 64 {
                    return self.a.rrr(if signed { MULH } else { MULHU }, d, x, y);
                }
                self.whole_product(T, ty, x, y, signed);
                self.a.shift(SRAI, d, T, bits);
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }
    fn un(&mut self, v: Value, op: UnOp, a: Value) {
        use UnOp::*;
        let ty = self.inf(a).ty;
        if ty.is_float() {
            return self.fun(v, op, a);
        }
        let bits = ty.scalar_bits();
        let word = bits == 32;
        if bits == 1 && !matches!(op, Not | Clz | Ctz) || bits == 8 && op == Bswap {
            let d = self.take(a, v);
            return self.define(v, d);
        }
        let x = self.reg(a);
        self.release(a);
        if bits == 1 {
            let d = self.result(v);
            return self.a.rri(XORI, d, x, 1);
        }
        match op {
            Neg => {
                let d = self.result(v);
                self.a.rrr(if word { SUBW } else { SUB }, d, ZERO, x)
            }
            Not => {
                let d = self.result(v);
                self.a.rri(XORI, d, x, -1)
            }
            Abs => {
                self.extend(T, x, ty, true);
                self.a.shift(SRAI, U, T, 63);
                self.a.rrr(XOR, T, T, U);
                let d = self.result(v);
                self.a.rrr(if word { SUBW } else { SUB }, d, T, U);
            }
            _ => {
                self.count_or_turn(op, ty, x);
                let d = self.result(v);
                self.a.mov(d, T);
            }
        }
    }
    fn cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        match op {
            Bitcast if from.is_gpr() != to.is_gpr() => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                let form = match (to.is_gpr(), from.bytes() == 8) {
                    (true, true) => FMV_X_D,
                    (true, false) => FMV_X_W,
                    (false, true) => FMV_D_X,
                    (false, false) => FMV_W_X,
                };
                self.a.rr(form, d, x);
            }
            Zext | Sext if from != Type::I32 || op == Zext => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.extend(d, x, from, op == Sext);
            }
            Trunc if to == Type::B1 => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.rri(ANDI, d, x, 1);
            }
            Trunc | Exact if to == Type::I32 => {
                let x = self.reg(a);
                self.release(a);
                let d = self.result(v);
                self.a.rri(ADDIW, d, x, 0);
            }
            Bitcast | Sext | Trunc | Exact | PtrToInt | IntToPtr => {
                let d = self.take(a, v);
                self.define(v, d);
            }
            _ => self.float_cast(v, op, from, to, a),
        }
    }
    fn compare(&mut self, mut cc: Cc, mut a: Value, mut b: Value) -> Cnd {
        let ty = self.inf(a).ty;
        if ty == Type::B1 && matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) {
            cc = cc.swap().unsigned();
        }
        if self.inf(a).kind.is_remat() && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
            cc = cc.swap();
        }
        let bits = ty.scalar_bits();
        let narrow = matches!(bits, 8 | 16);
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let mut x = self.reg(a);
        let constant = if self.reg_of(b).is_none() { self.iconst_of(b).map(|c| known_bits(ty, c)) } else { None };
        let y = match constant {
            Some(c) => {
                let c = if narrow && !signed { c & ((1 << bits) - 1) } else { c };
                if narrow {
                    self.extend(T, x, ty, signed);
                    x = T;
                }
                self.constant(c, U)
            }
            None => {
                let y = self.reg(b);
                let both = self.both_extended(ty, x, y, signed);
                x = both.0;
                both.1
            }
        };
        self.release(a);
        self.release(b);
        condition_of(cc, x, y)
    }
    fn truth(&mut self, c: Value) -> Cnd {
        Cnd::Is(BNE, self.reg(c), ZERO)
    }
    fn set_condition(&mut self, v: Value, c: Cnd) {
        let d = self.alloc_for(v);
        match c {
            Cnd::Const(b) => self.a.rri(ADDI, d, ZERO, b as i32),
            Cnd::Is(o @ (BEQ | BNE), x, y) => {
                let mut s = x;
                if y != ZERO {
                    self.a.rrr(XOR, d, x, y);
                    s = d;
                }
                if o == BEQ { self.a.rri(SLTIU, d, s, 1) } else { self.a.rrr(SLTU, d, ZERO, s) }
            }
            Cnd::Is(o, x, y) => {
                self.a.rrr(if matches!(o, BLT | BGE) { SLT } else { SLTU }, d, x, y);
                if matches!(o, BGE | BGEU) {
                    self.a.rri(XORI, d, d, 1);
                }
            }
        }
        self.define(v, d);
    }
    fn select(&mut self, v: Value, c: Value, a: Value, b: Value) {
        if a == b {
            let d = self.take(a, v);
            self.release(b);
            let _ = self.condition(c);
            return self.define(v, d);
        }
        let (x, y) = (self.reg_or_zero(a), self.reg_or_zero(b));
        let k = self.condition(c);
        let d = self.replace(v, a, b);
        self.pick(d, k, x, y);
    }
    fn checked(&mut self, v: Value, op: CkOp, mut a: Value, mut b: Value) -> (Reg, Cnd) {
        let ty = self.inf(a).ty;
        let bits = ty.scalar_bits();
        let word = bits == 32;
        if !matches!(op, CkOp::SSub | CkOp::USub) && self.inf(a).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        let x = self.reg(a);
        let (signed, adds) = (matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul), op.wrapping() == BinOp::Add);
        if op.wrapping() != BinOp::Mul
            && bits >= 32
            && let Some(c) = self.iconst_of(b).map(|c| known_bits(ty, c))
            && imm::fits12(c)
            && c != -2048
        {
            let d = self.replaced(v, a, b);
            self.a.rri(if word { ADDIW } else { ADDI }, d, x, if adds { c } else { -c } as i32);
            let grows = adds == (c >= 0);
            return match (signed, c) {
                (_, 0) => (d, Cnd::Const(false)),
                (true, _) => (d, if grows { Cnd::Is(BLT, d, x) } else { Cnd::Is(BLT, x, d) }),
                (false, _) if adds => (d, Cnd::Is(BLTU, d, x)),
                _ => (d, Cnd::Is(BLTU, x, d)),
            };
        }
        let y = self.reg(b);
        let d = self.replaced(v, a, b);
        if op.wrapping() == BinOp::Mul {
            if bits == 64 {
                self.a.rrr(if signed { MULH } else { MULHU }, T, x, y);
                self.a.rrr(MUL, d, x, y);
                if !signed {
                    return (d, Cnd::Is(BNE, T, ZERO));
                }
                self.a.shift(SRAI, U, d, 63);
                return (d, Cnd::Is(BNE, T, U));
            }
            self.whole_product(T, ty, x, y, signed);
            return self.fits(d, ty, signed);
        }
        let form = if adds { ADD } else { SUB };
        match (bits, signed) {
            (64, true) => {
                self.a.rrr(form, d, x, y);
                if adds {
                    self.a.rrr(SLT, T, d, x);
                    self.a.rrr(SLT, U, y, ZERO);
                } else {
                    self.a.rrr(SLT, T, x, y);
                    self.a.rrr(SLT, U, d, ZERO);
                }
                (d, Cnd::Is(BNE, T, U))
            }
            (32 | 64, false) => {
                self.a.rrr(if word { if adds { ADDW } else { SUBW } } else { form }, d, x, y);
                (d, if adds { Cnd::Is(BLTU, d, x) } else { Cnd::Is(BLTU, x, y) })
            }
            _ => {
                let (s, t) = self.both_extended(ty, x, y, signed);
                self.a.rrr(form, T, s, t);
                self.fits(d, ty, signed)
            }
        }
    }
    fn carry(&mut self, v: Value, subtracts: bool, a: Value, b: Value, c: Value) -> (Reg, Cnd) {
        let (x, y, held) = (self.reg(a), self.reg(b), self.reg(c));
        let d = self.alloc_for(v);
        if subtracts {
            self.a.rrr(SUB, T, x, y);
            self.a.rrr(SLTU, U, x, y);
            self.a.rrr(SUB, d, T, held);
            self.a.rrr(SLTU, T, T, held);
        } else {
            self.a.rrr(ADD, T, x, y);
            self.a.rrr(SLTU, U, T, x);
            self.a.rrr(ADD, d, T, held);
            self.a.rrr(SLTU, T, d, T);
        }
        self.a.rrr(OR, T, T, U);
        self.release(a);
        self.release(b);
        self.release(c);
        (d, Cnd::Is(BNE, T, ZERO))
    }
    fn mul_wide(&mut self, v: Value, signed: bool, a: Value, b: Value) {
        let (x, y) = (self.reg(a), self.reg(b));
        let high = Value(v.0 + 1);
        let lo = self.alloc_for(v);
        let hi = self.alloc_for(high);
        if self.inf(high).uses != 0 {
            self.a.rrr(if signed { MULH } else { MULHU }, hi, x, y);
        }
        if self.inf(v).uses != 0 {
            self.a.rrr(MUL, lo, x, y);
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

fn with_constant(op: BinOp, word: bool, c: i64) -> Option<(Rri, i32)> {
    let add = if word { ADDIW } else { ADDI };
    let (form, c) = match op {
        BinOp::Add => (add, c),
        BinOp::Sub => (add, c.wrapping_neg()),
        BinOp::And => (ANDI, c),
        BinOp::AndNot => (ANDI, !c),
        BinOp::Or => (ORI, c),
        _ => (XORI, c),
    };
    imm::fits12(c).then_some((form, c as i32))
}

impl CompilerRv<'_> {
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
    fn reg_or_zero(&mut self, v: Value) -> Reg {
        if self.iconst_of(v).is_some_and(|c| known_bits(self.inf(v).ty, c) == 0) && self.reg_of(v).is_none() { ZERO } else { self.reg(v) }
    }
    pub fn constant(&mut self, c: i64, t: Reg) -> Reg {
        if c == 0 {
            return ZERO;
        }
        self.a.mov_imm(t, c);
        t
    }
    pub fn extend(&mut self, d: Reg, x: Reg, ty: Type, signed: bool) {
        match (ty.scalar_bits(), signed) {
            (64, _) | (32, true) | (1, false) => self.copy(d, x, ty),
            (1, true) => self.a.rrr(SUB, d, ZERO, x),
            (8, false) => self.a.rri(ANDI, d, x, 255),
            (bits, _) => {
                self.a.shift(SLLI, d, x, 64 - bits);
                self.a.shift(if signed { SRAI } else { SRLI }, d, d, 64 - bits);
            }
        }
    }
    fn both_extended(&mut self, ty: Type, x: Reg, y: Reg, signed: bool) -> (Reg, Reg) {
        if !matches!(ty.scalar_bits(), 8 | 16) {
            return (x, y);
        }
        self.extend(T, x, ty, signed);
        self.extend(U, y, ty, signed);
        (T, U)
    }
    pub fn pick(&mut self, d: Reg, c: Cnd, x: Reg, y: Reg) {
        let (o, s, t) = match c {
            Cnd::Const(b) => return self.set(d, if b { x } else { y }),
            Cnd::Is(o, s, t) => (o, s, t),
        };
        let done = self.a.label();
        if d == y && d != x {
            self.a.branch(o.negate(), s, t, done);
            self.set(d, x);
        } else if d == x || d != s && d != t {
            self.set(d, x);
            self.a.branch(o, s, t, done);
            self.set(d, y);
        } else {
            let first = self.a.label();
            self.a.branch(o, s, t, first);
            self.set(d, y);
            self.a.j(done);
            self.a.bind(first);
            self.set(d, x);
        }
        self.a.bind(done);
    }
    fn set(&mut self, d: Reg, s: Reg) {
        match s {
            _ if d == s => {}
            ZERO if d.is_float() => self.a.rr(FMV_D_X, d, ZERO),
            _ => self.copy_whole(d, s, true),
        }
    }
    fn whole_product(&mut self, d: Reg, ty: Type, x: Reg, y: Reg, signed: bool) {
        if ty.scalar_bits() == 32 && !signed {
            self.a.shift(SLLI, T, x, 32);
            self.a.shift(SLLI, U, y, 32);
            return self.a.rrr(MULHU, d, T, U);
        }
        let (s, t) = self.both_extended(ty, x, y, signed);
        self.a.rrr(MUL, d, s, t);
    }
    fn fits(&mut self, d: Reg, ty: Type, signed: bool) -> (Reg, Cnd) {
        if signed || ty.scalar_bits() != 32 {
            if ty.scalar_bits() == 32 { self.a.rri(ADDIW, d, T, 0) } else { self.extend(d, T, ty, signed) }
            return (d, Cnd::Is(BNE, d, T));
        }
        self.a.rri(ADDIW, d, T, 0);
        self.a.shift(SRLI, T, T, 32);
        (d, Cnd::Is(BNE, T, ZERO))
    }
    fn bin_b1(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let form = match op {
            Add | Sub | Xor => XOR,
            Mul | And | UMin | SMax => AND,
            Or | UMax | SMin | UAddSat | SAddSat => OR,
            AndNot | USubSat | SSubSat => {
                let (x, y) = (self.reg(a), self.reg(b));
                self.a.rri(XORI, T, y, 1);
                let d = self.replace(v, a, b);
                return self.a.rrr(AND, d, x, T);
            }
            URem | SRem | SMulHi | UMulHi => {
                let d = self.replace(v, a, b);
                return self.a.mov(d, ZERO);
            }
            _ => {
                let d = self.take(a, v);
                self.release(b);
                return self.define(v, d);
            }
        };
        let (x, y) = (self.reg(a), self.reg(b));
        let d = self.replace(v, a, b);
        self.a.rrr(form, d, x, y);
    }
    fn saturate(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let bits = ty.scalar_bits();
        let (x, y) = (self.reg(a), self.reg(b));
        let d = self.replaced(v, a, b);
        let adds = matches!(op, SAddSat | UAddSat);
        let done = self.a.label();
        let form = match (bits, adds) {
            (32, true) if op == UAddSat => ADDW,
            (32, false) if op == USubSat => SUBW,
            (_, true) => ADD,
            _ => SUB,
        };
        if op == UAddSat && bits >= 32 {
            self.a.rrr(form, d, x, y);
            self.a.branch(BGEU, d, x, done);
            self.a.rri(ADDI, d, ZERO, -1);
        } else if op == SAddSat && bits == 64 || op == SSubSat && bits == 64 {
            self.a.rrr(form, d, x, y);
            self.a.rrr(XOR, T, x, d);
            self.a.rrr(XOR, U, y, if adds { d } else { x });
            self.a.rrr(AND, T, T, U);
            self.a.branch(BGE, T, ZERO, done);
            self.a.shift(SRAI, d, x, 63);
            self.a.mov_imm(T, i64::MAX);
            self.a.rrr(XOR, d, d, T);
        } else {
            let signed = matches!(op, SAddSat | SSubSat);
            let (s, t) = self.both_extended(ty, x, y, signed);
            let within = if op == USubSat { Cnd::Is(BGEU, s, t) } else { Cnd::Const(true) };
            let end = self.a.label();
            if op == USubSat {
                self.a.mov(d, ZERO);
                self.jump_if(within.negate(), end);
            }
            self.a.rrr(form, d, s, t);
            self.a.bind(end);
            if signed {
                self.clamp(d, -1 << (bits - 1), BLT);
                self.clamp(d, (1 << (bits - 1)) - 1, BGE);
            } else if adds {
                self.clamp(d, (1 << bits) - 1, BGE);
            }
        }
        self.a.bind(done);
        self.define(v, d);
    }
    pub fn clamp(&mut self, d: Reg, limit: i64, beyond: Branch) {
        let within = self.a.label();
        self.a.mov_imm(T, limit);
        self.a.branch(beyond.negate(), d, T, within);
        self.a.mov(d, T);
        self.a.bind(within);
    }
    fn rotate(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        let bits = ty.scalar_bits();
        let left = op == BinOp::Rotl;
        let x = self.reg(a);
        if let Some(c) = self.iconst_of(b) {
            let c = (if left { c.wrapping_neg() } else { c }) as u32 & (bits - 1);
            let d = self.replace(v, a, b);
            if c == 0 {
                return self.copy(d, x, ty);
            }
            let (down, up) = if bits == 32 { (SRLIW, SLLIW) } else { (SRLI, SLLI) };
            let mut s = x;
            if bits < 32 {
                self.extend(T, x, ty, false);
                s = T;
            }
            self.a.shift(up, U, s, bits - c);
            self.a.shift(down, T, s, c);
            return self.a.rrr(OR, d, T, U);
        }
        let y = self.reg(b);
        let d = self.replaced(v, a, b);
        if bits >= 32 {
            let (up, down) = if bits == 32 { (SLLW, SRLW) } else { (SLL, SRL) };
            let (with, against) = if left { (up, down) } else { (down, up) };
            self.a.rrr(SUB, T, ZERO, y);
            self.a.rrr(against, T, x, T);
            self.a.rrr(with, U, x, y);
            self.a.rrr(OR, d, T, U);
        } else {
            self.extend(T, x, ty, false);
            self.a.shift(SLLI, U, T, bits);
            self.a.rrr(OR, T, T, U);
            let mut by = y;
            if left {
                self.a.rrr(SUB, U, ZERO, y);
                by = U;
            }
            self.a.rri(ANDI, U, by, bits as i32 - 1);
            self.a.rrr(SRL, d, T, U);
        }
        self.define(v, d);
    }
    fn divide(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let bits = ty.scalar_bits();
        let word = bits == 32;
        let signed = matches!(op, SDiv | SRem);
        let x = self.reg(a);
        if let Some(c) = self.iconst_of(b)
            && !signed
        {
            let c = c as u64 & (u64::MAX >> (64 - bits));
            if c.is_power_of_two() {
                let d = self.replace(v, a, b);
                let by = c.trailing_zeros();
                if op == UDiv {
                    if word && by != 0 {
                        return self.a.shift(SRLIW, d, x, by);
                    }
                    let mut s = x;
                    if bits < 32 {
                        self.extend(d, x, ty, false);
                        s = d;
                    }
                    return if by == 0 { self.copy(d, s, ty) } else { self.a.shift(SRLI, d, s, by) };
                }
                if by == 0 {
                    return self.a.mov(d, ZERO);
                }
                self.a.shift(SLLI, d, x, 64 - by);
                return self.a.shift(SRLI, d, d, 64 - by);
            }
        }
        let y = self.reg(b);
        let (s, t) = self.both_extended(ty, x, y, signed);
        let d = self.replace(v, a, b);
        let form = match (op, word) {
            (UDiv, true) => DIVUW,
            (UDiv, false) => DIVU,
            (SDiv, true) => DIVW,
            (SDiv, false) => DIV,
            (URem, true) => REMUW,
            (URem, false) => REMU,
            (_, true) => REMW,
            _ => REM,
        };
        self.a.rrr(form, d, s, t);
    }
}
