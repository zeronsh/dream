use crate::analyze::*;
use crate::machine::*;
use crate::x64::*;
use dream_ir::*;
use dream_x64::*;
use dream_x64::Mem;

impl Integers<X64> for Compiler64<'_> {
    fn bin(&mut self, v: Value, op: BinOp, mut a: Value, mut b: Value) {
        use BinOp::*;
        let ty = self.inf(v).ty;
        if ty.is_vector() {
            return self.vec_bin(v, op, a, b);
        }
        if op.is_float() {
            return self.fbin(v, op, a, b);
        }
        if op.commutative() && (self.inf(a).kind.is_remat() || self.inf(a).kind == Kind::Load) && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        if ty == Type::B1 {
            return self.bin_b1(v, op, a, b);
        }
        let sz = Sz::of(ty);
        let w = sz.at_least_d();
        let bits = ty.scalar_bits();
        match op {
            Add => self.add(v, w, a, b),
            Sub => match self.iconst_of(b) {
                Some(c) if c != i32::MIN as i64 && c as i32 as i64 == c => self.add_imm(v, w, a, b, -c as i32),
                _ => self.alu(v, Alu::Sub, w, a, b),
            },
            And => self.alu(v, Alu::And, w, a, b),
            Or => self.alu(v, Alu::Or, w, a, b),
            Xor => self.alu(v, Alu::Xor, w, a, b),
            AndNot => {
                if let Some(c) = self.iconst_of(b)
                    && !c == !c as i32 as i64
                {
                    let d = self.take(a, v);
                    self.a.alu_imm(Alu::And, w, d, !c as i32);
                    self.release(b);
                    return self.define(v, d);
                }
                if self.before_avx {
                    return self.without_bits(v, w, a, b);
                }
                let rb = self.reg(b);
                let ra = self.rm(a);
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.bmi3(vop::ANDN, w, d, rb, ra);
            }
            Mul => self.mul(v, w, a, b),
            Shl | LShr | AShr => self.shift(v, op, ty, a, b),
            Rotl | Rotr => {
                if let Some(c) = self.iconst_of(b) {
                    let c = c as u32 & (bits - 1);
                    let right = if op == Rotr { c } else { (bits - c) & (bits - 1) };
                    if bits >= 32 && !self.before_avx {
                        let ra = self.rm(a);
                        self.release(a);
                        self.release(b);
                        let d = self.result(v);
                        self.a.rorx(w, d, ra, right as u8);
                        return;
                    }
                    let d = self.take(a, v);
                    if right != 0 {
                        self.a.shift_imm(Shift::Ror, sz, d, right as u8);
                    }
                    self.release(b);
                    return self.define(v, d);
                }
                self.into_fixed(b, Reg::RCX);
                let d = self.take(a, v);
                self.a.shift_cl(if op == Rotl { Shift::Rol } else { Shift::Ror }, sz, d);
                self.release(b);
                self.define(v, d);
            }
            UDiv | SDiv | URem | SRem => self.divide(v, op, ty, a, b),
            SMin | SMax | UMin | UMax => {
                let rb = self.reg(b);
                let d = if a == b { rb } else { self.take(a, v) };
                if a == b {
                    let ty = self.inf(a).ty;
                    self.release(a);
                    self.release(b);
                    let d = self.result(v);
                    return self.copy(d, rb, ty);
                }
                self.a.alu(Alu::Cmp, sz, d, rb);
                let cc = match op {
                    SMin => Cond::G,
                    SMax => Cond::L,
                    UMin => Cond::A,
                    _ => Cond::B,
                };
                self.a.cmov(cc, w, d, rb);
                self.release(b);
                self.define(v, d);
            }
            SAddSat | SSubSat => {
                let rb = self.reg(b);
                let d = self.take(a, v);
                let t = self.gpr_temp();
                if bits < 32 {
                    self.a.movsx(sz, Sz::D, t, d);
                    self.a.shift_imm(Shift::Sar, Sz::D, t, 31);
                } else {
                    self.a.mov(w, t, d);
                    self.a.shift_imm(Shift::Sar, w, t, bits as u8 - 1);
                }
                if bits < 64 {
                    self.a.alu_imm(Alu::Xor, Sz::D, t, (u32::MAX >> (33 - bits)) as i32);
                } else {
                    self.a.bt_imm(Bt::Flip, Sz::Q, t, 63);
                    self.a.unary(Un1::Not, Sz::Q, t);
                }
                self.a.alu(if op == SAddSat { Alu::Add } else { Alu::Sub }, sz, d, rb);
                self.a.cmov(Cond::O, w, d, t);
                self.release(b);
                self.define(v, d);
            }
            UAddSat | USubSat => {
                let o = self.opnd(b);
                let d = self.take(a, v);
                let t = self.gpr_temp();
                self.a.mov_imm(t, if op == UAddSat { -1 } else { 0 });
                self.alu_op(if op == UAddSat { Alu::Add } else { Alu::Sub }, sz, d, o);
                self.a.cmov(Cond::B, w, d, t);
                self.release(b);
                self.define(v, d);
            }
            SMulHi | UMulHi => {
                let signed = op == SMulHi;
                if bits == 64 {
                    self.into_fixed(a, Reg::RAX);
                    self.claim(Reg::RDX);
                    let o = self.rm(b);
                    self.a.unary(if signed { Un1::Imul } else { Un1::Mul }, Sz::Q, o);
                    self.release(a);
                    self.release(b);
                    return self.define(v, Reg::RDX);
                }
                let x = self.extended(a, signed);
                let y = self.extended(b, signed);
                self.a.imul(Sz::Q, x, y);
                self.a.shift_imm(Shift::Shr, Sz::Q, x, bits as u8);
                self.release(a);
                self.release(b);
                self.define(v, x);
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
        let sz = Sz::of(ty);
        let w = sz.at_least_d();
        if ty == Type::B1 {
            let d = self.take(a, v);
            if matches!(op, Not | Clz | Ctz) {
                self.a.alu_imm(Alu::Xor, Sz::D, d, 1);
            }
            return self.define(v, d);
        }
        match op {
            Neg | Not => {
                let d = self.take(a, v);
                self.a.unary(if op == Neg { Un1::Neg } else { Un1::Not }, w, d);
                self.define(v, d);
            }
            Abs => {
                let x = if bits < 32 { self.extended(a, true) } else { self.reg(a) };
                let t = self.gpr_temp();
                self.a.mov(w, t, x);
                self.a.unary(Un1::Neg, w, t);
                self.a.cmov(Cond::S, w, t, x);
                self.release(a);
                self.define(v, t);
            }
            Clz | Ctz | Popcnt => {
                let x = if bits < 32 { Rm::R(self.extended(a, false)) } else { self.rm(a) };
                self.release(a);
                if op == Ctz && bits < 32 {
                    let Rm::R(t) = x else { unreachable!() };
                    self.a.bt_imm(Bt::Set, Sz::D, t, bits as u8);
                }
                let never_found = (self.before_avx && op != Popcnt).then(|| self.gpr_temp());
                let d = if never_found.is_some() {
                    let d = self.alloc_for(v);
                    self.define(v, d);
                    d
                } else {
                    self.result(v)
                };
                match op {
                    Clz => {
                        if let Some(t) = never_found { self.bit_search(true, w, d, x, t) } else { self.a.lzcnt(w, d, x) }
                        if bits < 32 {
                            self.a.alu_imm(Alu::Sub, Sz::D, d, 32 - bits as i32);
                        }
                    }
                    Ctz => {
                        if let Some(t) = never_found { self.bit_search(false, w, d, x, t) } else { self.a.tzcnt(w, d, x) }
                    }
                    _ => self.a.popcnt(w, d, x),
                }
            }
            Bswap => {
                let d = self.take(a, v);
                match bits {
                    8 => {}
                    16 => self.a.shift_imm(Shift::Rol, Sz::W, d, 8),
                    _ => self.a.bswap(w, d),
                }
                self.define(v, d);
            }
            Bitrev => {
                let d = self.take(a, v);
                self.reverse_bits(d, w);
                if bits < 32 {
                    self.a.shift_imm(Shift::Shr, Sz::D, d, 32 - bits as u8);
                }
                self.define(v, d);
            }
            _ => unreachable!(),
        }
    }
    fn cast(&mut self, v: Value, op: CastOp, to: Type, a: Value) {
        use CastOp::*;
        let from = self.inf(a).ty;
        if op == Bitcast {
            return self.bitcast(v, to, a);
        }
        if from.is_vector() {
            return self.vec_cast(v, op, to, a);
        }
        match op {
            Zext | Sext => {
                if let Some(r) = self.reg_of(a)
                    && op == Zext
                {
                    self.release(a);
                    let d = self.result(v);
                    return self.a.movzx(Sz::of(from), d, r);
                }
                let signed = op == Sext;
                if from == Type::B1 || self.inf(a).kind == Kind::Iconst {
                    let t = self.extended(a, signed);
                    self.release(a);
                    return self.define(v, t);
                }
                let o = self.rm(a);
                self.release(a);
                let d = self.result(v);
                if signed {
                    self.a.movsx(Sz::of(from), Sz::of(to).at_least_d(), d, o);
                } else {
                    self.a.movzx(Sz::of(from), d, o);
                }
            }
            Trunc | Exact => {
                let d = self.take(a, v);
                if to == Type::B1 {
                    self.a.alu_imm(Alu::And, Sz::D, d, 1);
                }
                self.define(v, d);
            }
            PtrToInt | IntToPtr => {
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
        if self.inf(a).kind.is_remat() && !self.inf(b).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
            cc = cc.swap();
        }
        let sz = Sz::of(ty);
        let y = self.opnd(b);
        let mut x = self.opnd(a);
        if matches!(x, Opnd::I(_)) || matches!((x, y), (Opnd::M(_), Opnd::M(_))) {
            x = match (x, self.inf(a).kind) {
                (Opnd::M(m), Kind::Load) => {
                    let t = self.gpr_temp();
                    self.a.movzx(sz, t, m);
                    Opnd::R(t)
                }
                _ => Opnd::R(self.reg(a)),
            };
        }
        match (x, y) {
            (Opnd::R(r), Opnd::I(0)) if matches!(cc, Cc::Eq | Cc::Ne) && self.own.tested == (self.a.pos(), r, sz) => {}
            (Opnd::R(r), Opnd::I(0)) => self.a.test(sz, r, r),
            (Opnd::R(r), Opnd::I(i)) => self.a.alu_imm(Alu::Cmp, sz, r, i),
            (Opnd::M(m), Opnd::I(i)) => self.a.alu_imm(Alu::Cmp, sz, m, i),
            (Opnd::R(r), y) => self.a.alu(Alu::Cmp, sz, r, y.rm()),
            (Opnd::M(m), Opnd::R(r)) => self.a.alu_mr(Alu::Cmp, sz, m, r),
            _ => unreachable!(),
        }
        self.release(a);
        self.release(b);
        Cnd::One(Cond::of(cc))
    }
    fn truth(&mut self, c: Value) -> Cnd {
        match self.opnd(c) {
            Opnd::R(r) => self.a.test(Sz::B, r, r),
            Opnd::M(m) => self.a.alu_imm(Alu::Cmp, Sz::B, m, 0),
            Opnd::I(_) => unreachable!(),
        }
        Cnd::One(Cond::Ne)
    }
    fn set_condition(&mut self, v: Value, c: Cnd) {
        let d = self.alloc_for(v);
        match c {
            Cnd::One(cc) => self.a.setcc(cc, d),
            Cnd::And(x, y) | Cnd::Or(x, y) => {
                let t = self.gpr_temp();
                self.a.setcc(x, d);
                self.a.setcc(y, t);
                self.a.alu(if matches!(c, Cnd::And(..)) { Alu::And } else { Alu::Or }, Sz::D, d, t);
            }
            Cnd::Const(b) => self.a.mov_imm(d, b as i64),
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
        if !ty.is_gpr() {
            let ra = self.reg(a);
            let d = self.take(b, v);
            self.flags_live = true;
            let c = self.condition(c);
            let skip = self.a.label();
            self.jump_unless(c, skip);
            self.a.vmov(L::of(ty), d, ra);
            self.a.bind(skip);
            self.flags_live = false;
            self.release(a);
            return self.define(v, d);
        }
        let w = Sz::of(ty).at_least_d();
        let swap = self.inf(c).kind != Kind::Cmp && self.dying(a, 1) && !self.dying(b, 1);
        let (x, y) = if swap { (b, a) } else { (a, b) };
        let rx = self.reg(x);
        let d = self.take(y, v);
        let mut k = self.condition(c);
        if swap {
            k = k.negate();
        }
        match k {
            Cnd::One(cc) => self.a.cmov(cc, w, d, rx),
            Cnd::Or(p, q) => {
                self.a.cmov(p, w, d, rx);
                self.a.cmov(q, w, d, rx);
            }
            Cnd::And(p, q) => {
                let t = self.gpr_temp();
                self.a.mov(w, t, d);
                self.a.cmov(p, w, d, rx);
                self.a.cmov(q.negate(), w, d, t);
            }
            Cnd::Const(true) => self.a.mov(w, d, rx),
            Cnd::Const(false) => {}
        }
        self.release(x);
        self.define(v, d);
    }
    fn checked(&mut self, v: Value, op: CkOp, mut a: Value, mut b: Value) -> (Reg, Cnd) {
        let ty = self.inf(a).ty;
        let sz = Sz::of(ty);
        if !matches!(op, CkOp::SSub | CkOp::USub) && self.inf(a).kind.is_remat() {
            std::mem::swap(&mut a, &mut b);
        }
        match op {
            CkOp::SAdd | CkOp::UAdd | CkOp::SSub | CkOp::USub => {
                let o = self.opnd(b);
                let d = self.take(a, v);
                self.alu_op(if op.wrapping() == BinOp::Add { Alu::Add } else { Alu::Sub }, sz, d, o);
                self.release(b);
                (d, Cnd::One(if matches!(op, CkOp::SAdd | CkOp::SSub) { Cond::O } else { Cond::C }))
            }
            CkOp::SMul if sz != Sz::B => {
                if let Some(c) = self.iconst_of(b)
                    && c == c as i32 as i64
                {
                    let o = self.rm(a);
                    let d = self.alloc_for(v);
                    self.a.imul_imm(sz, d, o, c as i32);
                    self.release(a);
                    self.release(b);
                    return (d, Cnd::One(Cond::O));
                }
                let o = self.rm(b);
                let d = self.take(a, v);
                self.a.imul(sz, d, o);
                self.release(b);
                (d, Cnd::One(Cond::O))
            }
            CkOp::SMul | CkOp::UMul if sz <= Sz::W => {
                let signed = op == CkOp::SMul;
                let x = self.extended(a, signed);
                let y = self.extended(b, signed);
                self.a.imul(Sz::D, x, y);
                if signed { self.a.movsx(sz, Sz::D, y, x) } else { self.a.movzx(sz, y, x) }
                self.a.alu(Alu::Cmp, Sz::D, y, x);
                self.release(a);
                self.release(b);
                (x, Cnd::One(Cond::Ne))
            }
            _ => {
                self.into_fixed(a, Reg::RAX);
                self.claim(Reg::RDX);
                let o = self.rm(b);
                self.a.unary(Un1::Mul, sz, o);
                self.release(a);
                self.release(b);
                (Reg::RAX, Cnd::One(Cond::O))
            }
        }
    }
    fn carry(&mut self, v: Value, subtracts: bool, a: Value, b: Value, c: Value) -> (Reg, Cnd) {
        let held = self.reg(c);
        let t = self.gpr_temp();
        self.a.mov(Sz::D, t, held);
        let o = self.opnd(b);
        let d = self.take(a, v);
        self.a.alu_imm(Alu::Add, Sz::B, t, -1);
        self.alu_op(if subtracts { Alu::Sbb } else { Alu::Adc }, Sz::Q, d, o);
        self.release(b);
        self.release(c);
        (d, Cnd::One(Cond::C))
    }
    fn mul_wide(&mut self, v: Value, signed: bool, a: Value, b: Value) {
        self.into_fixed(a, Reg::RAX);
        self.claim(Reg::RDX);
        let o = self.rm(b);
        self.a.unary(if signed { Un1::Imul } else { Un1::Mul }, Sz::Q, o);
        self.release(a);
        self.release(b);
        self.define(v, Reg::RAX);
        self.define(Value(v.0 + 1), Reg::RDX);
    }
    fn address(&mut self, v: Value, base: Value, index: Value, scale: u32, disp: i32, id: InstId) {
        if index.is_none() || matches!(scale, 1 | 2 | 4 | 8) || self.inf(index).kind == Kind::Iconst {
            self.defer(v, Kind::Addr, id);
            let m = self.addr_mem(v, 0);
            self.inf_mut(v).kind = Kind::Normal;
            self.release(base);
            if index.is_some() {
                self.release(index);
            }
            let d = self.result(v);
            return self.a.lea(Sz::Q, d, m);
        }
        let i = self.rm(index);
        let t = self.gpr_temp();
        if let Ok(scale) = i32::try_from(scale) {
            self.a.imul_imm(Sz::Q, t, i, scale);
        } else {
            self.a.mov_imm(t, scale as i64);
            self.a.imul(Sz::Q, t, i);
        }
        let o = self.addr_of(base, disp);
        let b = self.gpr_temp();
        self.a.lea(Sz::Q, b, o);
        self.a.alu(Alu::Add, Sz::Q, t, b);
        self.release(base);
        self.release(index);
        self.define(v, t);
    }
    #[inline]
    fn defers_address(&self, v: Value, index: Value, scale: u32) -> bool {
        let simple = index.is_none() || matches!(scale, 1 | 2 | 4 | 8) || self.inf(index).kind == Kind::Iconst;
        simple && self.inf(v).flags & ESCAPES == 0
    }
}

impl Compiler64<'_> {

    fn bin_b1(&mut self, v: Value, op: BinOp, a: Value, b: Value) {
        use BinOp::*;
        match op {
            Add | Sub | Xor => self.alu(v, Alu::Xor, Sz::D, a, b),
            Mul | And | UMin | SMax => self.alu(v, Alu::And, Sz::D, a, b),
            Or | UMax | SMin | UAddSat | SAddSat => self.alu(v, Alu::Or, Sz::D, a, b),
            AndNot | USubSat | SSubSat => {
                if self.before_avx {
                    return self.without_bits(v, Sz::D, a, b);
                }
                let rb = self.reg(b);
                let ra = self.reg(a);
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.bmi3(vop::ANDN, Sz::D, d, rb, ra);
            }
            UDiv | SDiv | Shl | LShr | AShr | Rotl | Rotr => {
                let d = self.take(a, v);
                self.release(b);
                self.define(v, d);
            }
            URem | SRem | SMulHi | UMulHi => {
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.zero(d);
            }
            _ => unreachable!(),
        }
    }

    #[inline]
    pub fn alu_op(&mut self, op: Alu, sz: Sz, d: Reg, o: Opnd) {
        match o {
            Opnd::R(r) => self.a.alu(op, sz, d, r),
            Opnd::M(m) => self.a.alu(op, sz, d, m),
            Opnd::I(i) => self.a.alu_imm(op, sz, d, i),
        }
    }
    fn alu(&mut self, v: Value, op: Alu, w: Sz, mut a: Value, mut b: Value) {
        if op != Alu::Sub && self.inf(b).kind == Kind::Normal && self.dying(b, 1) && !self.dying(a, 1) && self.reg_of(b).is_some() {
            std::mem::swap(&mut a, &mut b);
        }
        let o = self.opnd(b);
        let d = self.take(a, v);
        self.alu_op(op, w, d, o);
        self.own.tested = (self.a.pos(), d, w);
        self.release(b);
        self.define(v, d);
    }
    fn add(&mut self, v: Value, w: Sz, a: Value, b: Value) {
        if let Some(c) = self.iconst_of(b)
            && c == c as i32 as i64
        {
            return self.add_imm(v, w, a, b, c as i32);
        }
        if let (Some(ra), Some(rb)) = (self.reg_of(a), self.reg_of(b))
            && !self.dying(a, 1)
            && !self.dying(b, 1)
        {
            self.release(a);
            self.release(b);
            let d = self.result(v);
            self.a.lea(w, d, Mem::base_index(ra, rb, 1, 0));
            return;
        }
        self.alu(v, Alu::Add, w, a, b);
    }
    fn add_imm(&mut self, v: Value, w: Sz, a: Value, b: Value, c: i32) {
        if let Some(ra) = self.reg_of(a)
            && !self.dying(a, 1)
        {
            self.release(a);
            self.release(b);
            let d = self.result(v);
            self.a.lea(w, d, Mem::base(ra, c));
            return;
        }
        let d = self.take(a, v);
        self.a.alu_imm(Alu::Add, w, d, c);
        self.release(b);
        self.define(v, d);
    }
    fn mul(&mut self, v: Value, w: Sz, a: Value, b: Value) {
        if let Some(c) = self.iconst_of(b)
            && c == c as i32 as i64
        {
            if c > 0 && (c as u64).is_power_of_two() {
                let d = self.take(a, v);
                if c != 1 {
                    self.a.shift_imm(Shift::Shl, w, d, c.trailing_zeros() as u8);
                }
                self.release(b);
                return self.define(v, d);
            }
            if matches!(c, 3 | 5 | 9) {
                let r = self.reg(a);
                self.release(a);
                self.release(b);
                let d = self.result(v);
                self.a.lea(w, d, Mem::base_index(r, r, c as u8 - 1, 0));
                return;
            }
            let o = self.rm(a);
            self.release(a);
            self.release(b);
            let d = self.result(v);
            self.a.imul_imm(w, d, o, c as i32);
            return;
        }
        let o = self.rm(b);
        let d = self.take(a, v);
        self.a.imul(w, d, o);
        self.release(b);
        self.define(v, d);
    }
    pub fn extended(&mut self, a: Value, signed: bool) -> Reg {
        let ty = self.inf(a).ty;
        let sz = Sz::of(ty);
        let t = self.gpr_temp();
        if let Some(c) = self.iconst_of(a) {
            let bits = ty.scalar_bits();
            let c = if ty == Type::B1 && signed { -c } else { c };
            self.a.mov_imm(t, if signed || bits == 64 { c } else { c & ((1 << bits) - 1) });
            return t;
        }
        let o = self.rm(a);
        if ty == Type::B1 && signed {
            self.a.movzx(sz, t, o);
            self.a.unary(Un1::Neg, Sz::Q, t);
        } else if signed {
            self.a.movsx(sz, Sz::Q, t, o);
        } else {
            self.a.movzx(sz, t, o);
        }
        t
    }
    fn shift(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        let bits = ty.scalar_bits();
        let sz = Sz::of(ty);
        let w = sz.at_least_d();
        let (kind, var) = match op {
            BinOp::Shl => (Shift::Shl, vop::SHLX),
            BinOp::LShr => (Shift::Shr, vop::SHRX),
            _ => (Shift::Sar, vop::SARX),
        };
        let extend = bits < 32 && op != BinOp::Shl;
        if let Some(c) = self.iconst_of(b) {
            let c = c as u32 & (bits - 1);
            let d = if extend {
                let t = self.extended(a, op == BinOp::AShr);
                self.release(a);
                t
            } else {
                if c == 1 && op == BinOp::Shl && !self.dying(a, 1)
                    && let Some(r) = self.reg_of(a)
                {
                    self.release(a);
                    self.release(b);
                    let d = self.result(v);
                    self.a.lea(w, d, Mem::base_index(r, r, 1, 0));
                    return;
                }
                self.take(a, v)
            };
            if c != 0 {
                self.a.shift_imm(kind, w, d, c as u8);
            }
            self.release(b);
            return self.define(v, d);
        }
        if self.before_avx {
            self.into_fixed(b, Reg::RCX);
            if bits < 32 {
                self.a.alu_imm(Alu::And, Sz::D, Reg::RCX, bits as i32 - 1);
            }
            let d = if extend {
                let t = self.extended(a, op == BinOp::AShr);
                self.release(a);
                t
            } else {
                self.take(a, v)
            };
            self.a.shift_cl(kind, w, d);
            self.release(b);
            return self.define(v, d);
        }
        let mut count = self.reg(b);
        if bits < 32 {
            let t = self.gpr_temp();
            self.a.mov(Sz::D, t, count);
            self.a.alu_imm(Alu::And, Sz::D, t, bits as i32 - 1);
            count = t;
        }
        let x = if extend { Rm::R(self.extended(a, op == BinOp::AShr)) } else { self.rm(a) };
        self.release(a);
        self.release(b);
        let d = self.result(v);
        self.a.bmi_shift(var, w, d, x, count);
    }
    fn divide(&mut self, v: Value, op: BinOp, ty: Type, a: Value, b: Value) {
        use BinOp::*;
        let bits = ty.scalar_bits();
        let w = Sz::of(ty).at_least_d();
        let signed = matches!(op, SDiv | SRem);
        if let Some(c) = self.iconst_of(b) {
            let m = if bits == 64 { c as u64 } else { c as u64 & ((1 << bits) - 1) };
            if !signed && m.is_power_of_two() {
                let d = if bits < 32 {
                    let t = self.extended(a, false);
                    self.release(a);
                    t
                } else {
                    self.take(a, v)
                };
                if op == URem {
                    if m == 1 << 63 || m == 1 << 32 {
                        self.a.bt_imm(Bt::Reset, Sz::Q, d, 63);
                        if m == 1 << 32 {
                            self.a.mov(Sz::D, d, d);
                        }
                    } else if m - 1 <= i32::MAX as u64 {
                        self.a.alu_imm(Alu::And, w, d, (m - 1) as i32);
                    } else {
                        let t = self.gpr_temp();
                        self.a.mov_imm(t, (m - 1) as i64);
                        self.a.alu(Alu::And, w, d, t);
                    }
                } else if m != 1 {
                    self.a.shift_imm(Shift::Shr, w, d, m.trailing_zeros() as u8);
                }
                self.release(b);
                return self.define(v, d);
            }
        }
        if bits < 32 {
            let x = self.extended_into(a, Reg::RAX, signed);
            self.claim(Reg::RDX);
            let y = self.extended(b, signed);
            self.start_divide(Sz::D, signed);
            self.a.unary(if signed { Un1::Idiv } else { Un1::Div }, Sz::D, y);
            debug_assert_eq!(x, Reg::RAX);
        } else {
            self.into_fixed(a, Reg::RAX);
            self.claim(Reg::RDX);
            let o = self.rm(b);
            self.start_divide(w, signed);
            self.a.unary(if signed { Un1::Idiv } else { Un1::Div }, w, o);
        }
        self.release(a);
        self.release(b);
        self.define(v, if matches!(op, UDiv | SDiv) { Reg::RAX } else { Reg::RDX });
    }
    fn start_divide(&mut self, w: Sz, signed: bool) {
        if signed { self.a.sign_extend_acc(w) } else { self.a.zero(Reg::RDX) }
    }
    fn extended_into(&mut self, a: Value, r: Reg, signed: bool) -> Reg {
        self.into_fixed(a, r);
        let sz = Sz::of(self.inf(a).ty);
        if signed { self.a.movsx(sz, Sz::Q, r, r) } else { self.a.movzx(sz, r, r) }
        r
    }

    fn without_bits(&mut self, v: Value, w: Sz, a: Value, b: Value) {
        let t = self.gpr_temp();
        let o = self.rm(b);
        self.a.mov(w, t, o);
        self.a.unary(Un1::Not, w, t);
        let o = self.rm(a);
        self.a.alu(Alu::And, w, t, o);
        self.release(a);
        self.release(b);
        self.define(v, t);
    }
    pub fn bit_search(&mut self, down: bool, w: Sz, d: Reg, x: Rm, t: Reg) {
        let bits = w.bits() as i64;
        self.a.mov_imm(t, if down { 2 * bits - 1 } else { bits });
        self.a.bit_search(down, w, d, x);
        self.a.cmov(Cond::E, w, d, t);
        if down {
            self.a.alu_imm(Alu::Xor, Sz::D, d, bits as i32 - 1);
        }
    }

    pub fn reverse_bits(&mut self, d: Reg, w: Sz) {
        let t = self.gpr_temp();
        let m = self.gpr_temp();
        self.a.bswap(w, d);
        for (k, mask) in [(4, 0x0f0f_0f0f_0f0f_0f0fu64), (2, 0x3333_3333_3333_3333), (1, 0x5555_5555_5555_5555)] {
            self.a.mov_imm(m, if w == Sz::Q { mask as i64 } else { mask as u32 as i64 });
            self.a.mov(w, t, d);
            self.a.shift_imm(Shift::Shr, w, t, k);
            self.a.alu(Alu::And, w, t, m);
            self.a.alu(Alu::And, w, d, m);
            self.a.shift_imm(Shift::Shl, w, d, k);
            self.a.alu(Alu::Or, w, d, t);
        }
    }

    fn bitcast(&mut self, v: Value, to: Type, a: Value) {
        let from = self.inf(a).ty;
        if from.is_gpr() == to.is_gpr() {
            let d = self.take(a, v);
            return self.define(v, d);
        }
        let r = self.reg(a);
        self.release(a);
        let d = self.result(v);
        self.copy(d, r, from);
    }



}
