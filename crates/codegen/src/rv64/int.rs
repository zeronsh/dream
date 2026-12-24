use super::condition::Cnd;
use super::{*, MInst};
use crate::isel::{Isel, near};
use crate::magic;
use crate::mir::*;
use dream_base::List;
use dream_ir::*;
use dream_rv64::imm::fits12;
use dream_rv64::op::*;

const LOOKS: u32 = 4;

pub fn low_mask(bits: u32) -> u64 {
    if bits == 0 { 0 } else { u64::MAX >> (64 - bits) }
}

impl Isel<'_, Rv64> {
    pub fn instruction(&mut self, i: InstId) {
        use Inst::*;
        let node = &self.f.insts[i];
        let r = node.first;
        match node.op {
            Nop | Assume(_) | Valid(..) => {}
            Privileged(op, ..) => unreachable!("{op} is no instruction of RISC-V"),
            Iconst(..) | Fconst(..) | FuncAddr(_) => {}
            GlobalAddr(g, o) => {
                if !near(o) {
                    self.far_address(r, Remat::Global(g, 0), o);
                }
            }
            SlotAddr(s, o) => {
                if self.f.slots[s].align_log2 > 4 {
                    self.aligned_slot(r, s, o);
                } else if !near(o) {
                    self.far_address(r, Remat::Slot(s.0, 0), o);
                }
            }
            ThreadPtr => {
                let d = self.reg(r);
                self.push(plain(ADDI.0 | abi::THREAD.enc() << 15), &[Opnd::reg(d)], &[]);
            }
            Check(v, code) => {
                let c = self.cond(v).negate();
                self.trap_on(c, code);
            }
            Ck(o, a, b) => {
                let ty = self.ty(a);
                if o == CkOp::USub && ty.scalar_bits() >= 32 && self.iconst(a).is_none() {
                    let c = if self.iconst(b) == Some(1) { self.equal_to(Cc::Eq, a, 0, ty.scalar_bits()) } else { self.compare(Cc::Ult, a, b) };
                    self.trap_on(c, TrapCode::Overflow);
                    let d = self.reg(r);
                    return self.bin_into(d, BinOp::Sub, a, b, ty);
                }
                let c = self.overflows(o, a, b, r);
                self.trap_on(c, TrapCode::Overflow);
            }
            Ovf(o, a, b) => {
                let c = self.overflows(o, a, b, r);
                self.outcome_into(Value(r.0 + 1), c);
            }
            Carry(subtracts, a, b, c) => {
                let c = self.add_with_carry(subtracts, a, b, c, r);
                self.outcome_into(Value(r.0 + 1), c);
            }
            MulWide(signed, a, b) => {
                let (lo, hi) = (Value(r.0), Value(r.0 + 1));
                let (x, y) = (self.reg(a), self.reg(b));
                if self.needed(hi) {
                    let d = self.reg(hi);
                    self.rrr(if signed { MULH } else { MULHU }, d, x, y);
                }
                if self.needed(lo) {
                    let d = self.reg(lo);
                    self.rrr(MUL, d, x, y);
                }
            }
            Load(ty, p, off, m) => self.load(r, ty, p, off, m),
            Store(v, p, off, m) => self.store(v, p, off, m),
            Addr { base, index, scale, disp } => self.addr(r, base, index, scale, disp),
            Call(callee, args) => self.call_inst(i, callee, args),
            Syscall(l) => self.syscall(r, l),
            BlackBox(a) => {
                let (d, s) = (self.reg(r), self.reg(a));
                self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::BlackBox, 8) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
            }
            CycleCount => {
                let d = self.reg(r);
                self.push(MInst { flags: MInst::EFFECT, ..plain(CSRRS.0 | TIME << 20) }, &[Opnd::reg(d)], &[]);
            }
            SwitchStack { save, to, arg, block } => {
                let (a, b, s) = (self.reg(arg), self.reg(to), self.reg(save));
                let d = self.reg(r);
                let i = MInst { flags: EVERYTHING, sub: block.is_some() as u8, ..MInst::new(Op::SwitchStack, 8) };
                let mut uses = vec![Opnd::fixed(s, R::A1), Opnd::fixed(b, R::A2), Opnd::fixed(a, R::A0)];
                if block.is_some() {
                    uses.push(Opnd::fixed(self.reg(block), R::A3));
                }
                self.push(i, &[Opnd::fixed(d, R::A0)], &uses);
            }
            Prefetch(_) => {}
            Pause => self.barrier(PAUSE),
            Fence(o) => self.fence(o),
            AtomicLoad(ty, p, o) => self.atomic_load(r, ty, p, o),
            AtomicStore(v, p, o) => self.atomic_store(v, p, o),
            AtomicRmw(o, p, v, order) => self.atomic_rmw(r, o, p, v, order),
            CmpXchg(p, e, n, o) => {
                let c = self.cmpxchg(r, p, e, n, o);
                self.outcome_into(Value(r.0 + 1), c);
            }
            MemCopy(d, s, n, _) => self.copy_chunks(d, s, n, 2),
            MemMove(d, s, n, _) => self.copy_chunks(d, s, n, usize::MAX),
            MemSet(d, b, n, _) => self.mem_set(d, b, n),
            MemEq(a, b, n) => {
                let c = self.mem_eq(a, b, n);
                let d = self.reg(r);
                self.set_from(c, d);
            }
            MemCmp(a, b, n) => self.mem_cmp(r, a, b, n),
            Bin(o, a, b) => match self.ty(a) {
                Type::B1 => self.bin_b1(r, o, a, b),
                Type::F32 | Type::F64 => self.float_bin(r, o, a, b),
                ty => self.bin(r, o, a, b, ty),
            },
            Un(o, a) => {
                if self.ty(a).is_gpr() {
                    self.un(r, o, a);
                } else {
                    self.float_un(r, o, a);
                }
            }
            Cast(o, to, a) => self.cast(r, o, to, a),
            Cmp(k, a, b) => {
                let d = self.reg(r);
                let c = self.compare(k, a, b);
                self.set_from(c, d);
            }
            Fcmp(k, a, b) => {
                let d = self.reg(r);
                let c = self.fcompare(k, a, b);
                self.set_from(c, d);
            }
            Select(k, a, b) => self.select(r, k, a, b),
            Fma(a, b, c) => self.fma(r, a, b, c),
            Vconst(..) | Splat(..) | Extract(..) | Insert(..) | Shuffle(..) | ShuffleBytes(..) | Reduce(..) | Digest(..) | Sha(..) | MaskLoad(..) | MaskStore(..) => {
                unreachable!("vectors became scalars")
            }
        }
    }

    fn outcome_into(&mut self, flag: Value, c: Cnd) {
        if self.needed(flag) {
            let d = self.reg(flag);
            self.set_from(c, d);
        }
    }
    fn far_address(&mut self, r: Value, base: Remat, o: i32) {
        let d = self.reg(r);
        let base = self.constant(base, 8);
        self.add_imm(Type::I64, d, base, o as i64);
    }
    fn aligned_slot(&mut self, r: Value, s: Slot, o: i32) {
        let align = 1i64 << self.f.slots[s].align_log2;
        let t = self.constant(Remat::Slot(s.0, align as i32 - 16), 8);
        let u = if o == 0 { self.reg(r) } else { self.gpr() };
        self.and_constant(u, t, -align, 64);
        if o != 0 {
            let d = self.reg(r);
            self.add_imm(Type::I64, d, u, o as i64);
        }
    }
    fn syscall(&mut self, r: Value, l: List<Value>) {
        const ARGS: [R; 7] = [R::A7, R::A0, R::A1, R::A2, R::A3, R::A4, R::A5];
        let vals = &self.f.vals[l];
        let mut uses = vec![];
        for (&v, &p) in vals.iter().zip(&ARGS) {
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, p));
        }
        let d = self.reg(r);
        self.push(MInst { flags: EVERYTHING, ..MInst::new(Op::Syscall, 8) }, &[Opnd::fixed(d, R::A0)], &uses);
    }

    pub fn takes(&self, v: Value) -> Option<Inst> {
        if self.single(v) && !self.needed(v) && self.def_block(v) == self.cur { self.def(v) } else { None }
    }
    pub fn upper_zero(&self, v: Value) -> bool {
        self.has_upper_zero(v, LOOKS)
    }
    fn has_upper_zero(&self, v: Value, looks: u32) -> bool {
        let ty = self.ty(v);
        let bits = ty.scalar_bits();
        if bits == 1 {
            return true;
        }
        let Some(op) = self.def(v) else { return self.zeroed.contains(v.0 as usize) };
        let of = |v: Value| looks > 0 && self.has_upper_zero(v, looks - 1);
        let below = |c: i64| c >= 0 && bits == 32 && c <= i32::MAX as i64;
        if let Inst::Iconst(_, c) = op {
            return if bits == 32 { c as i32 >= 0 } else { (0..=low_mask(bits) as i64 >> 1).contains(&c) };
        }
        if bits == 32 {
            return match op {
                Inst::Cast(CastOp::Zext, ..) => true,
                Inst::Bin(BinOp::LShr, x, k) => self.iconst(k).is_some_and(|k| k & 31 != 0) || of(x),
                Inst::Bin(BinOp::And, x, k) => self.iconst(k).is_some_and(below) || of(x) || of(k),
                Inst::Bin(BinOp::UMin, x, k) => self.iconst(k).is_some_and(below) || of(x) || of(k),
                Inst::Bin(BinOp::URem, _, k) => self.iconst(k).is_some_and(|k| below(k) && k != 0),
                Inst::Bin(BinOp::UDiv, x, k) => self.iconst(k).is_some_and(|k| below(k) && k > 1) || of(x),
                Inst::Bin(BinOp::Or | BinOp::Xor | BinOp::UMax | BinOp::SMin | BinOp::SMax, x, y) => of(x) && of(y),
                Inst::Bin(BinOp::AShr, x, _) => of(x),
                Inst::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _) => true,
                Inst::Select(_, x, y) => of(x) && of(y),
                _ => false,
            };
        }
        if bits > 32 {
            return false;
        }
        match op {
            Inst::Load(..) => !self.signed.contains(v.0 as usize),
            Inst::AtomicLoad(..) | Inst::Cast(CastOp::Zext, ..) => true,
            Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem | BinOp::UMin | BinOp::UMax, ..) => true,
            Inst::Bin(BinOp::And, x, k) => self.iconst(k).is_some() || of(x) || of(k),
            Inst::Bin(BinOp::Or | BinOp::Xor, x, y) => of(x) && of(y),
            Inst::Ck(CkOp::UAdd | CkOp::USub | CkOp::UMul, ..) => true,
            _ => false,
        }
    }
    fn is_positive(&self, v: Value, looks: u32) -> bool {
        let of = |v: Value| looks > 0 && self.is_positive(v, looks - 1);
        let small = |k: Value| self.iconst(k).is_some_and(|k| k >= 0);
        match self.def(v) {
            Some(Inst::Iconst(_, c)) => c >= 0,
            Some(Inst::Cast(CastOp::Zext, ..) | Inst::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _)) => true,
            Some(Inst::Un(UnOp::Abs, x)) => matches!(self.def(x), Some(Inst::Cast(CastOp::Sext, ..))),
            Some(Inst::Bin(BinOp::LShr, x, k)) => self.iconst(k).is_some_and(|k| k & 63 != 0) || of(x),
            Some(Inst::Bin(BinOp::And, x, y)) => small(y) || of(x) || of(y),
            Some(Inst::Bin(BinOp::Or | BinOp::UMin | BinOp::SMin, x, y)) => of(x) && of(y),
            Some(Inst::Bin(BinOp::AShr, x, _)) => of(x),
            _ => false,
        }
    }
    pub fn upper_sign(&self, v: Value) -> bool {
        matches!(self.ty(v), Type::I8 | Type::I16) && matches!(self.def(v), Some(Inst::Bin(BinOp::AShr | BinOp::SMin | BinOp::SMax, ..) | Inst::Ck(CkOp::SAdd | CkOp::SSub | CkOp::SMul, ..) | Inst::Cast(CastOp::Sext, ..))) || self.signed.contains(v.0 as usize)
    }
    pub fn ext(&mut self, v: Value, signed: bool) -> VReg {
        let bits = self.ty(v).scalar_bits();
        if bits >= 32 || bits == 1 {
            return self.reg(v);
        }
        if let Some(c) = self.iconst(v) {
            return self.int(if signed { c << (64 - bits) >> (64 - bits) } else { c & low_mask(bits) as i64 });
        }
        if if signed { self.upper_sign(v) } else { self.upper_zero(v) } {
            return self.reg(v);
        }
        let d = self.gpr();
        self.extend_to(v, signed, d);
        d
    }
    pub fn extend_to(&mut self, v: Value, signed: bool, d: VReg) {
        let bits = self.ty(v).scalar_bits();
        let folded = match (bits, signed) {
            (8, true) => Some(LB),
            (16, true) => Some(LH),
            (32, false) => Some(LWU),
            _ => None,
        };
        if let Some(form) = folded
            && let Some(am) = self.fold_load(v)
        {
            return self.load_as(form, d, am, MInst::READS);
        }
        let x = self.reg(v);
        self.widen(d, x, bits, signed);
    }
    pub fn widen(&mut self, d: VReg, x: VReg, bits: u32, signed: bool) {
        match (bits, signed) {
            (64, _) | (32, true) | (1, false) => self.copy(d, x),
            (1, true) => self.from_zero(SUB, d, x),
            (8, false) => self.rri(ANDI, d, x, 255),
            (8, true) if self.has(Feature::Zbb) => self.rr(SEXT_B, d, x),
            (16, true) if self.has(Feature::Zbb) => self.rr(SEXT_H, d, x),
            (16, false) if self.has(Feature::Zbb) => self.rr(ZEXT_H, d, x),
            (32, false) if self.has(Feature::Zba) => {
                let zero = self.int(0);
                self.rrr(ADD_UW, d, x, zero);
            }
            _ => {
                let t = self.gpr();
                self.by(SLLI, t, x, 64 - bits);
                self.by(if signed { SRAI } else { SRLI }, d, t, 64 - bits);
            }
        }
    }
    pub fn low(&self, mut v: Value, bits: u32) -> Value {
        while let Some(Inst::Cast(CastOp::Trunc | CastOp::Exact | CastOp::Zext | CastOp::Sext | CastOp::PtrToInt | CastOp::IntToPtr, to, x)) = self.def(v) {
            let from = self.ty(x);
            if to == Type::B1 || from == Type::B1 || from.scalar_bits() < bits || self.needed(v) {
                break;
            }
            v = x;
        }
        v
    }
    fn low_reg(&mut self, v: Value, bits: u32) -> VReg {
        if bits == 64 {
            return self.reg(v);
        }
        if let Some(c) = self.iconst(v) {
            return self.int(c as i32 as i64);
        }
        let v = self.low(v, bits);
        self.reg(v)
    }

    fn cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        let d = self.reg(r);
        match o {
            CastOp::Zext => {
                if from == Type::B1 && !self.needed(a) && self.single(a) {
                    let c = self.cond(a);
                    return self.set_from(c, d);
                }
                if self.upper_zero(a) && !(from == Type::I32 && self.iconst(a).is_some()) {
                    let x = self.reg(a);
                    return self.as_one(d, x);
                }
                self.extend_to(a, false, d);
            }
            CastOp::Sext => {
                if from == Type::I32 || self.upper_sign(a) {
                    let x = self.reg(a);
                    return self.as_one(d, x);
                }
                self.extend_to(a, true, d);
            }
            CastOp::Trunc | CastOp::Exact => match to {
                Type::B1 => {
                    if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, n)) = self.takes(a)
                        && let Some(n) = self.iconst(n)
                        && matches!(self.ty(x), Type::I32 | Type::I64)
                    {
                        let at = n as u32 & (self.ty(x).scalar_bits() - 1);
                        return self.take_bit(d, x, at);
                    }
                    self.take_bit(d, a, 0);
                }
                Type::I32 => self.to_word(d, a),
                _ => {
                    let x = self.reg(a);
                    self.as_one(d, x);
                }
            },
            CastOp::PtrToInt | CastOp::IntToPtr => {
                let x = self.reg(a);
                self.as_one(d, x);
            }
            CastOp::Bitcast if from.is_gpr() && to.is_gpr() => {
                let x = self.reg(a);
                self.as_one(d, x);
            }
            _ => self.float_cast(d, o, from, to, a),
        }
    }
    fn to_word(&mut self, d: VReg, a: Value) {
        if self.ty(a) == Type::I64
            && let Some(am) = self.fold_load(a)
        {
            return self.load_as(LW, d, am, MInst::READS);
        }
        match self.takes(a) {
            Some(Inst::Bin(o @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, y)) if !self.has(Feature::Zba) || o != BinOp::Add => return self.bin_into(d, o, x, y, Type::I32),
            Some(Inst::Bin(BinOp::Shl, x, k)) if self.iconst(k).is_some_and(|k| (0..32).contains(&k)) => return self.bin_into(d, BinOp::Shl, x, k, Type::I32),
            Some(Inst::Bin(o @ (BinOp::LShr | BinOp::AShr), x, k)) if let Some(k) = self.iconst(k).map(|k| k as u32 & 63).filter(|k| *k >= 32) => {
                let x = self.reg(x);
                return self.by(if k == 32 || o == BinOp::AShr { SRAI } else { SRLI }, d, x, k);
            }
            _ => {}
        }
        let is_word = match self.def(a) {
            Some(Inst::Cast(CastOp::Sext, _, x)) => self.ty(x).scalar_bits() <= 32,
            Some(Inst::Cast(CastOp::Zext, _, x)) => self.ty(x).scalar_bits() < 32,
            Some(Inst::Bin(BinOp::And, _, m)) => self.iconst(m).is_some_and(|m| (0..=i32::MAX as i64).contains(&m)),
            Some(Inst::Bin(BinOp::URem, _, m)) => self.iconst(m).is_some_and(|m| (1..=i32::MAX as i64).contains(&m)),
            Some(Inst::Bin(BinOp::LShr, _, k)) => self.iconst(k).is_some_and(|k| k & 63 > 32),
            Some(Inst::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _)) => true,
            _ => false,
        };
        let x = self.reg(a);
        if is_word {
            return self.as_one(d, x);
        }
        self.rri(ADDIW, d, x, 0);
    }

    pub fn add_imm(&mut self, ty: Type, d: VReg, x: VReg, c: i64) {
        let word = ty == Type::I32;
        let c = if ty.scalar_bits() <= 32 { c as i32 as i64 } else { c };
        let add = if word { ADDIW } else { ADDI };
        if c == 0 {
            return if word { self.rri(ADDIW, d, x, 0) } else { self.copy(d, x) };
        }
        if fits12(c) {
            return self.rri(add, d, x, c);
        }
        if (-4096..4095).contains(&c) {
            let first = if c < 0 { -2048 } else { 2047 };
            let t = self.gpr();
            self.rri(ADDI, t, x, first);
            return self.rri(add, d, t, c - first);
        }
        let k = self.int(c);
        self.rrr(if word { ADDW } else { ADD }, d, x, k);
    }
    pub fn and_constant(&mut self, d: VReg, x: VReg, c: i64, bits: u32) {
        let c = match bits {
            64 => c,
            32 => c as i32 as i64,
            _ => c & low_mask(bits) as i64,
        };
        let m = c as u64;
        if c == -1 {
            return self.copy(d, x);
        }
        if fits12(c) {
            return self.rri(ANDI, d, x, c);
        }
        let ones = m.trailing_ones();
        if m & m.wrapping_add(1) == 0 {
            return match ones {
                16 if self.has(Feature::Zbb) => self.rr(ZEXT_H, d, x),
                32 if self.has(Feature::Zba) => self.widen(d, x, 32, false),
                _ => {
                    let t = self.gpr();
                    self.by(SLLI, t, x, 64 - ones);
                    self.by(SRLI, d, t, 64 - ones);
                }
            };
        }
        let zeros = m.trailing_zeros();
        if m >> zeros == u64::MAX >> zeros {
            let t = self.gpr();
            self.by(SRAI, t, x, zeros);
            return self.by(SLLI, d, t, zeros);
        }
        if (!m).count_ones() == 1 && self.has(Feature::Zbs) {
            return self.by(BCLRI, d, x, (!m).trailing_zeros());
        }
        let k = self.int(c);
        self.rrr(AND, d, x, k);
    }

    fn bin_b1(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let d = self.reg(r);
        let o = match o {
            Add | Sub | Xor => XOR,
            And | Mul | UMin | SMax => AND,
            Or | UMax | SMin | UAddSat | SAddSat => OR,
            AndNot | USubSat | SSubSat => {
                let (x, y) = (self.reg(a), self.reg(b));
                if self.has(Feature::Zbb) {
                    return self.rrr(ANDN, d, x, y);
                }
                let t = self.gpr();
                self.rri(XORI, t, y, 1);
                return self.rrr(AND, d, x, t);
            }
            Shl | LShr | AShr | Rotl | Rotr | UDiv | SDiv => {
                let x = self.reg(a);
                return self.copy(d, x);
            }
            URem | SRem | SMulHi | UMulHi => {
                let z = self.int(0);
                return self.copy(d, z);
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        };
        if o == XOR && self.iconst(b).is_some() {
            let x = self.reg(a);
            return self.rri(XORI, d, x, self.iconst(b).unwrap() & 1);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        self.rrr(o, d, x, y);
    }

    pub fn bin(&mut self, r: Value, o: BinOp, a: Value, b: Value, ty: Type) {
        let d = self.reg(r);
        self.bin_into(d, o, a, b, ty);
    }
    fn bin_into(&mut self, d: VReg, o: BinOp, a: Value, b: Value, ty: Type) {
        use BinOp::*;
        let bits = ty.scalar_bits();
        let word = bits == 32;
        let (a, b) = if o.commutative() && self.iconst(a).is_some() && self.iconst(b).is_none() { (b, a) } else { (a, b) };
        match o {
            Add => self.add(d, a, b, ty),
            Sub => {
                if let Some(c) = self.iconst(b) {
                    let x = self.low_reg(a, bits);
                    return self.add_imm(ty, d, x, c.wrapping_neg());
                }
                let y = self.low_reg(b, bits);
                let form = if word { SUBW } else { SUB };
                if self.iconst(a) == Some(0) {
                    return self.from_zero(form, d, y);
                }
                let x = self.low_reg(a, bits);
                self.rrr(form, d, x, y);
            }
            Mul => self.mul(d, a, b, ty),
            And => self.and(d, a, b, bits),
            Or | Xor => {
                if let Some(c) = self.iconst(b) {
                    let x = self.reg(a);
                    return self.or_constant(o == Or, d, x, if bits <= 32 { c as i32 as i64 } else { c });
                }
                if self.has(Feature::Zbb) {
                    if o == Or && self.rotated(d, a, b, bits) {
                        return;
                    }
                    for (p, q) in [(a, b), (b, a)] {
                        if let Some(x) = self.inverted(q) {
                            let (p, x) = (self.reg(p), self.reg(x));
                            return self.rrr(if o == Or { ORN } else { XNOR }, d, p, x);
                        }
                    }
                }
                let (x, y) = (self.reg(a), self.reg(b));
                self.rrr(if o == Or { OR } else { XOR }, d, x, y);
            }
            AndNot => {
                if let Some(c) = self.iconst(b) {
                    let x = self.reg(a);
                    return self.and_constant(d, x, !c, bits);
                }
                let (x, y) = (self.reg(a), self.reg(b));
                self.and_not(d, x, y);
            }
            Shl | LShr | AShr => self.shift(d, o, a, b, ty),
            Rotl | Rotr => self.rotate(d, o, a, b, ty),
            SMin | SMax | UMin | UMax => {
                let signed = matches!(o, SMin | SMax);
                let (x, y) = (self.ext(a, signed), self.ext(b, signed));
                self.min_max(d, o, x, y);
            }
            SAddSat | SSubSat | UAddSat | USubSat => self.saturating(d, o, a, b, bits),
            SMulHi | UMulHi => {
                let signed = o == SMulHi;
                if bits == 64 {
                    let (x, y) = (self.reg(a), self.reg(b));
                    return self.rrr(if signed { MULH } else { MULHU }, d, x, y);
                }
                let p = self.gpr();
                self.whole_product(p, a, b, signed);
                self.by(if signed || word { SRAI } else { SRLI }, d, p, bits);
            }
            UDiv | SDiv | URem | SRem => self.div(d, o, a, b, bits),
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }
    fn and_not(&mut self, d: VReg, x: VReg, y: VReg) {
        if self.has(Feature::Zbb) {
            return self.rrr(ANDN, d, x, y);
        }
        let t = self.gpr();
        self.rri(XORI, t, y, -1);
        self.rrr(AND, d, x, t);
    }
    fn inverted(&self, v: Value) -> Option<Value> {
        match self.takes(v)? {
            Inst::Un(UnOp::Not, x) => Some(x),
            Inst::Bin(BinOp::Xor, x, k) if self.iconst(k) == Some(-1) => Some(x),
            _ => None,
        }
    }
    pub fn or_constant(&mut self, or: bool, d: VReg, x: VReg, c: i64) {
        if c == 0 {
            return self.copy(d, x);
        }
        if fits12(c) {
            return self.rri(if or { ORI } else { XORI }, d, x, c);
        }
        if c.count_ones() == 1 && self.has(Feature::Zbs) {
            return self.by(if or { BSETI } else { BINVI }, d, x, c.trailing_zeros());
        }
        let k = self.int(c);
        self.rrr(if or { OR } else { XOR }, d, x, k);
    }
    fn rotated(&mut self, d: VReg, a: Value, b: Value, bits: u32) -> bool {
        let (Some(Inst::Bin(o, x, j)), Some(Inst::Bin(q, y, k))) = (self.takes(a), self.takes(b)) else { return false };
        let (Some(j), Some(k)) = (self.iconst(j), self.iconst(k)) else { return false };
        let (j, k) = (j as u32 & (bits - 1), k as u32 & (bits - 1));
        let down = match (o, q) {
            (BinOp::Shl, BinOp::LShr) => k,
            (BinOp::LShr, BinOp::Shl) => j,
            _ => return false,
        };
        if x != y || j + k != bits || bits < 32 {
            return false;
        }
        let x = self.reg(x);
        self.by(if bits == 32 { RORIW } else { RORI }, d, x, down);
        true
    }
    pub fn min_max(&mut self, d: VReg, o: BinOp, x: VReg, y: VReg) {
        if self.has(Feature::Zbb) {
            let form = match o {
                BinOp::SMin => MIN,
                BinOp::SMax => MAX,
                BinOp::UMin => MINU,
                _ => MAXU,
            };
            return self.rrr(form, d, x, y);
        }
        let c = match o {
            BinOp::SMin => Cnd::Is(BLT, x, y),
            BinOp::SMax => Cnd::Is(BLT, y, x),
            BinOp::UMin => Cnd::Is(BLTU, x, y),
            _ => Cnd::Is(BLTU, y, x),
        };
        self.choose(d, c, x, y);
    }

    fn add(&mut self, d: VReg, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        let word = bits == 32;
        if let Some(c) = self.iconst(b) {
            let x = self.low_reg(a, bits);
            return self.add_imm(ty, d, x, c);
        }
        if bits == 64 && self.has(Feature::Zba) {
            for (p, q) in [(a, b), (b, a)] {
                if let Some((x, by, word)) = self.shifted(q) {
                    let (p, x) = (self.reg(p), self.reg(x));
                    return self.add_shifted(d, p, x, by, word);
                }
            }
        }
        let (x, y) = (self.low_reg(a, bits), self.low_reg(b, bits));
        self.rrr(if word { ADDW } else { ADD }, d, x, y);
    }
    pub fn add_shifted(&mut self, d: VReg, base: VReg, x: VReg, by: u32, word: bool) {
        const FORMS: [(Rrr, Rrr); 4] = [(ADD, ADD_UW), (SH1ADD, SH1ADD_UW), (SH2ADD, SH2ADD_UW), (SH3ADD, SH3ADD_UW)];
        let (whole, low) = FORMS[by as usize];
        self.rrr(if word { low } else { whole }, d, x, base);
    }
    fn shifted(&self, v: Value) -> Option<(Value, u32, bool)> {
        let zext = |s: &Self, v: Value| match s.takes(v)? {
            Inst::Cast(CastOp::Zext, _, x) if s.ty(x) == Type::I32 && !s.upper_zero(x) => Some(x),
            _ => None,
        };
        if let Some(x) = zext(self, v) {
            return Some((x, 0, true));
        }
        match self.takes(v)? {
            Inst::Bin(BinOp::Shl, x, k) if let Some(k @ 1..=3) = self.iconst(k) => Some(match zext(self, x) {
                Some(x) => (x, k as u32, true),
                None => (x, k as u32, false),
            }),
            _ => None,
        }
    }

    fn mul(&mut self, d: VReg, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        if let Some(c) = self.iconst(b) {
            let x = self.low_reg(a, bits);
            return self.mul_const(d, x, c, ty);
        }
        if bits == 64
            && let (Some(Inst::Cast(CastOp::Zext, _, x)), Some(Inst::Cast(CastOp::Zext, _, y))) = (self.takes(a), self.takes(b))
            && self.ty(x) == Type::I32
            && self.ty(y) == Type::I32
            && !self.upper_zero(x)
            && !self.upper_zero(y)
        {
            return self.whole_product(d, x, y, false);
        }
        let (x, y) = (self.low_reg(a, bits), self.low_reg(b, bits));
        self.rrr(if bits == 32 { MULW } else { MUL }, d, x, y);
    }
    fn whole_product(&mut self, d: VReg, a: Value, b: Value, signed: bool) {
        if self.ty(a) == Type::I32 && !signed {
            let (x, y) = (self.reg(a), self.reg(b));
            let (s, t) = (self.gpr(), self.gpr());
            self.by(SLLI, s, x, 32);
            self.by(SLLI, t, y, 32);
            return self.rrr(MULHU, d, s, t);
        }
        let (x, y) = (self.ext(a, signed), self.ext(b, signed));
        self.rrr(MUL, d, x, y);
    }
    pub fn mul_const(&mut self, d: VReg, x: VReg, c: i64, ty: Type) {
        let word = ty == Type::I32;
        let c = if ty.scalar_bits() <= 32 { c as i32 as i64 } else { c };
        let (shl, add, sub) = if word { (SLLIW, ADDW, SUBW) } else { (SLLI, ADD, SUB) };
        if c == 0 {
            let z = self.int(0);
            return self.copy(d, z);
        }
        if c == 1 {
            return if word { self.rri(ADDIW, d, x, 0) } else { self.copy(d, x) };
        }
        let u = if word { c as u32 as u64 } else { c as u64 };
        let even = u.trailing_zeros();
        if u.is_power_of_two() {
            return self.by(shl, d, x, even);
        }
        let n = c.unsigned_abs();
        if c < 0 && n.is_power_of_two() {
            let t = self.gpr();
            self.by(SLLI, t, x, n.trailing_zeros());
            return self.from_zero(sub, d, t);
        }
        if self.has(Feature::Zba) && c > 0 && !word {
            const TIMES: [(u64, u32); 3] = [(3, 1), (5, 2), (9, 3)];
            for (f, by) in TIMES {
                let left = u >> even;
                if left == f {
                    let t = if even == 0 { d } else { self.gpr() };
                    self.add_shifted(t, x, x, by, false);
                    return if even == 0 { () } else { self.by(shl, d, t, even) };
                }
                if even == 0
                    && left % f == 0
                    && let Some((_, more)) = TIMES.iter().find(|t| t.0 == left / f)
                {
                    let t = self.gpr();
                    self.add_shifted(t, x, x, by, false);
                    return self.add_shifted(d, t, t, *more, false);
                }
            }
        }
        if c > 0 && (n - 1).is_power_of_two() {
            let t = self.gpr();
            self.by(SLLI, t, x, (n - 1).trailing_zeros());
            return self.rrr(add, d, t, x);
        }
        if (n + 1).is_power_of_two() {
            let t = self.gpr();
            self.by(SLLI, t, x, (n + 1).trailing_zeros());
            return if c > 0 { self.rrr(sub, d, t, x) } else { self.rrr(sub, d, x, t) };
        }
        let k = self.int(c);
        self.rrr(if word { MULW } else { MUL }, d, x, k);
    }

    fn and(&mut self, d: VReg, a: Value, b: Value, bits: u32) {
        if let Some(c) = self.iconst(b) {
            let m = c as u64 & low_mask(bits);
            if m & m.wrapping_add(1) == 0
                && !fits12(m as i64)
                && m != low_mask(bits)
                && let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, k)) = self.takes(a)
                && let Some(k) = self.iconst(k)
                && k as u32 & (bits - 1) == k as u32
                && k as u32 + m.count_ones() <= bits
            {
                let (x, t, len) = (self.reg(x), self.gpr(), m.count_ones());
                self.by(SLLI, t, x, 64 - len - k as u32);
                return self.by(SRLI, d, t, 64 - len);
            }
            let x = self.reg(a);
            return self.and_constant(d, x, c, bits);
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(x) = self.inverted(q) {
                let (p, x) = (self.reg(p), self.reg(x));
                return self.and_not(d, p, x);
            }
            if let Some(Inst::Cast(CastOp::Sext, _, c)) = self.takes(q)
                && self.ty(c) == Type::B1
            {
                let p = self.reg(p);
                let c = self.cond(c);
                return self.keep_if(d, c, p);
            }
        }
        let (x, y) = (self.reg(a), self.reg(b));
        self.rrr(AND, d, x, y);
    }

    fn shift_count(&mut self, b: Value, bits: u32) -> VReg {
        let hw = if bits == 64 { 63 } else { 31 };
        let mut v = b;
        while bits >= 32 && !self.needed(v) {
            v = match self.def(v) {
                Some(Inst::Bin(BinOp::And, x, m)) if self.iconst(m).is_some_and(|m| m & hw == hw) => x,
                Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::Exact, _, x)) if matches!(self.ty(x), Type::I8 | Type::I16 | Type::I32 | Type::I64) => x,
                _ => break,
            };
        }
        let n = self.reg(v);
        if bits >= 32 {
            return n;
        }
        let t = self.gpr();
        self.rri(ANDI, t, n, bits as i64 - 1);
        t
    }
    fn shift(&mut self, d: VReg, o: BinOp, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        let signed = o == BinOp::AShr;
        let Some(k) = self.iconst(b).map(|k| k as u32 & (bits - 1)) else {
            let x = if o == BinOp::Shl || bits == 32 { self.low_reg(a, bits) } else { self.ext(a, signed) };
            let n = self.shift_count(b, bits);
            let form = match (o, bits) {
                (BinOp::Shl, 32) => SLLW,
                (BinOp::Shl, _) => SLL,
                (BinOp::LShr, 32) => SRLW,
                (BinOp::LShr, _) => SRL,
                (_, 32) => SRAW,
                _ => SRA,
            };
            return self.rrr(form, d, x, n);
        };
        if o == BinOp::Shl {
            if bits == 64
                && let Some(Inst::Cast(CastOp::Zext, _, x)) = self.takes(a)
                && self.ty(x) == Type::I32
                && !self.upper_zero(x)
                && k <= 32
            {
                let x = self.reg(x);
                if self.has(Feature::Zba) {
                    return self.by(SLLI_UW, d, x, k);
                }
                if k == 32 {
                    return self.by(SLLI, d, x, 32);
                }
                let t = self.gpr();
                self.by(SLLI, t, x, 32);
                return self.by(SRLI, d, t, 32 - k);
            }
            let x = self.low_reg(a, bits);
            return self.by(if bits == 32 { SLLIW } else { SLLI }, d, x, k);
        }
        if bits >= 32 {
            let form = match (bits, signed) {
                (32, true) => SRAIW,
                (32, false) => SRLIW,
                (_, true) => SRAI,
                _ => SRLI,
            };
            let x = self.low_reg(a, bits);
            return self.by(form, d, x, k);
        }
        let form = if signed { SRAI } else { SRLI };
        if if signed { self.upper_sign(a) } else { self.upper_zero(a) } {
            let x = self.reg(a);
            return self.by(form, d, x, k);
        }
        let (x, t) = (self.reg(a), self.gpr());
        self.by(SLLI, t, x, 64 - bits);
        self.by(form, d, t, 64 - bits + k);
    }
    fn rotate(&mut self, d: VReg, o: BinOp, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        let left = o == BinOp::Rotl;
        let word = bits == 32;
        let known = self.iconst(b).map(|c| (if left { c.wrapping_neg() } else { c }) as u32 & (bits - 1));
        if bits >= 32 && self.has(Feature::Zbb) {
            let x = self.low_reg(a, bits);
            if let Some(c) = known {
                return self.by(if word { RORIW } else { RORI }, d, x, c);
            }
            let n = self.shift_count(b, bits);
            let form = match (left, word) {
                (true, true) => ROLW,
                (true, false) => ROL,
                (false, true) => RORW,
                _ => ROR,
            };
            return self.rrr(form, d, x, n);
        }
        if let Some(c) = known {
            let x = if bits < 32 { self.ext(a, false) } else { self.reg(a) };
            if c == 0 {
                return self.copy(d, x);
            }
            let (up, down) = (self.gpr(), self.gpr());
            self.by(if word { SLLIW } else { SLLI }, up, x, bits - c);
            self.by(if word { SRLIW } else { SRLI }, down, x, c);
            return self.rrr(OR, d, up, down);
        }
        if bits >= 32 {
            let (x, n) = (self.reg(a), self.shift_count(b, bits));
            let (back, up, down) = (self.gpr(), self.gpr(), self.gpr());
            self.from_zero(SUBW, back, n);
            let (l, r) = if left { (n, back) } else { (back, n) };
            self.rrr(if word { SLLW } else { SLL }, up, x, l);
            self.rrr(if word { SRLW } else { SRL }, down, x, r);
            return self.rrr(OR, d, up, down);
        }
        let mut n = self.reg(b);
        if left {
            let t = self.gpr();
            self.from_zero(SUB, t, n);
            n = t;
        }
        let (x, high, both, by) = (self.ext(a, false), self.gpr(), self.gpr(), self.gpr());
        self.by(SLLI, high, x, bits);
        self.rrr(OR, both, x, high);
        self.rri(ANDI, by, n, bits as i64 - 1);
        self.rrr(SRL, d, both, by);
    }

    fn saturating(&mut self, d: VReg, o: BinOp, a: Value, b: Value, bits: u32) {
        use BinOp::*;
        let signed = matches!(o, SAddSat | SSubSat);
        let adds = matches!(o, SAddSat | UAddSat);
        let word = bits == 32;
        let (x, y) = (self.ext(a, signed), self.ext(b, signed));
        let s = self.gpr();
        let form = match (word && !signed, adds) {
            (true, true) => ADDW,
            (true, false) => SUBW,
            (_, true) => ADD,
            _ => SUB,
        };
        self.rrr(form, s, x, y);
        if o == USubSat {
            return self.keep_if(d, Cnd::Is(BGEU, x, y), s);
        }
        if bits < 32 {
            let limit = |s: &mut Self, c: i64| s.int(c);
            if !signed {
                let most = limit(self, low_mask(bits) as i64);
                return self.min_max(d, SMin, s, most);
            }
            let (t, most, least) = (self.gpr(), limit(self, low_mask(bits - 1) as i64), limit(self, -1 << (bits - 1)));
            self.min_max(t, SMin, s, most);
            return self.min_max(d, SMax, t, least);
        }
        if o == UAddSat {
            let (over, mask) = (self.gpr(), self.gpr());
            self.rrr(SLTU, over, s, x);
            self.from_zero(SUB, mask, over);
            return self.rrr(OR, d, s, mask);
        }
        let (sign, limit) = (self.gpr(), self.gpr());
        if word {
            let w = self.gpr();
            self.rri(ADDIW, w, s, 0);
            self.by(SRAI, sign, s, 63);
            let most = self.int(i32::MAX as i64);
            self.rrr(XOR, limit, sign, most);
            return self.choose(d, Cnd::Is(BEQ, w, s), w, limit);
        }
        let (p, q, both) = (self.gpr(), self.gpr(), self.gpr());
        self.rrr(XOR, p, x, s);
        self.rrr(XOR, q, y, if adds { s } else { x });
        self.rrr(AND, both, p, q);
        self.by(SRAI, sign, x, 63);
        let most = self.int(i64::MAX);
        self.rrr(XOR, limit, sign, most);
        let zero = self.int(0);
        self.choose(d, Cnd::Is(BLT, both, zero), limit, s);
    }

    pub fn overflows(&mut self, o: CkOp, a: Value, b: Value, first: Value) -> Cnd {
        let commutes = matches!(o, CkOp::SAdd | CkOp::UAdd | CkOp::SMul | CkOp::UMul);
        let is_carried = |v: Value| matches!(self.f.values[v].def, Def::Param(b, _) if b != Function::ENTRY);
        let swaps = self.iconst(a).is_some() || self.iconst(b).is_none() && is_carried(a) && !is_carried(b);
        let (a, b) = if commutes && swaps { (b, a) } else { (a, b) };
        let bits = self.ty(a).scalar_bits();
        let word = bits == 32;
        let used = self.needed(first);
        let d = if used { self.reg(first) } else { self.gpr() };
        let signed = matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
        if matches!(o, CkOp::SMul | CkOp::UMul) {
            if bits == 64 {
                let (x, y, high) = (self.reg(a), self.reg(b), self.gpr());
                self.rrr(if signed { MULH } else { MULHU }, high, x, y);
                if used || signed {
                    self.rrr(MUL, d, x, y);
                }
                if !signed {
                    return Cnd::Is(BNE, high, self.int(0));
                }
                let sign = self.gpr();
                self.by(SRAI, sign, d, 63);
                return Cnd::Is(BNE, high, sign);
            }
            let p = self.gpr();
            self.whole_product(p, a, b, signed);
            return self.fits(d, p, bits, signed);
        }
        let adds = o.wrapping() == BinOp::Add;
        let known = self.iconst(b).map(|c| match (bits, signed) {
            (64, _) => c,
            (32, _) => c as i32 as i64,
            (_, true) => c << (64 - bits) >> (64 - bits),
            _ => c & low_mask(bits) as i64,
        });
        if known == Some(0) {
            let x = self.ext(a, signed);
            self.copy(d, x);
            return Cnd::Known(false);
        }
        if bits >= 32
            && let Some(c) = known
        {
            let x = self.reg(a);
            let ty = self.ty(a);
            self.add_imm(ty, d, x, if adds { c } else { c.wrapping_neg() });
            return match (signed, adds) {
                (true, _) => {
                    let grows = adds == (c >= 0);
                    if grows { Cnd::Is(BLT, d, x) } else { Cnd::Is(BLT, x, d) }
                }
                (false, true) if c == 1 => Cnd::Is(BEQ, d, self.int(0)),
                (false, true) => Cnd::Is(BLTU, d, x),
                _ => Cnd::Is(BLTU, x, self.int(c)),
            };
        }
        let form = if adds { ADD } else { SUB };
        if bits < 32 || signed && word {
            let (x, y, s) = (self.ext(a, signed), self.ext(b, signed), self.gpr());
            self.rrr(form, s, x, y);
            return self.fits(d, s, bits, signed);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        let is_known = signed && (self.is_positive(b, LOOKS) || adds && self.is_positive(a, LOOKS));
        let t = self.gpr();
        if signed && adds && !is_known {
            self.rri(SLTI, t, y, 0);
        }
        self.rrr(if word { if adds { ADDW } else { SUBW } } else { form }, d, x, y);
        if is_known {
            return match adds {
                true => Cnd::Is(BLT, d, if self.is_positive(b, LOOKS) { x } else { y }),
                false => Cnd::Is(BLT, x, d),
            };
        }
        if !signed {
            return if adds { Cnd::Is(BLTU, d, x) } else { Cnd::Is(BLTU, x, y) };
        }
        let s = self.gpr();
        if adds {
            self.rrr(SLT, s, d, x);
        } else {
            self.rrr(SLT, s, x, y);
            self.rri(SLTI, t, d, 0);
        }
        Cnd::Is(BNE, s, t)
    }
    fn fits(&mut self, d: VReg, whole: VReg, bits: u32, signed: bool) -> Cnd {
        if bits == 32 {
            self.rri(ADDIW, d, whole, 0);
            if signed {
                return Cnd::Is(BNE, d, whole);
            }
            let high = self.gpr();
            self.by(SRLI, high, whole, 32);
            return Cnd::Is(BNE, high, self.int(0));
        }
        self.widen(d, whole, bits, signed);
        Cnd::Is(BNE, d, whole)
    }
    fn add_with_carry(&mut self, subtracts: bool, a: Value, b: Value, c: Value, r: Value) -> Cnd {
        let (x, y) = (self.reg(a), self.reg(b));
        let d = if self.needed(r) { self.reg(r) } else { self.gpr() };
        let out = self.needed(Value(r.0 + 1));
        let known = self.iconst(c).map(|c| c & 1);
        let held = self.reg(c);
        let (s, first) = (if known == Some(0) { d } else { self.gpr() }, self.gpr());
        self.rrr(if subtracts { SUB } else { ADD }, s, x, y);
        if out {
            if subtracts { self.rrr(SLTU, first, x, y) } else { self.rrr(SLTU, first, s, x) }
        }
        if known == Some(0) {
            return Cnd::Truth(first, true);
        }
        self.rrr(if subtracts { SUB } else { ADD }, d, s, held);
        let (second, either) = (self.gpr(), self.gpr());
        if out {
            if subtracts { self.rrr(SLTU, second, s, held) } else { self.rrr(SLTU, second, d, s) }
            self.rrr(OR, either, first, second);
        }
        Cnd::Truth(either, true)
    }

    fn div(&mut self, d: VReg, o: BinOp, a: Value, b: Value, bits: u32) {
        let word = bits <= 32;
        let signed = matches!(o, BinOp::SDiv | BinOp::SRem);
        let rem = matches!(o, BinOp::URem | BinOp::SRem);
        let known = self.iconst(b).map(|k| if signed { k << (64 - bits) >> (64 - bits) } else { k & low_mask(bits) as i64 }).filter(|k| *k != 0);
        if let Some(k) = known {
            return if signed { self.div_signed(d, a, k, bits, rem) } else { self.div_unsigned(d, a, k as u64, bits, rem) };
        }
        let (x, y) = (self.ext(a, signed), self.ext(b, signed));
        let form = match (o, word) {
            (BinOp::UDiv, true) => DIVUW,
            (BinOp::UDiv, false) => DIVU,
            (BinOp::SDiv, true) => DIVW,
            (BinOp::SDiv, false) => DIV,
            (BinOp::URem, true) => REMUW,
            (BinOp::URem, false) => REMU,
            (_, true) => REMW,
            _ => REM,
        };
        self.rrr(form, d, x, y);
    }
    fn left_over(&mut self, d: VReg, x: VReg, q: VReg, k: i64, word: bool) {
        let p = self.gpr();
        self.mul_const(p, q, k, if word { Type::I32 } else { Type::I64 });
        self.rrr(if word { SUBW } else { SUB }, d, x, p);
    }
    fn div_unsigned(&mut self, d: VReg, a: Value, k: u64, bits: u32, rem: bool) {
        let word = bits <= 32;
        if k.is_power_of_two() {
            let n = k.trailing_zeros();
            if rem {
                let x = self.reg(a);
                return self.and_constant(d, x, (k - 1) as i64, 64);
            }
            let x = self.ext(a, false);
            return if n == 0 { self.copy(d, x) } else { self.by(if bits == 32 { SRLIW } else { SRLI }, d, x, n) };
        }
        let x = self.ext(a, false);
        if k > low_mask(bits) >> 1 {
            let c = self.int(if bits == 32 { k as i32 as i64 } else { k as i64 });
            if rem {
                let (one, all) = (self.gpr(), self.gpr());
                self.rrr(SLTU, one, x, c);
                self.rri(ADDI, all, one, -1);
                let part = self.gpr();
                self.rrr(AND, part, all, c);
                return self.rrr(if word { SUBW } else { SUB }, d, x, part);
            }
            return self.set_from(Cnd::Is(BGEU, x, c), d);
        }
        let q = if rem { self.gpr() } else { d };
        if bits < 32 {
            let by = bits + k.next_power_of_two().trailing_zeros();
            let c = self.int((1u64 << by).div_ceil(k) as i64);
            let p = self.gpr();
            self.rrr(MUL, p, x, c);
            self.by(SRLI, q, p, by);
        } else if bits == 32 {
            let mut by = k.next_power_of_two().trailing_zeros();
            let mut m = (1u64 << (32 + by)).div_ceil(k);
            while m & 1 == 0 && by > 0 {
                m >>= 1;
                by -= 1;
            }
            let p = self.gpr();
            if self.upper_zero(a) && m < 1 << 32 {
                let c = self.int(m as i64);
                self.rrr(MUL, p, x, c);
                self.by(SRLI, q, p, 32 + by);
            } else {
                let (high, c) = (self.gpr(), self.int(m as i64));
                self.by(SLLI, high, x, 32);
                self.rrr(MULHU, p, high, c);
                if by == 0 { self.rri(ADDIW, q, p, 0) } else { self.by(SRLI, q, p, by) }
            }
        } else {
            let m = magic::unsigned(64, k);
            let mut y = x;
            if m.pre > 0 {
                y = self.gpr();
                self.by(SRLI, y, x, m.pre);
            }
            let c = self.int(m.mul as i64);
            let direct = !m.add && m.post == 0;
            let h = if direct { q } else { self.gpr() };
            self.rrr(MULHU, h, y, c);
            if m.add {
                let (t, half, u) = (self.gpr(), self.gpr(), if m.post == 1 { q } else { self.gpr() });
                self.rrr(SUB, t, x, h);
                self.by(SRLI, half, t, 1);
                self.rrr(ADD, u, half, h);
                if m.post != 1 {
                    self.by(SRLI, q, u, m.post - 1);
                }
            } else if !direct {
                self.by(SRLI, q, h, m.post);
            }
        }
        if rem {
            self.left_over(d, x, q, k as i64, word);
        }
    }
    fn div_signed(&mut self, d: VReg, a: Value, k: i64, bits: u32, rem: bool) {
        let word = bits <= 32;
        let x = self.ext(a, true);
        let (sub, add, right) = if word { (SUBW, ADDW, SRAIW) } else { (SUB, ADD, SRAI) };
        if matches!(k, 1 | -1) {
            if rem {
                let z = self.int(0);
                return self.copy(d, z);
            }
            return if k == 1 { self.copy(d, x) } else { self.from_zero(sub, d, x) };
        }
        if k.unsigned_abs().is_power_of_two() {
            let n = k.unsigned_abs().trailing_zeros();
            let (sign, bias, sum) = (self.gpr(), self.gpr(), self.gpr());
            self.by(SRAI, sign, x, 63);
            self.by(SRLI, bias, sign, 64 - n);
            self.rrr(add, sum, x, bias);
            if rem {
                let whole = self.gpr();
                self.and_constant(whole, sum, -1 << n, 64);
                return self.rrr(sub, d, x, whole);
            }
            let q = if k > 0 { d } else { self.gpr() };
            self.by(right, q, sum, n);
            if k < 0 {
                self.from_zero(sub, d, q);
            }
            return;
        }
        let q = if rem { self.gpr() } else { d };
        let (one, h) = (self.gpr(), self.gpr());
        if word {
            let (m, s) = magic::signed(32, k);
            let whole = if k > 0 && m < 0 {
                m + (1i64 << 32)
            } else if k < 0 && m > 0 {
                m - (1i64 << 32)
            } else {
                m
            };
            let (c, p) = (self.int(whole), self.gpr());
            self.rrr(MUL, p, x, c);
            self.by(SRLI, one, p, 63);
            self.by(SRAI, h, p, 32 + s);
        } else {
            let (m, s) = magic::signed(64, k);
            let (c, p) = (self.int(m), self.gpr());
            self.rrr(MULH, p, x, c);
            let mut t = p;
            if (k > 0) != (m > 0) {
                t = self.gpr();
                self.rrr(if k > 0 { ADD } else { SUB }, t, p, x);
            }
            self.by(SRLI, one, t, 63);
            if s == 0 { self.copy(h, t) } else { self.by(SRAI, h, t, s) }
        }
        self.rrr(add, q, h, one);
        if rem {
            self.left_over(d, x, q, k, word);
        }
    }

    fn un(&mut self, r: Value, o: UnOp, a: Value) {
        let ty = self.ty(a);
        let bits = ty.scalar_bits();
        let word = bits == 32;
        let d = self.reg(r);
        if ty == Type::B1 {
            if matches!(o, UnOp::Not | UnOp::Clz | UnOp::Ctz) {
                if !self.needed(a) && self.single(a) {
                    let c = self.cond(a).negate();
                    return self.set_from(c, d);
                }
                let x = self.reg(a);
                return self.rri(XORI, d, x, 1);
            }
            let x = self.reg(a);
            return self.copy(d, x);
        }
        match o {
            UnOp::Neg => {
                let x = self.low_reg(a, bits);
                self.from_zero(if word { SUBW } else { SUB }, d, x);
            }
            UnOp::Not => {
                let x = self.reg(a);
                self.rri(XORI, d, x, -1);
            }
            UnOp::Abs => {
                let x = self.ext(a, true);
                if self.has(Feature::Zbb) {
                    let t = self.gpr();
                    self.from_zero(if word { SUBW } else { SUB }, t, x);
                    return self.rrr(MAX, d, x, t);
                }
                let (sign, t) = (self.gpr(), self.gpr());
                self.by(SRAI, sign, x, 63);
                self.rrr(XOR, t, x, sign);
                self.rrr(if word { SUBW } else { SUB }, d, t, sign);
            }
            UnOp::Popcnt => self.count(d, a),
            UnOp::Clz => self.leading_zeros(d, a),
            UnOp::Ctz => self.trailing_zeros(d, a),
            UnOp::Bswap => self.turn_bytes(d, a),
            UnOp::Bitrev => self.turn_bits(d, a),
            _ => unreachable!("{o:?} of {ty}"),
        }
    }
}
