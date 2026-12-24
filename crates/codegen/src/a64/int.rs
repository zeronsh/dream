use super::address::{load_form, needs_a_register};
use super::compare::{Cnd, masked};
use super::{*, MInst};
use crate::isel::{Am, alu_size, near};
use crate::magic;
use crate::mir::*;
use dream_a64::op::*;
use dream_a64::{Encode, imm};
use dream_base::List;
use dream_ir::*;

const FULL_MASK: u64 = u64::MAX;

fn low_mask(bits: u32) -> u64 {
    if bits == 0 { 0 } else { FULL_MASK >> (64 - bits) }
}
fn field_of(mask: u64) -> Option<(u32, u32)> {
    let at = mask.trailing_zeros();
    let len = (mask >> (at & 63)).trailing_ones();
    (mask != 0 && mask >> at == low_mask(len)).then_some((at, len))
}

impl Isel<'_, A64> {
    pub fn instruction(&mut self, i: InstId) {
        use Inst::*;
        let node = &self.f.insts[i];
        let r = node.first;
        match node.op {
            Nop | Assume(_) | Valid(..) => {}
            MaskLoad(..) | MaskStore(..) => unreachable!("masked accesses are expanded"),
            Iconst(..) | Fconst(..) | Vconst(..) | FuncAddr(_) => {}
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
                self.put(Kind::Move, word(|e| e.mov(Width::X, O, abi::THREAD)), d, &[]);
            }
            Check(v, code) => {
                let c = self.cond(v).negate();
                self.trap_on(c, code);
            }
            Ck(o, a, b) => {
                let c = self.overflows(o, a, b, r);
                self.trap_on(c, TrapCode::Overflow);
            }
            Ovf(o, a, b) => {
                let flag = Value(r.0 + 1);
                let c = self.overflows(o, a, b, r);
                let joined = matches!((o, c), (CkOp::UAdd, Cnd::Is(Cond::Hs)) | (CkOp::USub, Cnd::Is(Cond::Lo))) && self.joins_carry(flag);
                if self.needed(flag) && !(joined && self.single(flag)) {
                    let d = self.reg(flag);
                    self.set_from(c, d);
                }
            }
            Carry(subtracts, a, b, c) => {
                let flag = Value(r.0 + 1);
                let joined = self.joins_carry(flag);
                let k = self.add_with_carry(subtracts, a, b, c, r);
                if self.needed(flag) && !(joined && self.single(flag)) {
                    let d = self.reg(flag);
                    self.set_from(k, d);
                }
            }
            MulWide(signed, a, b) => {
                let (lo, hi) = (Value(r.0), Value(r.0 + 1));
                let (x, y) = (self.reg(a), self.reg(b));
                if self.needed(lo) {
                    let d = self.reg(lo);
                    self.put(Kind::Mul, word(|e| e.alu(MUL, Width::X, O, O, O)), d, &[x, y]);
                }
                if self.needed(hi) {
                    let d = self.reg(hi);
                    self.put(Kind::MulWide, word(|e| e.wide3(if signed { SMULH } else { UMULH }, O, O, O)), d, &[x, y]);
                }
            }
            Load(ty, p, off, m) => self.load(r, ty, p, off, m),
            Store(v, p, off, m) => self.store(v, p, off, m),
            Addr { base, index, scale, disp } => self.addr(r, base, index, scale, disp),
            Call(callee, args) => self.call_inst(i, callee, args),
            Syscall(l) => self.syscall(r, l),
            Privileged(op, n, a, b) => self.privileged(op, n, [a, b], r),
            BlackBox(a) => {
                for k in 0..self.parts_of(self.ty(a)) {
                    let d = self.part(r, k);
                    let s = self.part(a, k);
                    self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::BlackBox, 8) }, &[Opnd::reg(d)], &[Opnd::reg(s)]);
                }
            }
            CycleCount => {
                let d = self.reg(r);
                let i = plain(Kind::Move, word(|e| e.mrs(O, CNTVCT_EL0)));
                self.push(MInst { flags: MInst::EFFECT, ..i }, &[Opnd::reg(d)], &[]);
            }
            SwitchStack { save, to, arg, block } => {
                let (a, b, s) = (self.reg(arg), self.reg(to), self.reg(save));
                let d = self.reg(r);
                let i = MInst { flags: EVERYTHING, sub: block.is_some() as u8, ..MInst::new(Op::SwitchStack, 8) };
                let mut uses = vec![Opnd::fixed(s, R::X1), Opnd::fixed(b, R::X2), Opnd::fixed(a, R::X0)];
                if block.is_some() {
                    uses.push(Opnd::fixed(self.reg(block), R::X3));
                }
                self.push(i, &[Opnd::fixed(d, R::X0)], &uses);
            }
            Prefetch(p) => {
                let am = self.amode(p, 0, 3);
                self.push_mem(MInst { vop: Code(PRFM.0), flags: MInst::EFFECT, ..MInst::new(Op::Load, 8) }, &[], &[], am);
            }
            Pause => self.barrier(ISB),
            Fence(o) => self.fence(o),
            AtomicLoad(ty, p, o) => self.atomic_load(r, ty, p, o),
            AtomicStore(v, p, o) => self.atomic_store(v, p, o),
            AtomicRmw(o, p, v, order) => self.atomic_rmw(r, o, p, v, order),
            CmpXchg(p, e, n, o) => {
                let ok = Value(r.0 + 1);
                let c = self.cmpxchg(r, p, e, n, o);
                if self.needed(ok) {
                    let d = self.reg(ok);
                    self.set_from(c, d);
                }
            }
            MemCopy(d, s, n, _) => self.mem_copy(d, s, n),
            MemMove(d, s, n, _) => self.mem_move(d, s, n),
            MemSet(d, b, n, _) => self.mem_set(d, b, n),
            MemEq(a, b, n) => {
                let c = self.mem_eq(a, b, n);
                let d = self.reg(r);
                self.set_from(c, d);
            }
            MemCmp(a, b, n) => self.mem_cmp(r, a, b, n),
            Bin(o, a, b) => {
                let ty = self.ty(a);
                if !ty.is_gpr() {
                    self.vec_bin(r, o, a, b);
                } else if ty == Type::B1 {
                    self.bin_b1(r, o, a, b);
                } else {
                    self.bin(r, o, a, b, ty);
                }
            }
            Un(o, a) => {
                if self.ty(a).is_gpr() {
                    self.un(r, o, a);
                } else {
                    self.vec_un(r, o, a);
                }
            }
            Cast(o, to, a) => {
                if !to.is_vector() && !self.ty(a).is_vector() {
                    self.cast(r, o, to, a);
                } else {
                    self.vec_cast(r, o, to, a);
                }
            }
            Cmp(k, a, b) => {
                if self.ty(a).is_vector() {
                    self.vec_cmp(r, k, a, b);
                } else {
                    let d = self.reg(r);
                    let c = self.compare(k, a, b, None);
                    self.set_from(c, d);
                }
            }
            Fcmp(k, a, b) => {
                if self.ty(a).is_vector() {
                    self.vec_fcmp(r, k, a, b);
                } else {
                    let d = self.reg(r);
                    let c = self.fcompare(k, a, b, None);
                    self.set_from(c, d);
                }
            }
            Select(k, a, b) => {
                if self.ty(k).is_vector() {
                    self.vec_select(r, k, a, b);
                } else {
                    self.select(r, k, a, b);
                }
            }
            Fma(a, b, k) => self.fma(r, a, b, k),
            Splat(ty, a) => self.splat(r, ty, a),
            Extract(a, k) => self.extract(r, a, k as u32),
            Insert(a, b, k) => self.insert(r, a, b, k as u32),
            Shuffle(a, b, m) => self.shuffle(r, a, b, m),
            ShuffleBytes(a, b) => self.shuffle_bytes(r, a, b),
            Reduce(o, a) => self.reduce(r, o, a),
            Digest(o, a, b) => self.digest(r, o, a, b),
            Sha(o, a, b, c) => self.sha(r, o, a, b, c),
        }
    }

    fn far_address(&mut self, r: Value, base: Remat, o: i32) {
        let d = self.reg(r);
        let base = self.constant(base, 8);
        self.add_imm(8, d, base, o as i64);
    }
    fn aligned_slot(&mut self, r: Value, s: Slot, o: i32) {
        let align = 1i64 << self.f.slots[s].align_log2;
        let t = self.constant(Remat::Slot(s.0, align as i32 - 16), 8);
        let u = if o == 0 { self.reg(r) } else { self.gpr() };
        self.put(Kind::AluImm, word(|e| e.logic_field(AND, Width::X, O, O, imm::logical(-align as u64, 64).unwrap())), u, &[t]);
        if o != 0 {
            let d = self.reg(r);
            self.add_imm(8, d, u, o as i64);
        }
    }
    fn privileged(&mut self, op: PrivilegedOp, n: u32, args: [Value; 2], r: Value) {
        let mut uses = vec![];
        for (v, p) in args.into_iter().zip([R::X0, R::X1]).take(op.takes()) {
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, p));
        }
        let d = self.reg(r);
        let i = MInst { flags: EVERYTHING, sub: op as u8, imm: n as i32, ..MInst::new(Op::Privileged, 8) };
        self.push(i, &[Opnd::fixed(d, R::X0)], &uses);
    }
    fn syscall(&mut self, r: Value, l: List<Value>) {
        const ARGS: [R; 8] = [R::X8, R::X0, R::X1, R::X2, R::X3, R::X4, R::X5, R::X6];
        let vals = &self.f.vals[l];
        let mut uses = vec![];
        for (&v, &p) in vals.iter().zip(&ARGS) {
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, p));
        }
        let d = self.reg(r);
        let i = MInst { flags: EVERYTHING, imm: if self.cx.target.os.is_apple() { 2 } else { self.cx.target.os.is_bsd() as i32 }, ..MInst::new(Op::Syscall, 8) };
        self.push(i, &[Opnd::fixed(d, R::X0)], &uses);
    }

    pub fn takes(&self, v: Value) -> Option<Inst> {
        if self.single(v) && !self.needed(v) && self.def_block(v) == self.cur { self.def(v) } else { None }
    }
    pub fn fold_load(&mut self, v: Value, log2: u32) -> Option<Am> {
        let (i, p, off) = self.load_source(v)?;
        self.mark_done(i);
        let m = self.memory_of(i);
        Some(self.amode(p, off, log2).within(m))
    }

    pub fn mov32(&mut self, d: VReg, s: VReg) {
        self.put_from_zero(Kind::Move, word(|e| e.alu(ORR, Width::W, O, O, O)), d, s);
    }
    pub fn upper_zero(&self, v: Value) -> bool {
        let ty = self.ty(v);
        let Some(op) = self.def(v) else { return self.zeroed.contains(v.0 as usize) };
        if ty == Type::I32 {
            return match op {
                Inst::Ck(o, ..) => o != CkOp::SMul,
                Inst::Ovf(o, ..) => !matches!(o, CkOp::SMul | CkOp::UMul),
                Inst::Bin(..) | Inst::Load(..) | Inst::Select(..) | Inst::Iconst(..) | Inst::Un(..) | Inst::Extract(..) => true,
                Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::FpToSi | CastOp::FpToUi, ..) => true,
                Inst::Cast(CastOp::Trunc, _, x) => self.ty(x) == Type::I64 && self.possible_bits(x) >> 32 == 0,
                _ => false,
            };
        }
        let narrow = matches!(ty, Type::I8 | Type::I16);
        match op {
            Inst::Load(..) => ty.is_gpr() && ty.bytes() < 8,
            Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem | BinOp::UMin | BinOp::UMax, ..) => narrow,
            Inst::Bin(BinOp::And, _, b) => narrow && self.iconst(b).is_some_and(|c| c >= 0),
            Inst::Ck(CkOp::UAdd | CkOp::USub | CkOp::UMul, ..) => narrow,
            Inst::Cast(CastOp::Zext, ..) => narrow,
            Inst::Cast(CastOp::Trunc, ..) => ty == Type::B1,
            Inst::Extract(..) => narrow,
            Inst::Iconst(_, c) => c >= 0 && c as u64 <= low_mask(ty.scalar_bits()),
            Inst::Cmp(..) | Inst::Fcmp(..) => ty == Type::B1,
            Inst::Ovf(..) | Inst::Carry(..) => matches!(self.f.values[v].def, Def::Inst(_, 1)),
            _ => false,
        }
    }
    pub fn ext(&mut self, v: Value, signed: bool) -> VReg {
        let ty = self.ty(v);
        let bits = ty.scalar_bits();
        if bits >= 32 {
            return self.reg(v);
        }
        if let Some(c) = self.iconst(v) {
            return self.int(if signed && bits > 1 { c << (64 - bits) >> (64 - bits) & 0xffff_ffff } else { c & low_mask(bits) as i64 });
        }
        if !(signed && bits > 1) && self.upper_zero(v) {
            return self.reg(v);
        }
        let d = self.gpr();
        self.extend_to(v, signed && bits > 1, 4, d);
        d
    }
    pub fn extend_to(&mut self, v: Value, signed: bool, size: u8, d: VReg) {
        let ty = self.ty(v);
        let bits = ty.scalar_bits();
        if signed
            && bits > 1
            && self.load_foldable(v)
        {
            let form = match (bits, size) {
                (8, 4) => LDRSB_W,
                (8, _) => LDRSB_X,
                (16, 4) => LDRSH_W,
                (16, _) => LDRSH_X,
                _ => LDRSW,
            };
            let am = self.fold_load(v, form.log2()).unwrap();
            return self.load_as(form, d, am, MInst::READS);
        }
        let x = self.reg(v);
        match (bits, signed) {
            (32, false) => self.mov32(d, x),
            (_, false) => self.put(Kind::Extend, word(|e| e.logic_field(AND, Width::W, O, O, imm::logical(low_mask(bits), 32).unwrap())), d, &[x]),
            _ => self.put(Kind::SignExtend, word(|e| e.field(SBFM, width_of(size), O, O, 0, bits)), d, &[x]),
        }
    }
    pub fn sext_to(&mut self, v: Value, size: u8, d: VReg) {
        if self.ty(v).bytes() >= size as u32 {
            let s = self.reg(v);
            return self.copy(d, s);
        }
        self.extend_to(v, true, size, d);
    }

    fn cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        match o {
            CastOp::Zext => {
                let d = self.reg(r);
                if self.upper_zero(a) {
                    let x = self.reg(a);
                    return self.as_one(d, x);
                }
                if from == Type::B1 && !self.needed(a) && self.single(a) {
                    let c = self.cond(a);
                    return self.set_from(c, d);
                }
                if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, ..)) = self.widened_shift(a) {
                    let Some(Inst::Cast(_, _, s)) = self.def(a) else { unreachable!() };
                    let Some(Inst::Bin(_, x, k)) = self.def(s) else { unreachable!() };
                    let k = self.iconst(k).unwrap() as u32;
                    let x = self.reg(x);
                    return self.put(Kind::Bzhi, word(|e| e.field(UBFM, Width::X, O, O, k, from.scalar_bits())), d, &[x]);
                }
                self.extend_to(a, false, 4, d);
            }
            CastOp::Sext => {
                let d = self.reg(r);
                let size = alu_size(to);
                if from == Type::B1 {
                    let c = if !self.needed(a) && self.single(a) { self.cond(a) } else { Cnd::Bit { reg: self.reg(a), bit: 0, set: true } };
                    return self.spread_from(c, width_of(size), d);
                }
                self.sext_to(a, size, d);
            }
            CastOp::Trunc | CastOp::Exact => {
                let d = self.reg(r);
                if to == Type::B1 {
                    if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, n)) = self.takes(a)
                        && let Some(n) = self.iconst(n)
                    {
                        let bits = self.ty(x).scalar_bits();
                        let x = self.reg(x);
                        return self.set_from(Cnd::Bit { reg: x, bit: (n as u32 & (bits - 1)) as u8, set: true }, d);
                    }
                    let x = self.reg(a);
                    return self.set_from(Cnd::Bit { reg: x, bit: 0, set: true }, d);
                }
                let x = self.reg(a);
                self.as_one(d, x);
            }
            CastOp::PtrToInt | CastOp::IntToPtr => {
                let d = self.reg(r);
                let x = self.reg(a);
                self.as_one(d, x);
            }
            CastOp::Bitcast if from.is_gpr() && to.is_gpr() => {
                let d = self.reg(r);
                let x = self.reg(a);
                self.as_one(d, x);
            }
            _ => self.float_cast(r, o, from, to, a),
        }
    }
    fn widened_shift(&self, a: Value) -> Option<Inst> {
        let Some(Inst::Cast(CastOp::Trunc, to, s)) = self.takes(a) else { return None };
        let bits = to.scalar_bits();
        let Some(op @ Inst::Bin(BinOp::LShr | BinOp::AShr, x, k)) = self.takes(s) else { return None };
        let whole = self.ty(x).scalar_bits();
        let k = self.iconst(k)?;
        (bits > 1 && whole >= 32 && (0..whole as i64).contains(&k) && k as u32 + bits <= whole).then_some(op)
    }

    pub fn overflows(&mut self, o: CkOp, a: Value, b: Value, first: Value) -> Cnd {
        let commutes = matches!(o, CkOp::SAdd | CkOp::UAdd | CkOp::SMul | CkOp::UMul);
        let (a, b) = if commutes && self.iconst(a).is_some() { (b, a) } else { (a, b) };
        let ty = self.ty(a);
        let bits = ty.scalar_bits();
        let size = alu_size(ty);
        let w = width_of(size);
        let used = self.needed(first);
        let d = if used { self.reg(first) } else { self.gpr() };
        let signed = matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
        if matches!(o, CkOp::SMul | CkOp::UMul) {
            return self.product_overflows(signed, a, b, bits, d, used);
        }
        let adds = o.wrapping() == BinOp::Add;
        let known = self.iconst(b);
        if bits < 32 {
            if known.is_some() || !signed && self.upper_zero(a) && self.upper_zero(b) {
                let x = self.ext(a, signed);
                match known {
                    Some(c) => {
                        let c = if signed { c << (64 - bits) >> (64 - bits) } else { c & low_mask(bits) as i64 };
                        self.add_imm(4, d, x, if adds { c } else { -c });
                    }
                    None => {
                        let y = self.reg(b);
                        self.put(Kind::Alu, word(|e| e.alu(if adds { ADD } else { SUB }, w, O, O, O)), d, &[x, y]);
                    }
                }
                return self.leaves(d, bits, signed);
            }
            let (x, y, high) = (self.reg(a), self.reg(b), self.gpr());
            let by = 32 - bits;
            self.put(Kind::Shift, word(|e| e.lsl(w, O, O, by)), high, &[x]);
            let code = |zero: R| word(|e| e.alu_shift(if adds { ADDS } else { SUBS }, w, zero, O, O, Shift::Lsl, by));
            let c = Cnd::Is(if signed { Cond::Vs } else if adds { Cond::Hs } else { Cond::Lo });
            if !used {
                self.test(Kind::LeaS, code(R::X0), &[high, y]);
                return c;
            }
            let raised = self.gpr();
            self.push(MInst { flags: SETS, ..plain(Kind::LeaS, code(O)) }, &[Opnd::reg(raised)], &[Opnd::reg(high), Opnd::reg(y)]);
            self.put(Kind::Shift, word(|e| if signed { e.asr(w, O, O, by) } else { e.lsr(w, O, O, by) }), d, &[raised]);
            return c;
        }
        let c = Cnd::Is(if signed { Cond::Vs } else if adds { Cond::Hs } else { Cond::Lo });
        let field = known.and_then(|c| {
            if signed {
                let c = if size == 4 { c as i32 as i64 } else { c };
                let least = if size == 4 { i32::MIN as i64 } else { i64::MIN };
                super::address::add_field(size, if adds { c } else { c.wrapping_neg() }).filter(|_| c != least)
            } else {
                imm::arithmetic(masked(c, size)).map(|f| (if adds { ADD } else { SUB }, f))
            }
        });
        let x = self.reg(a);
        if let Some((op, field)) = field {
            let code = word(|e| e.alu_imm12(if op == ADD { ADDS } else { SUBS }, w, O, O, field));
            self.flagged(Kind::AluImm, code, used.then_some(d), &[x]);
            return c;
        }
        let (kind, code, y) = self.second(if adds { ADDS } else { SUBS }, w, b, true);
        self.flagged(kind, code, used.then_some(d), &[x, y]);
        c
    }
    fn flagged(&mut self, kind: Kind, code: Code, d: Option<VReg>, uses: &[VReg]) {
        let Some(d) = d else { return self.test(kind, code, uses) };
        self.put(kind, code, d, uses);
        self.group.last_mut().unwrap().flags |= SETS;
    }
    fn leaves(&mut self, d: VReg, bits: u32, signed: bool) -> Cnd {
        if signed {
            let extend = if bits == 8 { Extend::Sxtb } else { Extend::Sxth };
            self.test(Kind::Lea2, word(|e| e.alu_extend(SUBS, Width::W, O, O, O, extend, 0)), &[d, d]);
        } else {
            let field = imm::logical(!low_mask(bits) & 0xffff_ffff, 32).unwrap();
            self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, Width::W, O, O, field)), &[d]);
        }
        Cnd::Is(Cond::Ne)
    }
    fn product_overflows(&mut self, signed: bool, a: Value, b: Value, bits: u32, d: VReg, used: bool) -> Cnd {
        match bits {
            64 => {
                let (x, y) = (self.reg(a), self.reg(b));
                let high = self.gpr();
                self.put(Kind::MulWide, word(|e| e.wide3(if signed { SMULH } else { UMULH }, O, O, O)), high, &[x, y]);
                if used || signed {
                    self.put(Kind::Mul, word(|e| e.alu(MUL, Width::X, O, O, O)), d, &[x, y]);
                }
                if !signed {
                    return Cnd::Zero { size: 8, reg: high, not: true };
                }
                self.test(Kind::LeaS, word(|e| e.alu_shift(SUBS, Width::X, O, O, O, Shift::Asr, 63)), &[high, d]);
                Cnd::Is(Cond::Ne)
            }
            32 => {
                let (x, y) = (self.reg(a), self.reg(b));
                self.put(Kind::Mul, word(|e| e.wide3(if signed { SMULL } else { UMULL }, O, O, O)), d, &[x, y]);
                if signed {
                    self.test(Kind::Lea2, word(|e| e.alu_extend(SUBS, Width::X, O, O, O, Extend::Sxtw, 0)), &[d, d]);
                } else {
                    let field = imm::logical(!0 << 32, 64).unwrap();
                    self.test(Kind::AluImm, word(|e| e.logic_field(ANDS, Width::X, O, O, field)), &[d]);
                }
                Cnd::Is(Cond::Ne)
            }
            _ => {
                let (x, y) = (self.ext(a, signed), self.ext(b, signed));
                self.put(Kind::Mul, word(|e| e.alu(MUL, Width::W, O, O, O)), d, &[x, y]);
                self.leaves(d, bits, signed)
            }
        }
    }

    fn bin_b1(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        let d = self.reg(r);
        let alu = match o {
            Add | Sub | Xor => EOR,
            And | Mul | UMin | SMax => AND,
            Or | UMax | SMin | UAddSat | SAddSat => ORR,
            AndNot | USubSat | SSubSat => BIC,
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
        if let Some(c) = self.iconst(b) {
            let x = self.reg(a);
            let c = c & 1;
            let same = matches!((alu, c), (EOR | ORR | BIC, 0) | (AND, 1));
            if same {
                return self.copy(d, x);
            }
            if alu != EOR {
                let k = self.int((alu == ORR) as i64);
                return self.copy(d, k);
            }
            return self.put(Kind::AluImm, word(|e| e.logic_field(EOR, Width::W, O, O, imm::logical(1, 32).unwrap())), d, &[x]);
        }
        if self.single(a) && self.single(b) && !self.needed(a) && !self.needed(b) && matches!(o, And | Or) && self.is_chain(a, b) {
            let c = self.join(o == And, a, b, false);
            return self.set_from(c, d);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        self.put(Kind::Alu, word(|e| e.alu(alu, Width::W, O, O, O)), d, &[x, y]);
    }

    pub fn second(&mut self, o: Alu, w: Width, v: Value, extends: bool) -> (Kind, Code, VReg) {
        if self.ty(v).scalar_bits() == w.bits()
            && let Some(op) = self.takes(v)
        {
            if extends {
                let (mut from, mut by) = (Some(op), 0);
                if let Inst::Bin(BinOp::Shl, x, k) = op
                    && let Some(k @ 0..=4) = self.iconst(k)
                {
                    from = self.takes(x);
                    by = k as u32;
                }
                if let Some(Inst::Cast(o2 @ (CastOp::Zext | CastOp::Sext), _, x)) = from
                    && let Some(extend) = match (self.ty(x), o2) {
                        (Type::I8, CastOp::Zext) => Some(Extend::Uxtb),
                        (Type::I16, CastOp::Zext) => Some(Extend::Uxth),
                        (Type::I32, CastOp::Zext) => Some(Extend::Uxtw),
                        (Type::I8, _) => Some(Extend::Sxtb),
                        (Type::I16, _) => Some(Extend::Sxth),
                        (Type::I32, _) => Some(Extend::Sxtw),
                        _ => None,
                    }
                    && !self.load_foldable(x)
                    && !(o2 == CastOp::Zext && self.upper_zero(x) && by == 0)
                {
                    let y = self.reg(x);
                    return (Kind::Lea2, word(|e| e.alu_extend(o, w, O, O, O, extend, by)), y);
                }
            }
            if let Inst::Bin(shift, x, k) = op
                && let Some(k) = self.iconst(k)
            {
                let k = k as u32 & (w.bits() - 1);
                let logical = matches!(o, AND | ORR | EOR | BIC | ORN | EON | ANDS | BICS);
                let shift = match shift {
                    BinOp::Shl => Some((Shift::Lsl, k)),
                    BinOp::LShr => Some((Shift::Lsr, k)),
                    BinOp::AShr => Some((Shift::Asr, k)),
                    BinOp::Rotr if logical => Some((Shift::Ror, k)),
                    BinOp::Rotl if logical => Some((Shift::Ror, w.bits().wrapping_sub(k) & (w.bits() - 1))),
                    _ => None,
                };
                if let Some((shift, k)) = shift {
                    let y = self.reg(x);
                    let kind = if shift == Shift::Lsl && k <= 4 { Kind::Lea2 } else { Kind::LeaS };
                    return (kind, word(|e| e.alu_shift(o, w, O, O, O, shift, k)), y);
                }
            }
        }
        let y = self.reg(v);
        (Kind::Alu, word(|e| e.alu(o, w, O, O, O)), y)
    }
    fn combine(&mut self, o: Alu, w: Width, d: VReg, a: Value, b: Value, extends: bool, commutes: bool) {
        let worth = |s: &Self, v: Value| {
            matches!(s.takes(v), Some(Inst::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::Rotl | BinOp::Rotr, _, k)) if s.iconst(k).is_some())
                || extends && matches!(s.takes(v), Some(Inst::Cast(CastOp::Zext | CastOp::Sext, ..)))
        };
        let (a, b) = if commutes && worth(self, a) && !worth(self, b) { (b, a) } else { (a, b) };
        let x = self.reg(a);
        let (kind, code, y) = self.second(o, w, b, extends);
        self.put(kind, code, d, &[x, y]);
    }

    pub fn bin(&mut self, r: Value, o: BinOp, a: Value, b: Value, ty: Type) {
        use BinOp::*;
        let size = alu_size(ty);
        let bits = ty.scalar_bits();
        let w = width_of(size);
        let (a, b) = if o.commutative() && self.iconst(a).is_some() && self.iconst(b).is_none() { (b, a) } else { (a, b) };
        let d = self.reg(r);
        match o {
            Add => self.add(d, a, b, size),
            Sub => self.sub(d, a, b, size),
            Mul => self.mul(d, a, b, size),
            And => self.and(d, a, b, size, bits),
            Or => self.or(d, a, b, size, bits),
            Xor => {
                if let Some(c) = self.iconst(b) {
                    let x = self.reg(a);
                    return self.logic_imm(EOR, size, d, x, c);
                }
                for (p, q) in [(a, b), (b, a)] {
                    if let Some(x) = self.inverted(q) {
                        let p = self.reg(p);
                        let (kind, code, x) = self.second(EON, w, x, false);
                        return self.put(kind, code, d, &[p, x]);
                    }
                }
                self.combine(EOR, w, d, a, b, false, true);
            }
            AndNot => {
                if let Some(c) = self.iconst(b) {
                    let x = self.reg(a);
                    return self.logic_imm(AND, size, d, x, !c);
                }
                let x = self.reg(a);
                let (kind, code, y) = self.second(BIC, w, b, false);
                self.put(kind, code, d, &[x, y]);
            }
            Shl | LShr | AShr => self.shift(d, o, a, b, ty),
            Rotl | Rotr => self.rotate(d, o, a, b, ty),
            SMin | SMax | UMin | UMax => {
                let signed = matches!(o, SMin | SMax);
                let (x, y) = (self.ext(a, signed), self.ext(b, signed));
                self.min_max(o, size, d, x, y);
            }
            SAddSat | SSubSat | UAddSat | USubSat => self.saturating(d, o, a, b, size, bits),
            SMulHi | UMulHi => {
                let signed = o == SMulHi;
                if bits == 64 {
                    let (x, y) = (self.reg(a), self.reg(b));
                    return self.put(Kind::MulWide, word(|e| e.wide3(if signed { SMULH } else { UMULH }, O, O, O)), d, &[x, y]);
                }
                let (x, y, p) = (self.ext(a, signed), self.ext(b, signed), self.gpr());
                if bits == 32 {
                    self.put(Kind::Mul, word(|e| e.wide3(if signed { SMULL } else { UMULL }, O, O, O)), p, &[x, y]);
                    return self.put(Kind::Shift, word(|e| e.lsr(Width::X, O, O, 32)), d, &[p]);
                }
                self.put(Kind::Mul, word(|e| e.alu(MUL, w, O, O, O)), p, &[x, y]);
                self.put(Kind::Shift, word(|e| e.lsr(w, O, O, bits)), d, &[p]);
            }
            UDiv | SDiv | URem | SRem => self.div(d, o, a, b, size, bits),
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }
    fn logic_imm(&mut self, o: Alu, size: u8, d: VReg, x: VReg, c: i64) {
        let w = width_of(size);
        let m = masked(c, size);
        let all = masked(-1, size);
        match (o, m) {
            (AND, 0) => {
                let z = self.int(0);
                return self.copy(d, z);
            }
            (AND, _) if m == all => return self.same(size, d, x),
            (ORR | EOR, 0) => return self.same(size, d, x),
            (EOR, _) if m == all => return self.put_from_zero(Kind::Alu, word(|e| e.alu(ORN, w, O, O, O)), d, x),
            (ORR, _) if m == all => {
                let k = self.int(m as i64);
                return self.copy(d, k);
            }
            (AND, 0xffff_ffff) if size == 8 => return self.mov32(d, x),
            _ => {}
        }
        if let Some(field) = imm::logical(m, w.bits()) {
            return self.put(Kind::AluImm, word(|e| e.logic_field(o, w, O, O, field)), d, &[x]);
        }
        let k = self.int(m as i64);
        self.put(Kind::Alu, word(|e| e.alu(o, w, O, O, O)), d, &[x, k]);
    }
    fn same(&mut self, size: u8, d: VReg, x: VReg) {
        if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
    }
    fn inverted(&self, v: Value) -> Option<Value> {
        match self.takes(v)? {
            Inst::Un(UnOp::Not, x) => Some(x),
            Inst::Bin(BinOp::Xor, x, k) if self.iconst(k) == Some(-1) => Some(x),
            _ => None,
        }
    }
    fn min_max(&mut self, o: BinOp, size: u8, d: VReg, x: VReg, y: VReg) {
        let w = width_of(size);
        let small = match self.out.remat(y) {
            Some(Remat::Int(c)) => super::address::add_field(size, c),
            _ => None,
        };
        match small {
            Some((op, field)) => self.test(Kind::AluImm, word(|e| e.alu_imm12(if op == ADD { SUBS } else { ADDS }, w, O, O, field)), &[x]),
            None => self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, y]),
        }
        let c = match o {
            BinOp::SMin => Cond::Lt,
            BinOp::SMax => Cond::Gt,
            BinOp::UMin => Cond::Lo,
            _ => Cond::Hi,
        };
        self.put_if(Kind::Cmov, word(|e| e.sel(CSEL, w, O, O, O, c)), d, &[x, y]);
    }

    fn wide_factors(&self, a: Value, b: Value) -> Option<(bool, Value, Value)> {
        let part = |v: Value| match self.def(v) {
            Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), Type::I64, x)) if self.ty(x) == Type::I32 && !self.needed(v) => Some((o == CastOp::Sext, x)),
            _ => None,
        };
        let ((s, x), (t, y)) = (part(a)?, part(b)?);
        (s == t && self.def_block(a) == self.cur && self.def_block(b) == self.cur).then_some((s, x, y))
    }
    fn cheap_factor(&self, c: i64) -> bool {
        let u = c.unsigned_abs();
        u < 2 || u.is_power_of_two() || (u - 1).is_power_of_two() || (u + 1).is_power_of_two()
    }
    fn product(&mut self, v: Value, size: u8) -> Option<(VReg, VReg, Option<bool>)> {
        let Some(Inst::Bin(BinOp::Mul, x, y)) = self.takes(v) else { return None };
        if self.iconst(y).is_some_and(|c| self.cheap_factor(c)) || self.iconst(x).is_some() {
            return None;
        }
        if size == 8
            && let Some((signed, x, y)) = self.wide_factors(x, y)
        {
            return Some((self.reg(x), self.reg(y), Some(signed)));
        }
        Some((self.reg(x), self.reg(y), None))
    }
    fn multiply_into(&mut self, d: VReg, base: VReg, (x, y, wide): (VReg, VReg, Option<bool>), subtract: bool, size: u8) {
        let (o, w) = match (wide, subtract) {
            (None, false) => (MADD, width_of(size)),
            (None, true) => (MSUB, width_of(size)),
            (Some(true), false) => (SMADDL, Width::W),
            (Some(true), true) => (SMSUBL, Width::W),
            (Some(false), false) => (UMADDL, Width::W),
            (Some(false), true) => (UMSUBL, Width::W),
        };
        self.put(Kind::Mulx, word(|e| e.mul4(o, w, O, O, O, O)), d, &[x, y, base]);
    }
    pub fn borrows(&self, v: Value) -> Option<bool> {
        let Def::Inst(i, 1) = self.f.values[v].def else { return None };
        match self.f.insts[i].op {
            Inst::Carry(subtracts, ..) => Some(subtracts),
            Inst::Ovf(o @ (CkOp::UAdd | CkOp::USub), ..) => Some(o == CkOp::USub),
            _ => None,
        }
    }
    fn into_carry(&mut self, v: Value, subtracts: bool) -> Cnd {
        let c = self.ext(v, false);
        let code = if subtracts {
            word(|e| e.alu(SUBS, Width::W, R::ZR, R::ZR, O))
        } else {
            word(|e| e.alu_imm12(SUBS, Width::W, R::ZR, O, imm::arithmetic(1).unwrap()))
        };
        let (kind, disp) = if subtracts { (Kind::Alu, 16) } else { (Kind::AluImm, NO_RESULT) };
        let own = if self.borrows(v) == Some(subtracts) { Op::Carry } else { Op::Plain };
        self.push(MInst { op: own, disp, flags: SETS, ..plain(kind, code) }, &[], &[Opnd::reg(c)]);
        Cnd::Is(if subtracts { Cond::Lo } else { Cond::Hs })
    }
    pub fn add_with_carry(&mut self, subtracts: bool, a: Value, b: Value, c: Value, r: Value) -> Cnd {
        let (x, y) = (self.reg(a), self.reg(b));
        let d = if self.needed(r) { self.reg(r) } else { self.gpr() };
        let k = self.into_carry(c, subtracts);
        self.put_if(Kind::Adc, word(|e| e.alu(if subtracts { SBCS } else { ADCS }, Width::X, O, O, O)), d, &[x, y]);
        self.group.last_mut().unwrap().flags |= SETS;
        k
    }
    fn counted(&self, v: Value) -> Option<Value> {
        match self.takes(v) {
            Some(Inst::Cast(CastOp::Zext, _, x)) if self.ty(x) == Type::B1 && self.single(x) && !self.needed(x) => match self.def(x) {
                Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if !self.ty(a).is_vector() => Some(x),
                _ if self.borrows(x).is_some() && self.def_block(x) == self.cur => Some(x),
                _ => None,
            },
            _ => None,
        }
    }
    fn comes_from_memory(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, x)) => self.comes_from_memory(x),
            Some(Inst::Load(..)) => true,
            _ => false,
        }
    }
    fn next_of_chain(&mut self, d: VReg, a: Value, b: Value, size: u8) -> bool {
        let found = [(a, b), (b, a)].into_iter().find_map(|(p, q)| {
            let Some(Inst::Bin(BinOp::Mul, x, k)) = self.takes(p) else { return None };
            let k = masked(self.iconst(k)?, size);
            let more = k > 2 && (k - 1).is_power_of_two();
            let less = k > 2 && k < 1 << 31 && (k + 1).is_power_of_two();
            ((more || less) && self.comes_from_memory(q) && !self.comes_from_memory(x)).then_some((x, q, k, more))
        });
        let Some((x, q, k, more)) = found else { return false };
        let w = width_of(size);
        let (x, q) = (self.reg(x), self.reg(q));
        let (part, high) = (self.gpr(), self.gpr());
        let by = if more { k - 1 } else { k + 1 }.trailing_zeros();
        self.put(Kind::Alu, word(|e| e.alu(if more { ADD } else { SUB }, w, O, O, O)), part, &[q, x]);
        self.put(Kind::Shift, word(|e| e.lsl(w, O, O, by)), high, &[x]);
        self.put(Kind::Alu, word(|e| e.alu(ADD, w, O, O, O)), d, &[high, part]);
        true
    }
    fn add(&mut self, d: VReg, a: Value, b: Value, size: u8) {
        let w = width_of(size);
        if let Some(c) = self.iconst(b) {
            if needs_a_register(size, c)
                && let Some(m) = self.product(a, size)
            {
                let base = self.int(if size == 4 { c as u32 as i64 } else { c });
                return self.multiply_into(d, base, m, false, size);
            }
            let x = self.reg(a);
            return self.add_imm(size, d, x, c);
        }
        if self.next_of_chain(d, a, b, size) {
            return;
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(m) = self.product(q, size) {
                let base = self.reg(p);
                return self.multiply_into(d, base, m, false, size);
            }
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(c) = self.counted(q) {
                let x = self.reg(p);
                let c = match self.borrows(c) {
                    Some(subtracts) => self.into_carry(c, subtracts),
                    None => self.cond(c),
                };
                if let Cnd::Known(yes) = c {
                    return self.add_imm(size, d, x, yes as i64);
                }
                let Cnd::Is(c) = self.in_flags(c) else { unreachable!() };
                return self.put_if(Kind::Cmov, word(|e| e.sel(CSINC, w, O, O, O, c.negate())), d, &[x, x]);
            }
        }
        self.combine(ADD, w, d, a, b, true, true);
    }
    fn sub(&mut self, d: VReg, a: Value, b: Value, size: u8) {
        let w = width_of(size);
        if let Some(c) = self.iconst(b) {
            let x = self.reg(a);
            return self.add_imm(size, d, x, c.wrapping_neg());
        }
        if self.iconst(a) == Some(0) {
            return self.negate(d, b, w);
        }
        if let Some(m) = self.product(b, size) {
            let base = self.reg(a);
            return self.multiply_into(d, base, m, true, size);
        }
        self.combine(SUB, w, d, a, b, true, false);
    }
    fn negate(&mut self, d: VReg, x: Value, w: Width) {
        let (kind, code, x) = self.second(SUB, w, x, false);
        self.put_from_zero(kind, code, d, x);
    }
    fn mul(&mut self, d: VReg, a: Value, b: Value, size: u8) {
        if let Some(c) = self.iconst(b) {
            let x = self.reg(a);
            return self.mul_const(size, d, x, c);
        }
        if size == 8
            && let Some((signed, x, y)) = self.wide_factors(a, b)
        {
            let (x, y) = (self.reg(x), self.reg(y));
            return self.put(Kind::Mul, word(|e| e.wide3(if signed { SMULL } else { UMULL }, O, O, O)), d, &[x, y]);
        }
        let (x, y) = (self.reg(a), self.reg(b));
        self.put(Kind::Mul, word(|e| e.alu(MUL, width_of(size), O, O, O)), d, &[x, y]);
    }
    fn mul_const(&mut self, size: u8, d: VReg, x: VReg, c: i64) {
        let w = width_of(size);
        let c = if size == 4 { c as i32 as i64 } else { c };
        let u = masked(c, size);
        let shifted = |o: Alu, by: u32| word(|e| e.alu_shift(o, w, O, O, O, Shift::Lsl, by));
        let kind = |by: u32| if by <= 4 { Kind::Lea2 } else { Kind::LeaS };
        if u == 0 {
            let z = self.int(0);
            return self.copy(d, z);
        }
        if u == 1 {
            return self.same(size, d, x);
        }
        if u.is_power_of_two() {
            return self.put(Kind::Shift, word(|e| e.lsl(w, O, O, u.trailing_zeros())), d, &[x]);
        }
        let even = u.trailing_zeros();
        let odd = u >> even;
        if odd > 1 && (odd - 1).is_power_of_two() {
            let by = (odd - 1).trailing_zeros();
            let t = if even == 0 { d } else { self.gpr() };
            self.put(kind(by), shifted(ADD, by), t, &[x, x]);
            if even != 0 {
                self.put(Kind::Shift, word(|e| e.lsl(w, O, O, even)), d, &[t]);
            }
            return;
        }
        if c > 0 && (c as u64 + 1).is_power_of_two() {
            let t = self.gpr();
            self.put(Kind::Shift, word(|e| e.lsl(w, O, O, (c as u64 + 1).trailing_zeros())), t, &[x]);
            return self.put(Kind::Alu, word(|e| e.alu(SUB, w, O, O, O)), d, &[t, x]);
        }
        if c < 0 && c != i64::MIN {
            let n = c.unsigned_abs();
            if n.is_power_of_two() {
                let by = n.trailing_zeros();
                return self.put_from_zero(kind(by), shifted(SUB, by), d, x);
            }
            if (n + 1).is_power_of_two() {
                let by = (n + 1).trailing_zeros();
                return self.put(kind(by), shifted(SUB, by), d, &[x, x]);
            }
        }
        let k = self.int(u as i64);
        self.put(Kind::Mul, word(|e| e.alu(MUL, w, O, O, O)), d, &[x, k]);
    }

    fn and(&mut self, d: VReg, a: Value, b: Value, size: u8, bits: u32) {
        let w = width_of(size);
        if let Some(c) = self.iconst(b) {
            let m = c as u64 & low_mask(bits);
            if let Some((at, len)) = field_of(m)
                && at + len <= bits
                && let Some(Inst::Bin(o @ (BinOp::LShr | BinOp::AShr | BinOp::Shl), x, k)) = self.takes(a)
                && let Some(k) = self.iconst(k)
            {
                let k = k as u32 & (bits - 1);
                if o != BinOp::Shl && at == 0 && k + len <= bits {
                    let x = self.reg(x);
                    return self.put(Kind::Bzhi, word(|e| e.field(UBFM, w, O, O, k, len)), d, &[x]);
                }
                if o == BinOp::Shl && at == k && k > 0 {
                    let x = self.reg(x);
                    return self.put(Kind::Bzhi, word(|e| e.bits(UBFM, w, O, O, w.bits() - k, len - 1)), d, &[x]);
                }
            }
            let x = self.reg(a);
            let c = if c >= 0 || bits >= 32 { c } else { c as i32 as i64 };
            return self.logic_imm(AND, size, d, x, c);
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(x) = self.inverted(q) {
                let p = self.reg(p);
                let (kind, code, x) = self.second(BIC, w, x, false);
                return self.put(kind, code, d, &[p, x]);
            }
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(Inst::Cast(CastOp::Sext, _, c)) = self.takes(q)
                && self.ty(c) == Type::B1
            {
                return self.kept_under(d, p, c, w);
            }
        }
        for (p, q) in [(a, b), (b, a)] {
            if bits >= 32
                && let Some(n) = self.low_ones(q)
            {
                let (x, n) = (self.reg(p), self.shift_count(n, bits));
                let (all, above) = (self.int(-1), self.gpr());
                self.put(Kind::ShiftX, word(|e| e.alu(LSLV, w, O, O, O)), above, &[all, n]);
                return self.put(Kind::Alu, word(|e| e.alu(BIC, w, O, O, O)), d, &[x, above]);
            }
        }
        self.combine(AND, w, d, a, b, false, true);
    }
    fn kept_under(&mut self, d: VReg, x: Value, c: Value, w: Width) {
        let x = self.reg(x);
        let c = self.cond(c);
        if let Cnd::Known(yes) = c {
            let from = if yes { x } else { self.int(0) };
            return self.same(w.bits() as u8 / 8, d, from);
        }
        let Cnd::Is(c) = self.in_flags(c) else { unreachable!() };
        let zero = self.int(0);
        self.put_if(Kind::Cmov, word(|e| e.sel(CSEL, w, O, O, O, c)), d, &[x, zero]);
    }
    fn low_ones(&self, v: Value) -> Option<Value> {
        let (one, by) = match self.takes(v)? {
            Inst::Bin(BinOp::Add, x, k) if self.iconst(k) == Some(-1) => (x, k),
            Inst::Bin(BinOp::Sub, x, k) if self.iconst(k) == Some(1) => (x, k),
            _ => return None,
        };
        debug_assert!(self.ty(by).scalar_bits() >= 32);
        match self.takes(one)? {
            Inst::Bin(BinOp::Shl, k, n) if self.iconst(k) == Some(1) => Some(n),
            _ => None,
        }
    }
    fn possible_bits(&self, v: Value) -> u64 {
        let ty = self.ty(v);
        let all = low_mask(ty.scalar_bits());
        let k = |v: Value| self.iconst(v).map(|k| k as u32 & (ty.scalar_bits() - 1));
        match self.def(v) {
            Some(Inst::Iconst(_, c)) => c as u64 & all,
            Some(Inst::Cast(CastOp::Zext, _, x)) => self.possible_bits(x),
            Some(Inst::Un(UnOp::Ctz | UnOp::Clz | UnOp::Popcnt, _)) => low_mask(ty.scalar_bits().ilog2() + 1),
            Some(Inst::Load(..)) => all,
            Some(Inst::Bin(BinOp::And, x, m)) => match self.iconst(m) {
                Some(m) => m as u64 & self.shallow_bits(x) & all,
                None => all,
            },
            Some(Inst::Bin(BinOp::Shl, x, n)) => k(n).map_or(all, |n| self.shallow_bits(x) << n & all),
            Some(Inst::Bin(BinOp::LShr, x, n)) => k(n).map_or(all, |n| self.shallow_bits(x) >> n),
            Some(Inst::Bin(BinOp::Or, x, y)) if !self.ty(x).is_vector() => self.shallow_bits(x) | self.shallow_bits(y),
            Some(Inst::Cmp(..) | Inst::Fcmp(..)) => 1,
            _ => all,
        }
    }
    fn shallow_bits(&self, v: Value) -> u64 {
        let all = low_mask(self.ty(v).scalar_bits());
        match self.def(v) {
            Some(Inst::Cast(CastOp::Zext, _, x)) => low_mask(self.ty(x).scalar_bits()),
            Some(Inst::Bin(BinOp::And, _, m)) => self.iconst(m).map_or(all, |m| m as u64 & all),
            Some(Inst::Un(UnOp::Ctz | UnOp::Clz | UnOp::Popcnt, _)) => low_mask(self.ty(v).scalar_bits().ilog2() + 1),
            Some(Inst::Iconst(_, c)) => c as u64 & all,
            _ => all,
        }
    }
    fn taken_mask(&self, a: Value) -> Option<Value> {
        let a = match self.takes(a)? {
            Inst::Cast(CastOp::Zext, _, x) => self.takes(x)?,
            i => i,
        };
        match a {
            Inst::Un(UnOp::MoveMask, m) if matches!(self.ty(m).bytes(), 8 | 16) => Some(m),
            _ => None,
        }
    }
    fn or(&mut self, d: VReg, a: Value, b: Value, size: u8, bits: u32) {
        let w = width_of(size);
        if bits >= 32 && self.joined_masks(d, a, b, bits) {
            return;
        }
        if let Some(c) = self.iconst(b) {
            let x = self.reg(a);
            return self.logic_imm(ORR, size, d, x, if bits < 32 { c as i32 as i64 } else { c });
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(x) = self.inverted(q) {
                let p = self.reg(p);
                let (kind, code, x) = self.second(ORN, w, x, false);
                return self.put(kind, code, d, &[p, x]);
            }
        }
        if bits >= 32
            && let (Some(Inst::Bin(o, x, j)), Some(Inst::Bin(q, y, k))) = (self.takes(a), self.takes(b))
            && let (Some(j), Some(k)) = (self.iconst(j), self.iconst(k))
        {
            let (j, k) = (j as u32 & (bits - 1), k as u32 & (bits - 1));
            let pair = match (o, q) {
                (BinOp::Shl, BinOp::LShr) => Some((x, y, j, k)),
                (BinOp::LShr, BinOp::Shl) => Some((y, x, k, j)),
                _ => None,
            };
            if let Some((high, low, up, down)) = pair
                && up + down == bits
                && down != 0
            {
                let (x, y) = (self.reg(high), self.reg(low));
                return self.put(Kind::Rotate, word(|e| e.extr(w, O, O, O, down)), d, &[x, y]);
            }
        }
        if bits >= 32 {
            for (p, q) in [(a, b), (b, a)] {
                if let Some((from, at, len)) = self.placed(q, bits) {
                    let hole = low_mask(len) << at;
                    let base = match self.takes(p) {
                        Some(Inst::Bin(BinOp::And, x, m)) if self.iconst(m).is_some_and(|m| m as u64 & low_mask(bits) == low_mask(bits) & !hole) => Some(x),
                        _ if self.possible_bits(p) & hole == 0 => Some(p),
                        _ => None,
                    };
                    let Some(base) = base else { continue };
                    let (x, y) = (self.reg(base), self.reg(from));
                    return self.change(Kind::Pdep, word(|e| e.insert_bits(w, O, O, at, len)), d, x, &[y]);
                }
            }
        }
        self.combine(ORR, w, d, a, b, false, true);
    }
    fn placed(&self, v: Value, bits: u32) -> Option<(Value, u32, u32)> {
        let (inner, at) = match self.takes(v)? {
            Inst::Bin(BinOp::Shl, x, k) => (x, self.iconst(k)? as u32 & (bits - 1)),
            Inst::Bin(BinOp::And, x, m) => {
                let (0, len) = field_of(self.iconst(m)? as u64 & low_mask(bits))? else { return None };
                return Some((x, 0, len));
            }
            _ => return None,
        };
        match self.takes(inner)? {
            Inst::Bin(BinOp::And, x, m) => {
                let (0, len) = field_of(self.iconst(m)? as u64 & low_mask(bits))? else { return None };
                (at + len <= bits).then_some((x, at, len))
            }
            Inst::Cast(CastOp::Zext, _, x) => {
                let len = self.ty(x).scalar_bits();
                (len > 1 && at + len <= bits && !self.upper_zero(x)).then_some((x, at, len))
            }
            _ => None,
        }
    }

    fn shift_count(&mut self, b: Value, bits: u32) -> VReg {
        let hw = if bits == 64 { 63 } else { 31 };
        let mut v = b;
        while bits >= 32 && !self.needed(v) {
            v = match self.def(v) {
                Some(Inst::Bin(BinOp::And, x, m)) if self.iconst(m).is_some_and(|m| m & hw == hw) => x,
                Some(Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, x)) if matches!(self.ty(x), Type::I8 | Type::I16 | Type::I32 | Type::I64) => x,
                _ => break,
            };
        }
        let n = self.reg(v);
        if bits >= 32 {
            return n;
        }
        let t = self.gpr();
        self.put(Kind::AluImm, word(|e| e.logic_field(AND, Width::W, O, O, imm::logical(bits as u64 - 1, 32).unwrap())), t, &[n]);
        t
    }
    fn shift(&mut self, d: VReg, o: BinOp, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        let w = width(ty);
        let signed = o == BinOp::AShr;
        let Some(k) = self.iconst(b).map(|k| k as u32 & (bits - 1)) else {
            let x = if o == BinOp::Shl { self.reg(a) } else { self.ext(a, signed) };
            let n = self.shift_count(b, bits);
            let op = match o {
                BinOp::Shl => LSLV,
                BinOp::LShr => LSRV,
                _ => ASRV,
            };
            return self.put(Kind::ShiftX, word(|e| e.alu(op, w, O, O, O)), d, &[x, n]);
        };
        if k == 0 {
            if bits < 32 && o != BinOp::Shl {
                return self.extend_to(a, signed, 4, d);
            }
            let x = self.reg(a);
            return self.same(alu_size(ty), d, x);
        }
        let op = if signed { SBFM } else { UBFM };
        if o == BinOp::Shl {
            let (from, len) = match self.takes(a) {
                Some(Inst::Cast(CastOp::Zext, _, x)) if self.ty(x).scalar_bits() > 1 => (x, self.ty(x).scalar_bits()),
                Some(Inst::Bin(BinOp::And, x, m)) => match self.iconst(m).and_then(|m| field_of(m as u64 & low_mask(bits))) {
                    Some((0, len)) => (x, len),
                    _ => (a, bits),
                },
                _ => (a, bits),
            };
            let x = self.reg(from);
            let len = len.min(bits - k);
            return self.put(Kind::Shift, word(|e| e.bits(UBFM, w, O, O, w.bits() - k, len - 1)), d, &[x]);
        }
        if let Some(Inst::Bin(BinOp::Shl, x, j)) = self.takes(a)
            && let Some(j) = self.iconst(j)
        {
            let j = j as u32 & (bits - 1);
            let len = bits - k;
            let x = self.reg(x);
            let code = if k >= j { word(|e| e.field(op, w, O, O, k - j, len.min(bits - k))) } else { word(|e| e.bits(op, w, O, O, w.bits() - (j - k), bits - j - 1)) };
            return self.put(Kind::Bzhi, code, d, &[x]);
        }
        if o == BinOp::LShr
            && let Some(Inst::Bin(BinOp::And, x, m)) = self.takes(a)
            && let Some((at, len)) = self.iconst(m).and_then(|m| field_of((m as u64 & low_mask(bits)) >> k << k))
            && at == k
        {
            let x = self.reg(x);
            return self.put(Kind::Bzhi, word(|e| e.field(UBFM, w, O, O, k, len)), d, &[x]);
        }
        let x = self.reg(a);
        self.put(Kind::Shift, word(|e| e.field(op, w, O, O, k, bits - k)), d, &[x]);
    }
    fn rotate(&mut self, d: VReg, o: BinOp, a: Value, b: Value, ty: Type) {
        let bits = ty.scalar_bits();
        let w = width(ty);
        let left = o == BinOp::Rotl;
        if let Some(c) = self.iconst(b) {
            let c = (if left { c.wrapping_neg() } else { c }) as u32 & (bits - 1);
            let x = self.reg(a);
            if c == 0 {
                return self.same(alu_size(ty), d, x);
            }
            if bits >= 32 {
                return self.put(Kind::Rotate, word(|e| e.extr(w, O, O, O, c)), d, &[x, x]);
            }
            if bits == 16 && c == 8 {
                return self.put(Kind::Bswap, word(|e| e.alu2(REV16, w, O, O)), d, &[x]);
            }
            let x = self.doubled(a, bits);
            return self.put(Kind::Shift, word(|e| e.lsr(w, O, O, c)), d, &[x]);
        }
        let mut n = self.reg(b);
        if left {
            let t = self.gpr();
            self.put_from_zero(Kind::Alu, word(|e| e.alu(SUB, Width::W, O, O, O)), t, n);
            n = t;
        }
        if bits >= 32 {
            let x = self.reg(a);
            return self.put(Kind::ShiftX, word(|e| e.alu(RORV, w, O, O, O)), d, &[x, n]);
        }
        let t = self.gpr();
        self.put(Kind::AluImm, word(|e| e.logic_field(AND, Width::W, O, O, imm::logical(bits as u64 - 1, 32).unwrap())), t, &[n]);
        let x = self.doubled(a, bits);
        self.put(Kind::ShiftX, word(|e| e.alu(LSRV, w, O, O, O)), d, &[x, t]);
    }
    fn doubled(&mut self, a: Value, bits: u32) -> VReg {
        let (x, t) = (self.ext(a, false), self.gpr());
        self.put(Kind::LeaS, word(|e| e.alu_shift(ORR, Width::W, O, O, O, Shift::Lsl, bits)), t, &[x, x]);
        t
    }

    fn saturating(&mut self, d: VReg, o: BinOp, a: Value, b: Value, size: u8, bits: u32) {
        use BinOp::*;
        let w = width_of(size);
        let (x, y) = (self.reg(a), self.reg(b));
        let adds = matches!(o, SAddSat | UAddSat);
        let up = w.bits() - bits;
        let sum = self.gpr();
        let mut x = x;
        if up != 0 {
            let t = self.gpr();
            self.put(Kind::Shift, word(|e| e.lsl(w, O, O, up)), t, &[x]);
            x = t;
        }
        let alu = if adds { ADDS } else { SUBS };
        let sums = MInst { flags: SETS, ..plain(if up == 0 { Kind::Alu } else { Kind::LeaS }, word(|e| e.alu_shift(alu, w, O, O, O, Shift::Lsl, up))) };
        let out = if up == 0 { d } else { self.gpr() };
        let (x, y) = (self.or_zero(x), self.or_zero(y));
        self.push(sums, &[Opnd::reg(sum)], &[x, y]);
        match o {
            UAddSat => {
                self.push(MInst { flags: TESTS, disp: RESULT_FIRST, ..plain(Kind::Cmov, word(|e| e.sel(CSINV, w, O, O, R::ZR, Cond::Lo))) }, &[Opnd::reg(out)], &[Opnd::reg(sum)]);
            }
            USubSat => {
                let z = self.int(0);
                self.put_if(Kind::Cmov, word(|e| e.sel(CSEL, w, O, O, O, Cond::Hs)), out, &[sum, z]);
            }
            _ => {
                let (s, t) = (self.gpr(), self.gpr());
                self.put(Kind::Shift, word(|e| e.asr(w, O, O, w.bits() - 1)), s, &[sum]);
                self.put(Kind::AluImm, word(|e| e.logic_field(EOR, w, O, O, imm::logical(1 << (w.bits() - 1), w.bits()).unwrap())), t, &[s]);
                self.put_if(Kind::Cmov, word(|e| e.sel(CSEL, w, O, O, O, Cond::Vs)), out, &[t, sum]);
            }
        }
        if up != 0 {
            self.put(Kind::Shift, word(|e| e.lsr(w, O, O, up)), d, &[out]);
        }
    }

    fn div(&mut self, d: VReg, o: BinOp, a: Value, b: Value, size: u8, bits: u32) {
        let w = width_of(size);
        let signed = matches!(o, BinOp::SDiv | BinOp::SRem);
        let rem = matches!(o, BinOp::URem | BinOp::SRem);
        let known = self.iconst(b).map(|k| if signed { k << (64 - bits) >> (64 - bits) } else { k & low_mask(bits) as i64 }).filter(|k| *k != 0);
        if let Some(k) = known
            && !signed
            && (k as u64).is_power_of_two()
        {
            let n = (k as u64).trailing_zeros();
            let x = self.reg(a);
            return match (rem, n) {
                (true, 0) => {
                    let z = self.int(0);
                    self.copy(d, z)
                }
                (true, _) => self.put(Kind::Bzhi, word(|e| e.field(UBFM, w, O, O, 0, n)), d, &[x]),
                (false, 0) if bits < 32 => self.extend_to(a, false, 4, d),
                (false, 0) => self.same(size, d, x),
                _ => self.put(Kind::Shift, word(|e| e.field(UBFM, w, O, O, n, bits - n)), d, &[x]),
            };
        }
        let x = self.ext(a, signed);
        if let Some(k) = known {
            return self.div_const(d, x, k, size, signed, rem);
        }
        let y = self.ext(b, signed);
        let q = if rem { self.gpr() } else { d };
        let kind = match (signed, size) {
            (false, 4) => Kind::Div32,
            (false, _) => Kind::Div64,
            (true, 4) => Kind::IDiv32,
            _ => Kind::IDiv64,
        };
        self.put(kind, word(|e| e.alu(if signed { SDIV } else { UDIV }, w, O, O, O)), q, &[x, y]);
        if rem {
            self.put(Kind::Mulx, word(|e| e.mul4(MSUB, w, O, O, O, O)), d, &[q, y, x]);
        }
    }
    fn shifted(&mut self, o: Alu, w: Width, d: VReg, x: VReg, y: VReg, shift: Shift, by: u32) {
        self.put(Kind::LeaS, word(|e| e.alu_shift(o, w, O, O, O, shift, by)), d, &[x, y]);
    }
    fn div_const(&mut self, d: VReg, x: VReg, k: i64, size: u8, signed: bool, rem: bool) {
        let bits = size as u32 * 8;
        let w = width_of(size);
        let ku = k as u64;
        if signed && matches!(k, 1 | -1) {
            if rem {
                let z = self.int(0);
                return self.copy(d, z);
            }
            if k == 1 {
                return self.same(size, d, x);
            }
            return self.put_from_zero(Kind::Alu, word(|e| e.alu(SUB, w, O, O, O)), d, x);
        }
        if signed && k.unsigned_abs().is_power_of_two() {
            let n = k.unsigned_abs().trailing_zeros();
            if rem {
                let (t, p, q) = (self.gpr(), self.gpr(), self.gpr());
                let field = imm::logical(low_mask(n), bits).unwrap();
                self.put(Kind::AluImm, word(|e| e.logic_field(AND, w, O, O, field)), p, &[x]);
                self.push(MInst { flags: SETS, disp: MOVED, ..plain(Kind::Alu, word(|e| e.alu(SUBS, w, O, R::ZR, O))) }, &[Opnd::reg(t)], &[Opnd::reg(x)]);
                self.put(Kind::AluImm, word(|e| e.logic_field(AND, w, O, O, field)), q, &[t]);
                return self.put_if(Kind::Cmov, word(|e| e.sel(CSNEG, w, O, O, O, Cond::Mi)), d, &[p, q]);
            }
            let s = if n > 1 {
                let s = self.gpr();
                self.put(Kind::Shift, word(|e| e.asr(w, O, O, bits - 1)), s, &[x]);
                s
            } else {
                x
            };
            let t = self.gpr();
            self.shifted(ADD, w, t, x, s, Shift::Lsr, bits - n);
            if k > 0 {
                return self.put(Kind::Shift, word(|e| e.asr(w, O, O, n)), d, &[t]);
            }
            return self.put_from_zero(Kind::LeaS, word(|e| e.alu_shift(SUB, w, O, O, O, Shift::Asr, n)), d, t);
        }
        let q = if rem { self.gpr() } else { d };
        if signed {
            let (m, s) = magic::signed(bits, k);
            let c = self.int(m);
            let p = self.gpr();
            let adjust = if k > 0 && m < 0 {
                Some(ADD)
            } else if k < 0 && m > 0 {
                Some(SUB)
            } else {
                None
            };
            if bits == 32 {
                self.put(Kind::Mul, word(|e| e.wide3(SMULL, O, O, O)), p, &[x, c]);
                if adjust.is_none() {
                    let h = self.gpr();
                    self.put(Kind::Shift, word(|e| e.asr(Width::X, O, O, 32 + s)), h, &[p]);
                    self.shifted(ADD, w, q, h, h, Shift::Lsr, 31);
                } else {
                    let (h, t) = (self.gpr(), self.gpr());
                    self.put(Kind::Shift, word(|e| e.lsr(Width::X, O, O, 32)), h, &[p]);
                    self.put(Kind::Alu, word(|e| e.alu(adjust.unwrap(), w, O, O, O)), t, &[h, x]);
                    self.halved_up(w, q, t, s);
                }
            } else {
                self.put(Kind::MulWide, word(|e| e.wide3(SMULH, O, O, O)), p, &[x, c]);
                let h = match adjust {
                    Some(o) => {
                        let t = self.gpr();
                        self.put(Kind::Alu, word(|e| e.alu(o, w, O, O, O)), t, &[p, x]);
                        t
                    }
                    None => p,
                };
                self.halved_up(w, q, h, s);
            }
        } else if ku > 1 << (bits - 1) {
            let c = self.int(k);
            self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, c]);
            self.set_from(Cnd::Is(Cond::Hs), q);
        } else if bits == 32 {
            let m = magic::unsigned(32, ku);
            if !m.add && m.pre == 0 {
                let (c, p) = (self.int(m.mul as i64), self.gpr());
                self.put(Kind::Mul, word(|e| e.wide3(UMULL, O, O, O)), p, &[x, c]);
                self.put(Kind::Shift, word(|e| e.lsr(Width::X, O, O, 32 + m.post)), q, &[p]);
            } else {
                let y = self.gpr();
                self.mov32(y, x);
                let c = self.int((1u128 << 64).div_ceil(ku as u128) as i64);
                self.put(Kind::MulWide, word(|e| e.wide3(UMULH, O, O, O)), q, &[y, c]);
            }
        } else {
            let m = magic::unsigned(64, ku);
            let mut y = x;
            if m.pre > 0 {
                y = self.gpr();
                self.put(Kind::Shift, word(|e| e.lsr(w, O, O, m.pre)), y, &[x]);
            }
            let c = self.int(m.mul as i64);
            let direct = !m.add && m.post == 0;
            let h = if direct { q } else { self.gpr() };
            self.put(Kind::MulWide, word(|e| e.wide3(UMULH, O, O, O)), h, &[y, c]);
            if m.add {
                let (t, u) = (self.gpr(), self.gpr());
                self.put(Kind::Alu, word(|e| e.alu(SUB, w, O, O, O)), t, &[x, h]);
                self.shifted(ADD, w, u, h, t, Shift::Lsr, 1);
                if m.post == 1 { self.copy(q, u) } else { self.put(Kind::Shift, word(|e| e.lsr(w, O, O, m.post - 1)), q, &[u]) }
            } else if !direct {
                self.put(Kind::Shift, word(|e| e.lsr(w, O, O, m.post)), q, &[h]);
            }
        }
        if rem {
            let c = self.int(masked(k, size) as i64);
            self.put(Kind::Mulx, word(|e| e.mul4(MSUB, w, O, O, O, O)), d, &[q, c, x]);
        }
    }
    fn halved_up(&mut self, w: Width, d: VReg, h: VReg, by: u32) {
        let mut t = h;
        if by > 0 {
            t = self.gpr();
            self.put(Kind::Shift, word(|e| e.asr(w, O, O, by)), t, &[h]);
        }
        self.shifted(ADD, w, d, t, h, Shift::Lsr, w.bits() - 1);
    }

    fn un(&mut self, r: Value, o: UnOp, a: Value) {
        let ty = self.ty(a);
        let d = self.reg(r);
        let size = alu_size(ty);
        let w = width_of(size);
        let bits = ty.scalar_bits();
        if ty == Type::B1 {
            match o {
                UnOp::Not | UnOp::Clz | UnOp::Ctz => {
                    if !self.needed(a) && self.single(a) {
                        let c = self.cond(a).negate();
                        return self.set_from(c, d);
                    }
                    let x = self.reg(a);
                    return self.put(Kind::AluImm, word(|e| e.logic_field(EOR, w, O, O, imm::logical(1, 32).unwrap())), d, &[x]);
                }
                _ => {
                    let x = self.reg(a);
                    return self.copy(d, x);
                }
            }
        }
        match o {
            UnOp::Neg => self.negate(d, a, w),
            UnOp::Not => {
                let (kind, code, x) = self.second(ORN, w, a, false);
                self.put_from_zero(kind, code, d, x);
            }
            UnOp::Abs => {
                let x = self.ext(a, true);
                self.test(Kind::AluImm, word(|e| e.alu_imm12(SUBS, w, O, O, 0)), &[x]);
                self.put_if(Kind::Cmov, word(|e| e.sel(CSNEG, w, O, O, O, Cond::Pl)), d, &[x, x]);
            }
            UnOp::Popcnt if let Some(m) = self.taken_mask(a) => self.count_of_mask(d, m),
            UnOp::Popcnt => {
                let x = if bits < 32 { self.ext(a, false) } else { self.reg(a) };
                let (v, c, s) = (self.vec(8), self.vec(8), self.vec(8));
                self.put(Kind::GprToV, word(|e| e.fmov(w, V, O)), v, &[x]);
                self.put(Kind::VPopcntB, word(|e| e.v2(CNT, Arr::B8, V, V)), c, &[v]);
                self.put(Kind::VSad, word(|e| e.across(ADDV, Arr::B8, V, V)), s, &[c]);
                self.put(Kind::VToGpr, word(|e| e.fmov(Width::W, O, V)), d, &[s]);
            }
            UnOp::Clz => {
                let mut x = self.reg(a);
                if bits < 32 {
                    let (t, u) = (self.gpr(), self.gpr());
                    self.put(Kind::Shift, word(|e| e.lsl(w, O, O, 32 - bits)), t, &[x]);
                    self.put(Kind::AluImm, word(|e| e.logic_field(ORR, w, O, O, imm::logical(1 << (31 - bits), 32).unwrap())), u, &[t]);
                    x = u;
                }
                self.put(Kind::Lzcnt, word(|e| e.alu2(CLZ, w, O, O)), d, &[x]);
            }
            UnOp::Ctz => {
                let mut x = self.reg(a);
                if bits < 32 {
                    let t = self.gpr();
                    self.put(Kind::AluImm, word(|e| e.logic_field(ORR, w, O, O, imm::logical(1 << bits, 32).unwrap())), t, &[x]);
                    x = t;
                }
                let t = self.gpr();
                self.put(Kind::Tzcnt, word(|e| e.alu2(RBIT, w, O, O)), t, &[x]);
                self.put(Kind::Lzcnt, word(|e| e.alu2(CLZ, w, O, O)), d, &[t]);
            }
            UnOp::Bswap => {
                let x = self.reg(a);
                match bits {
                    8 => self.copy(d, x),
                    16 => self.put(Kind::Bswap, word(|e| e.alu2(REV16, w, O, O)), d, &[x]),
                    _ => self.put(Kind::Bswap, word(|e| e.rev(w, O, O)), d, &[x]),
                }
            }
            UnOp::Bitrev => {
                let x = self.reg(a);
                if bits >= 32 {
                    return self.put(Kind::Bswap, word(|e| e.alu2(RBIT, w, O, O)), d, &[x]);
                }
                let t = self.gpr();
                self.put(Kind::Bswap, word(|e| e.alu2(RBIT, w, O, O)), t, &[x]);
                self.put(Kind::Shift, word(|e| e.lsr(w, O, O, 32 - bits)), d, &[t]);
            }
            _ => unreachable!(),
        }
    }

    pub fn load(&mut self, r: Value, ty: Type, p: Value, off: i32, m: dream_ir::Mem) {
        let form = load_form(!ty.is_gpr(), ty.bytes());
        let am = self.amode(p, off, form.log2()).within(m);
        let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else if ty.is_gpr() { self.gpr() } else { self.vec(16) };
        self.load_as(form, d, am, MInst::READS);
    }
    fn store(&mut self, v: Value, p: Value, off: i32, m: dream_ir::Mem) {
        if self.stored_in_thirds(v, p, m) {
            return;
        }
        let ty = self.ty(v);
        if !m.has(dream_ir::Mem::VOLATILE)
            && let Some(lanes) = self.lanes_from_memory(v)
        {
            let size = ty.scalar_bytes();
            let am = self.amode(p, off, super::address::NO_INDEX).within(m);
            for (k, x) in (0i32..).zip(lanes) {
                let r = self.reg(x);
                self.store_as(super::address::store_form(!self.ty(x).is_gpr(), size), r, am.offset(k * size as i32), MInst::WRITES);
            }
            return;
        }
        let form = super::address::store_form(!ty.is_gpr(), ty.bytes());
        let (form, r) = if ty.is_gpr() {
            let v = self.store_source(v, ty.bytes());
            (form, self.reg(v))
        } else if ty.bytes() <= 8 && self.is_zero_vector(v) {
            (super::address::store_form(false, ty.bytes()), self.int(0))
        } else {
            (form, self.reg(v))
        };
        let am = self.amode(p, off, form.log2()).within(m);
        self.store_as(form, r, am, MInst::WRITES);
    }
    fn lanes_from_memory(&self, v: Value) -> Option<Vec<Value>> {
        let ty = self.ty(v);
        if ty.bytes() != 16 || ty.scalar_bytes() < 4 || !self.repeats() {
            return None;
        }
        let loaded = |x: Value| self.single(x) && !self.needed(x) && matches!(self.def(x), Some(Inst::Load(..)));
        let mut lanes = vec![Value::NONE; ty.lanes() as usize];
        let mut v = v;
        loop {
            match self.takes(v)? {
                Inst::Insert(a, x, k) if loaded(x) => {
                    if lanes[k as usize].is_none() {
                        lanes[k as usize] = x;
                    }
                    v = a;
                }
                Inst::Splat(_, x) if loaded(x) => {
                    let left = lanes.iter().filter(|l| l.is_none()).count();
                    lanes.iter_mut().filter(|l| l.is_none()).for_each(|l| *l = x);
                    return (left == 1).then_some(lanes);
                }
                _ => return None,
            }
        }
    }
    fn store_source(&self, mut v: Value, bytes: u32) -> Value {
        while let Some(Inst::Cast(CastOp::Trunc | CastOp::Zext | CastOp::Sext | CastOp::PtrToInt | CastOp::IntToPtr, to, x)) = self.def(v) {
            if to == Type::B1 || self.ty(x) == Type::B1 || self.ty(x).bytes() < bytes || self.needed(v) {
                break;
            }
            v = x;
        }
        v
    }
}
