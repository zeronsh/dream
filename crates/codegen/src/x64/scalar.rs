use crate::isel::*;
use crate::magic;
use crate::mir::*;
use super::{MInst, Op, X64};
use dream_ir::*;
use dream_obj::{Form, Os};
use dream_x64::abi::Reg;
use dream_x64::asm::{Alu, Cond, Shift, Un1, vop};

fn alu(o: Alu, size: u8) -> MInst {
    MInst { sub: o as u8, ..MInst::new(Op::Alu, size) }
}
const fn c(x: Cond) -> u8 {
    x as u8
}

#[derive(Clone, Copy)]
pub struct Choice {
    size: u8,
    d: VReg,
    t: VReg,
    e: VReg,
}

const SIBLINGS: usize = 12;

fn extreme(o: BinOp) -> Cond {
    match o {
        BinOp::SMin => Cond::L,
        BinOp::SMax => Cond::G,
        BinOp::UMin => Cond::B,
        _ => Cond::A,
    }
}

impl Isel<'_, X64> {
    pub fn instruction(&mut self, i: InstId) {
        if self.wide { self.wide_inst(i) } else { self.plain_inst(i) }
    }
    pub fn plain_inst(&mut self, i: InstId) {
        use Inst::*;
        let node = &self.f.insts[i];
        let r = node.first;
        match node.op {
            Nop | Assume(_) | Valid(..) => {}
            MaskLoad(ty, m, p, off, mem) => {
                let at = self.amode(p, off).within(mem);
                self.load_some_lanes(r, ty, m, at)
            }
            MaskStore(..) => unreachable!("a masked store without mask registers"),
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
                let adds = self.cx.target.os == Os::Windows && self.cx.target.form == Form::Library;
                self.push(MInst { sub: adds as u8, ..MInst::new(Op::ThreadPtr, 8) }, &[Opnd::reg(d)], &[]);
            }
            Check(v, code) => {
                let k = self.cond(v);
                self.trap_if(cc::negate(k), code);
            }
            Ck(o, a, b) => {
                let d = if self.uses[r.0 as usize] > 0 { self.reg(r) } else { self.gpr() };
                let k = self.checked(o, a, b, d);
                self.trap_if(k, TrapCode::Overflow);
            }
            Ovf(o, a, b) => {
                let flag = Value(r.0 + 1);
                let z = self.needed(flag).then(|| self.cleared());
                let k = self.ovf(o, a, b, r);
                let joined = matches!(o, CkOp::UAdd | CkOp::USub) && k == Cond::B as u8 && self.joins_carry(flag);
                if let Some(z) = z.filter(|_| !(joined && self.single(flag))) {
                    let d = self.reg(flag);
                    self.setcc_in(k, d, z);
                }
            }
            Carry(subtracts, a, b, c) => {
                let flag = Value(r.0 + 1);
                let joined = self.joins_carry(flag);
                self.add_with_carry(subtracts, a, b, c, r);
                if self.needed(flag) && !(joined && self.single(flag)) {
                    let d = self.reg(flag);
                    self.setcc(Cond::B as u8, d);
                }
            }
            MulWide(signed, a, b) => {
                let (lo, hi) = (Value(r.0), Value(r.0 + 1));
                let l = if self.needed(lo) { self.reg(lo) } else { self.gpr() };
                let h = if self.needed(hi) { self.reg(hi) } else { self.gpr() };
                let x = self.reg(a);
                let y = self.rm(b);
                if !self.needed(hi) {
                    self.push_rm(MInst::new(Op::Imul, 8), &[Opnd::tied(l, 1)], &[Opnd::reg(x)], y);
                } else {
                    self.mul_wide(signed, l, h, x, y);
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
                    self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::BlackBox, 8) }, &[Opnd::tied(d, 1)], &[Opnd::reg(s)]);
                }
            }
            CycleCount => {
                let (lo, hi, t) = (self.gpr(), self.gpr(), self.gpr());
                self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::Rdtsc, 8) }, &[Opnd::fixed(lo, Reg::RAX), Opnd::fixed(hi, Reg::RDX)], &[]);
                self.shift_imm(Shift::Shl, 8, t, hi, 32);
                let d = self.reg(r);
                self.alu_rr(Alu::Or, 8, d, t, lo);
            }
            SwitchStack { save, to, arg, block } => {
                let (a, b, s) = (self.reg(arg), self.reg(to), self.reg(save));
                let d = self.reg(r);
                let i = MInst { flags: MInst::EFFECT | MInst::READS | MInst::WRITES, sub: block.is_some() as u8, ..MInst::new(Op::SwitchStack, 8) };
                let mut uses = vec![Opnd::fixed(s, Reg::RSI), Opnd::fixed(b, Reg::RDX), Opnd::fixed(a, Reg::RDI)];
                if block.is_some() {
                    uses.push(Opnd::fixed(self.reg(block), Reg::RCX));
                }
                self.push(i, &[Opnd::fixed(d, Reg::RDI)], &uses);
            }
            Pause => self.push(MInst { flags: MInst::EFFECT, ..MInst::new(Op::Pause, 8) }, &[], &[]),
            Prefetch(p) => {
                let am = self.amode(p, 0);
                self.push_mem(MInst { flags: MInst::EFFECT, ..MInst::new(Op::Prefetch, 8) }, &[], &[], am);
            }
            Fence(o) => {
                if o == Order::SeqCst {
                    self.push(MInst { flags: MInst::EFFECT | MInst::READS | MInst::WRITES, ..MInst::new(Op::Mfence, 8) }, &[], &[]);
                }
            }
            AtomicLoad(ty, p, _) => {
                let am = self.amode(p, 0);
                let f = MInst::EFFECT | MInst::READS | MInst::WRITES;
                self.load_am(r, ty, am, f);
            }
            AtomicStore(v, p, o) => self.atomic_store(v, p, o),
            AtomicRmw(o, p, v, _) => self.atomic_rmw(r, o, p, v),
            CmpXchg(p, e, n, _) => {
                self.cmpxchg(r, p, e, n);
                let ok = Value(r.0 + 1);
                if self.needed(ok) {
                    let d = self.reg(ok);
                    self.setcc(c(Cond::E), d);
                }
            }
            MemCopy(d, s, n, _) => self.mem_copy(d, s, n),
            MemMove(d, s, n, _) => self.mem_move(d, s, n),
            MemSet(d, b, n, _) => self.mem_set(d, b, n),
            MemEq(a, b, n) => {
                let (z, d) = (self.cleared(), self.reg(r));
                let k = self.mem_eq(a, b, n);
                self.setcc_in(k, d, z);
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
                    let (z, d) = (self.cleared(), self.reg(r));
                    let k = self.cmp(k, a, b);
                    self.setcc_in(k, d, z);
                }
            }
            Fcmp(k, a, b) => {
                if self.ty(a).is_vector() {
                    self.vec_fcmp(r, k, a, b);
                } else {
                    let (z, d) = (self.cleared(), self.reg(r));
                    let k = self.fcmp(k, a, b);
                    self.setcc_in(k, d, z);
                }
            }
            Select(k, a, b) => {
                if let Some(x) = self.converted_or_least(k, a, b) {
                    self.convert_or_least(r, x);
                } else if let Some(x) = self.converted_or_least_number(k, a, b) {
                    self.convert_or_least_number(r, x);
                } else if self.ty(k).is_vector() {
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
            Sha(ShaOp::Rounds, a, b, c) => self.sha_rounds(r, a, b, c),
            op @ Sha(..) => panic!("{op:?} has no instruction on this processor"),
        }
    }

    fn far_address(&mut self, r: Value, base: Remat, o: i32) {
        let d = self.reg(r);
        let base = self.constant(base, 8);
        self.add_imm(8, d, base, o);
    }
    fn aligned_slot(&mut self, r: Value, s: Slot, o: i32) {
        let align = 1i32 << self.f.slots[s].align_log2;
        let t = self.gpr();
        self.lea(8, t, Am { sym: MSym::Slot, target: s.0, disp: align - 16, ..Am::NONE });
        let u = if o == 0 { self.reg(r) } else { self.gpr() };
        self.alu_ri(Alu::And, 8, u, t, -align);
        if o != 0 {
            let d = self.reg(r);
            self.add_imm(8, d, u, o);
        }
    }

    pub fn alu_rr(&mut self, o: Alu, size: u8, d: VReg, a: VReg, b: VReg) {
        self.alu_src(o, size, d, a, Src::R(b));
    }
    pub fn alu_ri(&mut self, o: Alu, size: u8, d: VReg, a: VReg, k: i32) {
        self.alu_src(o, size, d, a, Src::I(k));
    }
    pub fn alu_src(&mut self, o: Alu, size: u8, d: VReg, a: VReg, b: Src) {
        let i = alu(o, size);
        match b {
            Src::I(k) => self.push(MInst { imm: k, flags: MInst::HAS_IMM, ..i }, &[Opnd::tied(d, 1)], &[Opnd::reg(a)]),
            Src::R(b) => {
                let commutes = !matches!(o, Alu::Sub | Alu::Sbb);
                self.push(i, &[Opnd::tied(d, if commutes { 3 } else { 1 })], &[Opnd::reg(a), Opnd::mem_ok(b)]);
            }
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..i }, &[Opnd::tied(d, 1)], &[Opnd::reg(a)], m),
        }
    }
    pub fn use_flags(&mut self) {
        self.group.last_mut().unwrap().flags |= MInst::FLAGS_USED;
    }

    pub fn cleared(&mut self) -> VReg {
        let z = self.gpr();
        self.push(MInst::new(Op::Clear, 4), &[Opnd::reg(z)], &[]);
        z
    }
    pub fn setcc(&mut self, k: u8, d: VReg) {
        let z = self.cleared();
        self.setcc_in(k, d, z);
    }
    pub fn setcc_in(&mut self, k: u8, d: VReg, z: VReg) {
        match k {
            cc::TRUE | cc::FALSE => {
                let s = self.int((k == cc::TRUE) as i64);
                self.copy(d, s);
            }
            cc::EQ_ORD | cc::NE_UNO => {
                let (a, b, y) = (self.gpr(), self.gpr(), self.cleared());
                let (ca, cb, o) = if k == cc::EQ_ORD { (Cond::E, Cond::Np, Alu::And) } else { (Cond::Ne, Cond::P, Alu::Or) };
                self.set(ca, a, z);
                self.set(cb, b, y);
                self.alu_rr(o, 4, d, a, b);
            }
            _ => self.push(MInst { sub: k, ..MInst::new(Op::Setcc, 4) }, &[Opnd::tied(d, 1)], &[Opnd::reg(z)]),
        }
    }
    pub fn set(&mut self, c: Cond, d: VReg, z: VReg) {
        self.push(MInst { sub: c as u8, ..MInst::new(Op::Setcc, 4) }, &[Opnd::tied(d, 1)], &[Opnd::reg(z)]);
    }

    fn compares_scalars(&self, v: Value) -> bool {
        self.single(v) && !self.needed(v) && (matches!(self.def(v), Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if !self.ty(a).is_vector()) || self.order(v).is_some())
    }
    fn is_carry(&self, v: Value) -> bool {
        let Def::Inst(i, 1) = self.f.values[v].def else { return false };
        matches!(self.f.insts[i].op, Inst::Carry(..) | Inst::Ovf(CkOp::UAdd | CkOp::USub, ..))
    }
    fn into_carry(&mut self, v: Value) {
        let mut from = self.reg(v);
        if self.out.vregs[from].is_remat() {
            let held = self.gpr();
            self.copy(held, from);
            from = held;
        }
        let t = self.gpr();
        self.push(MInst::new(Op::Carry, 1), &[Opnd::tied(t, 1)], &[Opnd::reg(from)]);
        self.use_flags();
    }
    fn add_with_carry(&mut self, subtracts: bool, a: Value, b: Value, c: Value, r: Value) {
        let (a, b) = if subtracts { (a, b) } else { self.prefer_load_second(a, b, 8) };
        let mut x = self.reg(a);
        if self.out.vregs[x].is_remat() {
            let held = self.gpr();
            self.copy(held, x);
            x = held;
        }
        let y = self.imm32(b).map_or_else(|| self.rm(b), Src::I);
        let d = if self.needed(r) { self.reg(r) } else { self.gpr() };
        self.into_carry(c);
        self.alu_src(if subtracts { Alu::Sbb } else { Alu::Adc }, 8, d, x, y);
        self.use_flags();
    }
    fn zero_or_one(&mut self, v: Value, d: VReg) {
        let z = self.cleared();
        let k = self.cond(v);
        self.setcc_in(k, d, z);
    }

    pub fn carries(&self, v: Value) -> bool {
        if self.is_carry(v) {
            return self.single(v) && !self.needed(v) && self.def_block(v) == self.cur;
        }
        let Some(Inst::Cmp(k, a, b)) = self.def(v) else { return self.single(v) && !self.needed(v) && self.order(v).is_some_and(|o| !o.signed) };
        if !self.compares_scalars(v) || self.ty(a) == Type::B1 || self.iconst(a).is_some() {
            return false;
        }
        match (k, self.iconst(b)) {
            (Cc::Ult | Cc::Uge, c) => c != Some(0),
            (Cc::Ugt | Cc::Ule, None) => true,
            (Cc::Ugt | Cc::Ule, Some(c)) => c != -1 && c < (1 << (self.ty(a).bytes().min(4) * 8 - 1)) - 1 && i32::try_from(c).is_ok(),
            (Cc::Eq | Cc::Ne, c) => c == Some(0),
            _ => false,
        }
    }
    pub fn sets_carry(&self, v: Value) -> bool {
        match self.def(v) {
            Some(Inst::Carry(..) | Inst::Ovf(..)) => true,
            Some(Inst::Cmp(Cc::Ult | Cc::Eq, ..)) => true,
            Some(Inst::Cmp(k, _, b)) => matches!((k, self.imm32(b)), (Cc::Ule, Some(_)) | (Cc::Ugt, None)),
            _ => self.order(v).is_some_and(|o| o.upright),
        }
    }
    pub fn carry(&mut self, v: Value) -> bool {
        if self.is_carry(v) {
            self.into_carry(v);
            return true;
        }
        let Some(Inst::Cmp(k, a, b)) = self.def(v) else {
            let o = self.order(v).unwrap();
            self.compare_in_order(v, o);
            return o.upright;
        };
        self.mark_folding(v);
        let size = self.ty(a).bytes() as u8;
        let next = match (k, self.imm32(b)) {
            (Cc::Eq | Cc::Ne, _) => Some(1),
            (Cc::Ugt | Cc::Ule, Some(c)) => Some(c + 1),
            _ => None,
        };
        if let Some(c) = next {
            let i = MInst { imm: c, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, size) };
            match self.rm(a) {
                Src::M(m) => self.push_mem(MInst { flags: i.flags | MInst::READS, ..i }, &[], &[], m),
                Src::R(r) => self.push(i, &[], &[Opnd::mem_ok(r)]),
                Src::I(_) => unreachable!(),
            }
            return matches!(k, Cc::Eq | Cc::Ule);
        }
        let (a, b) = if matches!(k, Cc::Ugt | Cc::Ule) { (b, a) } else { (a, b) };
        self.cmp_sized(Cc::Ult, a, b, size);
        matches!(k, Cc::Ult | Cc::Ugt)
    }
    fn add_carry(&mut self, size: u8, d: VReg, x: VReg, v: Value, subtract: bool) {
        let held = self.gpr();
        let constant = self.out.vregs[x].is_remat();
        if constant {
            self.copy(held, x);
        }
        let set = self.carry(v);
        let (o, k) = match (set, subtract) {
            (true, false) => (Alu::Adc, 0),
            (false, false) => (Alu::Sbb, -1),
            (true, true) => (Alu::Sbb, 0),
            (false, true) => (Alu::Adc, -1),
        };
        self.alu_ri(o, size, d, if constant { held } else { x }, k);
    }
    fn carried(&self, v: Value) -> Option<Value> {
        match self.def(v) {
            Some(Inst::Cast(CastOp::Zext, _, x)) if self.single(v) && !self.needed(v) && self.ty(x) == Type::B1 && self.carries(x) => Some(x),
            _ => None,
        }
    }

    pub fn movzx(&mut self, from: u8, d: VReg, s: Src) {
        let f = if matches!(s, Src::M(_)) { MInst::READS } else { 0 };
        self.push_rm(MInst { flags: f, ..MInst::new(Op::Movzx, from) }, &[Opnd::reg(d)], &[], s);
    }
    pub fn movsx(&mut self, from: u8, to: u8, d: VReg, s: Src) {
        let f = if matches!(s, Src::M(_)) { MInst::READS } else { 0 };
        self.push_rm(MInst { sub: to, flags: f, ..MInst::new(Op::Movsx, from) }, &[Opnd::reg(d)], &[], s);
    }
    pub fn ext(&mut self, v: Value, signed: bool) -> VReg {
        let ty = self.ty(v);
        let n = ty.bytes() as u8;
        if n >= 4 {
            return self.reg(v);
        }
        if let Some(k) = self.iconst(v) {
            return self.int(if signed { k as i32 as u32 as i64 } else { k & ((1i64 << (n * 8)) - 1) });
        }
        if !signed && self.upper_zero(v) {
            return self.reg(v);
        }
        let d = self.gpr();
        if signed && ty != Type::B1 {
            let s = self.rm(v);
            self.movsx(n, 4, d, s);
        } else {
            let s = self.rm(v);
            self.movzx(1.max(n), d, s);
        }
        d
    }
    pub fn sext_to(&mut self, v: Value, size: u8, d: VReg) {
        let n = self.ty(v).bytes() as u8;
        if n >= size {
            let s = self.reg(v);
            self.copy(d, s);
        } else {
            let s = self.rm(v);
            if self.ty(v) == Type::B1 {
                let t = self.gpr();
                self.movzx(1, t, s);
                self.push(MInst::new(Op::Neg, size), &[Opnd::tied(d, 1)], &[Opnd::reg(t)]);
            } else {
                self.movsx(n, size, d, s);
            }
        }
    }
    pub fn mov32(&mut self, d: VReg, s: VReg) {
        self.movzx(4, d, Src::R(s));
    }

    pub fn cond(&mut self, v: Value) -> u8 {
        if !self.needed(v)
            && self.single(v)
            && let Some(o) = self.order(v)
        {
            return self.compare_in_order(v, o);
        }
        if self.needed(v) && !matches!(self.def(v), Some(Inst::Cmp(..) | Inst::Iconst(..))) {
            return self.test_b1(v);
        }
        if (self.needed(v) || !self.single(v))
            && let Some(op) = self.def(v)
            && matches!(op, Inst::Cmp(..) | Inst::Fcmp(..) | Inst::Un(UnOp::Not, _) | Inst::Bin(BinOp::Xor, ..))
        {
            let f = self.f;
            f.operands(&op, |x| {
                self.reg(x);
            });
        }
        match self.def(v) {
            Some(Inst::Iconst(_, k)) => return if k & 1 != 0 { cc::TRUE } else { cc::FALSE },
            Some(Inst::Cmp(k, a, b)) if !self.ty(a).is_vector() => {
                self.mark_folding(v);
                return self.cmp(k, a, b);
            }
            Some(Inst::Fcmp(k, a, b)) if !self.ty(a).is_vector() => {
                self.mark_folding(v);
                return self.fcmp(k, a, b);
            }
            Some(Inst::Un(UnOp::Not, a)) => {
                self.mark_folding(v);
                let k = self.cond(a);
                return cc::negate(k);
            }
            Some(Inst::Bin(BinOp::Xor, a, b)) if self.iconst(b) == Some(1) => {
                self.mark_folding(v);
                let k = self.cond(a);
                return cc::negate(k);
            }
            Some(Inst::Cast(CastOp::Trunc, _, a)) => {
                if let Some(Inst::Bin(BinOp::LShr | BinOp::AShr, x, n)) = self.def(a) {
                    if let Some(n) = self.iconst(n).filter(|n| (0..32).contains(n) && (*n as u32) < self.ty(a).scalar_bits()) {
                        let r = self.reg(x);
                        self.test_ri(4, r, (1u32 << n) as i32);
                        return c(Cond::Ne);
                    }
                    if self.ty(a).bytes() >= 4 && self.def_is_wide_shift(a) {
                        let (r, k) = (self.reg(x), self.reg(n));
                        let size = self.ty(x).bytes() as u8;
                        self.push(MInst::new(Op::Bt, size), &[], &[Opnd::reg(r), Opnd::reg(k)]);
                        return c(Cond::B);
                    }
                }
                let r = self.reg(a);
                self.test_ri(4, r, 1);
                return c(Cond::Ne);
            }
            _ => {}
        }
        if let Def::Inst(i, _) = self.f.values[v].def
            && let Some(k) = self.sink_flags(i, v)
        {
            return k;
        }
        self.test_b1(v)
    }
    fn def_is_wide_shift(&self, a: Value) -> bool {
        matches!(self.def(a), Some(Inst::Bin(BinOp::LShr, _, n)) if self.iconst(n).is_none())
    }
    fn test_b1(&mut self, v: Value) -> u8 {
        let r = self.reg(v);
        self.push(MInst::new(Op::Test, 1), &[], &[Opnd::reg(r), Opnd::reg(r)]);
        c(Cond::Ne)
    }
    pub fn test_ri(&mut self, size: u8, r: VReg, k: i32) {
        self.push(MInst { imm: k, flags: MInst::HAS_IMM, ..MInst::new(Op::TestImm, size) }, &[], &[Opnd::reg(r)]);
    }

    fn sink_flags(&mut self, i: InstId, v: Value) -> Option<u8> {
        let op = self.f.insts[i].op;
        let first = self.f.insts[i].first;
        match op {
            Inst::Ovf(o, a, b) if v.0 == first.0 + 1 => {
                if !self.can_sink(i) {
                    return None;
                }
                self.mark_done(i);
                Some(self.ovf(o, a, b, first))
            }
            Inst::Carry(subtracts, a, b, c) if v.0 == first.0 + 1 => {
                if !self.can_sink(i) {
                    return None;
                }
                self.mark_done(i);
                self.add_with_carry(subtracts, a, b, c, first);
                Some(Cond::B as u8)
            }
            Inst::CmpXchg(p, e, n, _) if v.0 == first.0 + 1 => {
                if !self.can_sink_effect(i) {
                    return None;
                }
                self.mark_done(i);
                self.cmpxchg(first, p, e, n);
                Some(c(Cond::E))
            }
            Inst::MemEq(a, b, n) => {
                if !self.can_sink_effect(i) || !self.single(v) {
                    return None;
                }
                self.mark_done(i);
                Some(self.mem_eq(a, b, n))
            }
            _ => None,
        }
    }

    pub fn cmp(&mut self, k: Cc, a: Value, b: Value) -> u8 {
        let ty = self.ty(a);
        if self.iconst(a).is_some() && self.iconst(b).is_none() {
            return self.cmp(k.swap(), b, a);
        }
        if self.wide
            && let Some(c) = self.mask_test(k, a, b)
        {
            return c;
        }
        if let Some(c) = self.whole_test(k, a, b) {
            return c;
        }
        if ty == Type::B1 {
            let k = match k {
                Cc::Slt => Cc::Ugt,
                Cc::Sgt => Cc::Ult,
                Cc::Sle => Cc::Uge,
                Cc::Sge => Cc::Ule,
                k => k,
            };
            return self.cmp_sized(k, a, b, 1);
        }
        self.cmp_sized(k, a, b, ty.bytes() as u8)
    }
    fn cmp_sized(&mut self, k: Cc, a: Value, b: Value, size: u8) -> u8 {
        let native = c(Cond::of(k));
        if self.iconst(b) == Some(0) {
            return self.cmp_zero(k, a, size);
        }
        if self.iconst(b) == Some(-1) && matches!(k, Cc::Sgt | Cc::Sle) {
            return self.cmp_zero(if k == Cc::Sgt { Cc::Sge } else { Cc::Slt }, a, size);
        }
        if let Some(n) = self.imm32(b) {
            if size == 2 && n as i8 as i32 != n && !self.load_foldable(a) {
                let signed = matches!(k, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
                let r = self.ext(a, signed);
                let n = if signed { n } else { n & 0xffff };
                self.push(MInst { imm: n, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, 4) }, &[], &[Opnd::mem_ok(r)]);
                return native;
            }
            let i = MInst { imm: n, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, size) };
            match self.rm(a) {
                Src::M(m) => self.push_mem(MInst { flags: i.flags | MInst::READS, ..i }, &[], &[], m),
                Src::R(r) => self.push(i, &[], &[Opnd::mem_ok(r)]),
                Src::I(_) => unreachable!(),
            }
            return native;
        }
        if self.load_foldable(a) && !self.load_foldable(b) {
            let r = self.reg(b);
            let m = self.fold_load(a).unwrap();
            self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::MCmp, size) }, &[], &[Opnd::reg(r)], m);
            return native;
        }
        let x = self.reg(a);
        match self.rm(b) {
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Cmp, size) }, &[], &[Opnd::reg(x)], m),
            Src::R(y) => self.push(MInst::new(Op::Cmp, size), &[], &[Opnd::reg(x), Opnd::mem_ok(y)]),
            Src::I(_) => unreachable!(),
        }
        native
    }

    fn cmp_zero(&mut self, k: Cc, a: Value, size: u8) -> u8 {
        let k = match k {
            Cc::Ult => return cc::FALSE,
            Cc::Uge => return cc::TRUE,
            Cc::Ule => Cc::Eq,
            Cc::Ugt => Cc::Ne,
            k => k,
        };
        let native = match k {
            Cc::Slt => c(Cond::S),
            Cc::Sge => c(Cond::Ns),
            _ => c(Cond::of(k)),
        };
        let eq = matches!(k, Cc::Eq | Cc::Ne);
        if let Some(Inst::Bin(BinOp::And, x, y)) = self.def(a)
            && !self.needed(a)
            && self.single(a)
            && (eq || size >= 4)
        {
            if eq
                && size >= 4
                && let Some(n) = self.single_bit(y)
            {
                let (x, n) = (self.reg(x), self.reg(n));
                self.push(MInst::new(Op::Bt, size), &[], &[Opnd::reg(x), Opnd::reg(n)]);
                return if k == Cc::Eq { c(Cond::Ae) } else { c(Cond::B) };
            }
            if let Some(m) = self.iconst(y) {
                let m = if size < 4 { m & ((1 << (size * 8)) - 1) } else { m };
                if eq && (0..=i32::MAX as i64).contains(&m) {
                    if self.load_foldable(x) {
                        let am = self.fold_load(x).unwrap();
                        let s = if m < 256 { 1 } else { size };
                        let imm = if s == 1 { m as i8 as i32 } else { m as i32 };
                        self.push_mem(MInst { imm, flags: MInst::HAS_IMM | MInst::READS, ..MInst::new(Op::TestImm, s) }, &[], &[], am);
                        return native;
                    }
                    let x = self.reg(x);
                    self.test_ri(4, x, m as i32);
                    return native;
                }
                if let Ok(m) = i32::try_from(m) {
                    let x = self.reg(x);
                    self.test_ri(size, x, m);
                    return native;
                }
                if eq && m.count_ones() == 1 {
                    let x = self.reg(x);
                    self.push(MInst { imm: m.trailing_zeros() as i32, flags: MInst::HAS_IMM, ..MInst::new(Op::BtImm, 8) }, &[], &[Opnd::reg(x)]);
                    return if k == Cc::Eq { c(Cond::Ae) } else { c(Cond::B) };
                }
            }
            let x = self.reg(x);
            match self.rm(y) {
                Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Test, size) }, &[], &[Opnd::reg(x)], m),
                Src::R(y) => self.push(MInst::new(Op::Test, size), &[], &[Opnd::reg(x), Opnd::mem_ok(y)]),
                Src::I(_) => unreachable!(),
            }
            return native;
        }
        if size >= 4
            && matches!(self.def(a), Some(Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::AndNot, ..)))
            && (eq || !matches!(self.def(a), Some(Inst::Bin(BinOp::Add | BinOp::Sub, ..))) || matches!(k, Cc::Slt | Cc::Sge))
            && self.can_sink_value(a)
        {
            self.reg(a);
            if self.try_sink(a) && self.last_sets_zero_flag(a, size, k) {
                self.use_flags();
                return native;
            }
        }
        if self.load_foldable(a) {
            let m = self.fold_load(a).unwrap();
            self.push_mem(MInst { imm: 0, flags: MInst::HAS_IMM | MInst::READS, ..MInst::new(Op::CmpImm, size) }, &[], &[], m);
            return native;
        }
        let r = self.reg(a);
        self.push(MInst::new(Op::Test, size), &[], &[Opnd::reg(r), Opnd::reg(r)]);
        native
    }
    fn single_bit(&self, y: Value) -> Option<Value> {
        match self.def(y) {
            Some(Inst::Bin(BinOp::Shl, one, n)) if self.iconst(one) == Some(1) => Some(n),
            _ => None,
        }
    }
    fn last_sets_zero_flag(&mut self, a: Value, size: u8, k: Cc) -> bool {
        let r = self.reg(a);
        let Some(last) = self.group.last().copied() else { return false };
        if last.ndefs == 0 || last.size != size && (last.size != 4 || !matches!(k, Cc::Eq | Cc::Ne)) || self.out.ops[last.ops as usize].v != r {
            return false;
        }
        let sub = last.sub;
        let ok = match last.op {
            Op::Add | Op::AddImm => matches!(k, Cc::Eq | Cc::Ne | Cc::Slt | Cc::Sge),
            Op::Alu if sub == Alu::Add as u8 || sub == Alu::Sub as u8 => matches!(k, Cc::Eq | Cc::Ne | Cc::Slt | Cc::Sge),
            Op::Alu => matches!(sub, 1 | 4 | 6),
            Op::Bls => true,
            Op::Bmi3 => last.vop == vop::ANDN,
            _ => false,
        };
        if ok {
            let commutes = last.nuses == 2 && !last.has(MInst::HAS_MEM);
            let d = &mut self.out.ops[last.ops as usize];
            if d.con == Con::Reg && !matches!(last.op, Op::Bls | Op::Bmi3) {
                *d = Opnd::tied(d.v, if commutes { 3 } else { 1 });
            }
        }
        ok
    }

    pub fn fcmp(&mut self, k: Fcc, a: Value, b: Value) -> u8 {
        let (a, b, native) = match k {
            Fcc::Gt => (a, b, c(Cond::A)),
            Fcc::Ge => (a, b, c(Cond::Ae)),
            Fcc::Lt => (b, a, c(Cond::A)),
            Fcc::Le => (b, a, c(Cond::Ae)),
            Fcc::Eq if a == b => (a, b, c(Cond::Np)),
            Fcc::Ne if a == b => (a, b, c(Cond::P)),
            Fcc::Eq => (a, b, cc::EQ_ORD),
            Fcc::Ne => (a, b, cc::NE_UNO),
            Fcc::Ord => (a, b, c(Cond::Np)),
            Fcc::Uno => (a, b, c(Cond::P)),
        };
        let op = if self.ty(a) == Type::F32 { vop::VUCOMISS } else { vop::VUCOMISD };
        let x = self.reg(a);
        let y = self.vrm(b, self.ty(a).bytes() as u8);
        self.push_vrm(MInst { vop: op, ..MInst::new(Op::VCmp, 16) }, &[], &[Opnd::reg(x)], y);
        native
    }

    fn select(&mut self, r: Value, k: Value, a: Value, b: Value) {
        let ty = self.ty(a);
        if !ty.is_gpr() {
            return self.select_vec_by_flag(r, k, a, b);
        }
        if ty == Type::B1 && self.ordered(r) {
            return;
        }
        let d = self.reg(r);
        let size = alu_size(ty);
        if let (Some(1), Some(0)) = (self.iconst(a), self.iconst(b))
            && ty != Type::B1
        {
            return self.zero_or_one(k, d);
        }
        if ty != Type::B1
            && let (Some(x), Some(y)) = (self.iconst(a), self.iconst(b))
            && matches!(x.wrapping_sub(y), 1 | -1)
            && self.carries(k)
        {
            let base = self.reg(b);
            return self.add_carry(size, d, base, k, x.wrapping_sub(y) == -1);
        }
        let (t, e) = (self.reg(a), self.reg(b));
        let siblings = self.sibling_selects(k, &[a, b]);
        let k = self.cond(k);
        for s in siblings {
            self.select_by(k, s);
        }
        self.select_by(k, Choice { size, d, t, e });
    }
    fn sibling_selects(&mut self, k: Value, used: &[Value]) -> Vec<Choice> {
        let mut found = vec![];
        if self.single(k) {
            return found;
        }
        let mut used = used.to_vec();
        let f = self.f;
        let insts = &f.blocks[self.cur].insts;
        let end = (self.root_pos as usize - 1).min(insts.len());
        for &i in insts[end.saturating_sub(SIBLINGS)..end].iter().rev() {
            let r = f.insts[i].first;
            let Inst::Select(c, a, b) = f.insts[i].op else { continue };
            if c != k || !self.ty(a).is_gpr() || !self.needed(r) || used.contains(&r) || !self.can_sink(i) {
                continue;
            }
            self.mark_done(i);
            used.extend([a, b]);
            found.push(Choice { size: alu_size(self.ty(a)), d: self.reg(r), t: self.reg(a), e: self.reg(b) });
        }
        found
    }
    pub fn sink_selects(&mut self, k: Value) -> Vec<Choice> {
        self.sibling_selects(k, &[])
    }
    pub fn select_by(&mut self, k: u8, s: Choice) {
        let Choice { size, d, mut t, mut e } = s;
        let mut k = match k {
            cc::TRUE | cc::FALSE => {
                let s = if k == cc::TRUE { t } else { e };
                if size == 4 { self.mov32(d, s) } else { self.copy(d, s) }
                return;
            }
            k => k,
        };
        if k == cc::EQ_ORD {
            k = cc::NE_UNO;
            std::mem::swap(&mut t, &mut e);
        }
        if k == cc::NE_UNO {
            let m = self.gpr();
            self.push(MInst { sub: c(Cond::Ne), ..MInst::new(Op::Cmov, size) }, &[Opnd::tied(m, 1)], &[Opnd::reg(e), Opnd::reg(t)]);
            self.push(MInst { sub: c(Cond::P), ..MInst::new(Op::Cmov, size) }, &[Opnd::tied(d, 1)], &[Opnd::reg(m), Opnd::reg(t)]);
            return;
        }
        self.cmov(k, size, d, e, t);
    }
    pub fn cmov(&mut self, k: u8, size: u8, d: VReg, els: VReg, then: VReg) {
        self.push(MInst { sub: k, ..MInst::new(Op::Cmov, size) }, &[Opnd::tied(d, 3)], &[Opnd::reg(els), Opnd::mem_ok(then)]);
    }

    pub fn addr(&mut self, r: Value, base: Value, index: Value, scale: u32, disp: i32) {
        let d = self.reg(r);
        if index.is_none() {
            let am = self.amode(base, 0);
            let total = am.disp.checked_add(disp).filter(|k| am.sym == MSym::None || near(*k));
            match (am, total) {
                (Am { base: Some(b), index: None, sym: MSym::None, .. }, Some(k)) => {
                    if k == 0 {
                        self.copy(d, b)
                    } else {
                        self.add_imm(8, d, b, k)
                    }
                }
                (am, Some(k)) => self.lea(8, d, Am { disp: k, ..am }),
                (am, None) => {
                    let t = self.gpr();
                    self.lea(8, t, am);
                    self.add_imm(8, d, t, disp);
                }
            }
            return;
        }
        if let Some(k) = self.iconst(index) {
            let off = (k as i128 * scale as i128 + disp as i128) as i64;
            let b = self.reg(base);
            match i32::try_from(off) {
                Ok(k) => self.add_imm(8, d, b, k),
                Err(_) => {
                    let k = self.int(off);
                    self.push(MInst::new(Op::Add, 8), &[Opnd::reg(d)], &[Opnd::reg(b), Opnd::reg(k)]);
                }
            }
            return;
        }
        let mut am = self.amode_indexed(base, index, scale, disp);
        if let Am { base: Some(b), index: Some(x), scale: 1, sym: MSym::None, disp: 0, .. } = am {
            self.push(MInst::new(Op::Add, 8), &[Opnd::reg(d)], &[Opnd::reg(b), Opnd::reg(x)]);
            return;
        }
        if am.base.is_none() && am.index.is_none() && am.sym == MSym::None {
            am.base = Some(self.int(0));
        }
        self.lea(8, d, am);
    }

    pub fn load(&mut self, r: Value, ty: Type, p: Value, off: i32, m: Mem) {
        let am = self.amode(p, off).within(m);
        self.load_am(r, ty, am, MInst::READS);
    }
    pub fn load_am(&mut self, r: Value, ty: Type, am: Am, flags: u8) {
        if !ty.is_gpr() {
            for k in 0..self.parts_of(ty) {
                let d = self.part(r, k);
                self.vload_bytes(d, self.part_bytes_exact(ty), am.offset((self.chunk * k) as i32), flags);
            }
            return;
        }
        let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else { self.gpr() };
        let n = ty.bytes() as u8;
        if n < 4 {
            self.push_mem(MInst { flags, ..MInst::new(Op::Movzx, n) }, &[Opnd::reg(d)], &[], am);
        } else {
            self.push_mem(MInst { flags, ..MInst::new(Op::Load, n) }, &[Opnd::reg(d)], &[], am);
        }
    }

    pub fn store(&mut self, v: Value, p: Value, off: i32, m: Mem) {
        let ty = self.ty(v);
        if !ty.is_gpr() {
            return self.vec_store(v, p, off, m);
        }
        let size = ty.bytes() as u8;
        if let Some(k) = self.iconst(v)
            && (size < 8 || i32::try_from(k).is_ok())
        {
            let am = self.amode(p, off).within(m);
            self.store_imm(size, k as i32, am);
            return;
        }
        if size < 8 || !m.has(Mem::VOLATILE) {
            if self.rmw_store(v, p, off, m, size) {
                return;
            }
        }
        if self.mask_store(v, p, off, m, size) {
            return;
        }
        let v = self.store_source(v, size);
        let r = self.reg(v);
        let am = self.amode(p, off).within(m);
        self.store_reg(size, r, am);
    }
    fn store_source(&self, mut v: Value, size: u8) -> Value {
        while let Some(Inst::Cast(CastOp::Trunc | CastOp::Zext | CastOp::Sext | CastOp::PtrToInt | CastOp::IntToPtr, to, x)) = self.def(v) {
            if to == Type::B1 || self.ty(x) == Type::B1 || self.ty(x).bytes() < size as u32 || self.needed(v) {
                break;
            }
            v = x;
        }
        v
    }
    pub fn store_reg(&mut self, size: u8, r: VReg, am: Am) {
        self.push_mem(MInst { flags: MInst::WRITES, ..MInst::new(Op::Store, size) }, &[], &[Opnd::reg(r)], am);
    }
    pub fn store_imm(&mut self, size: u8, k: i32, am: Am) {
        self.push_mem(MInst { imm: k, flags: MInst::WRITES | MInst::HAS_IMM, ..MInst::new(Op::StoreImm, size) }, &[], &[], am);
    }
    fn rmw_store(&mut self, v: Value, p: Value, off: i32, m: Mem, size: u8) -> bool {
        if self.needed(v) || !self.single(v) || m.has(Mem::VOLATILE) {
            return false;
        }
        if self.ty(v) == Type::B1 {
            return false;
        }
        let Def::Inst(i, 0) = self.f.values[v].def else { return false };
        let (o, a, b, carry) = match self.f.insts[i].op {
            Inst::Bin(BinOp::Add, a, b) | Inst::Ovf(CkOp::UAdd, a, b) => (Alu::Add, a, b, None),
            Inst::Bin(BinOp::Sub, a, b) | Inst::Ovf(CkOp::USub, a, b) => (Alu::Sub, a, b, None),
            Inst::Ck(CkOp::UAdd | CkOp::SAdd, a, b) if self.is_unseen(p) && self.traps_right_before(i, v) => (Alu::Add, a, b, None),
            Inst::Ck(CkOp::USub | CkOp::SSub, a, b) if self.is_unseen(p) && self.traps_right_before(i, v) => (Alu::Sub, a, b, None),
            Inst::Bin(BinOp::And, a, b) => (Alu::And, a, b, None),
            Inst::Bin(BinOp::Or, a, b) => (Alu::Or, a, b, None),
            Inst::Bin(BinOp::Xor, a, b) => (Alu::Xor, a, b, None),
            Inst::Carry(false, a, b, c) => (Alu::Adc, a, b, Some(c)),
            Inst::Carry(true, a, b, c) => (Alu::Sbb, a, b, Some(c)),
            _ => return false,
        };
        let flag = Value(v.0 + 1);
        let traps = match self.f.insts[i].op {
            Inst::Ck(CkOp::UAdd | CkOp::USub, ..) => Some(Cond::B),
            Inst::Ck(..) => Some(Cond::O),
            _ => None,
        };
        let sets_flag = !matches!(self.f.insts[i].op, Inst::Bin(..) | Inst::Ck(..)) && self.uses[flag.0 as usize] > 0;
        if sets_flag && !(self.single(flag) && self.needed(flag) && self.def_block(v) == self.cur) || self.done.contains(i.0 as usize) {
            return false;
        }
        let same = |s: &Self, x: Value| {
            let Some((i, ..)) = s.load_source(x) else { return false };
            matches!(s.f.insts[i].op, Inst::Load(_, q, qo, qm) if q == p && qo == off && !qm.has(Mem::VOLATILE))
        };
        let (x, y) = if same(self, a) {
            (a, b)
        } else if !matches!(o, Alu::Sub | Alu::Sbb) && same(self, b) {
            (b, a)
        } else {
            return false;
        };
        let joined = sets_flag && self.joins_carry(flag);
        self.mark_done(i);
        let k = self.imm32(y);
        let r = if k.is_none() { Some(self.reg(y)) } else { None };
        let am = self.fold_load(x).unwrap();
        if let Some(c) = carry {
            self.into_carry(c);
        }
        let flags = MInst::READS | MInst::WRITES | if carry.is_some() || sets_flag || traps.is_some() { MInst::FLAGS_USED } else { 0 };
        match r {
            Some(r) => self.push_mem(MInst { sub: o as u8, flags, ..MInst::new(Op::MAlu, size) }, &[], &[Opnd::reg(r)], am),
            None => self.push_mem(MInst { sub: o as u8, imm: k.unwrap(), flags: flags | MInst::HAS_IMM, ..MInst::new(Op::MAluImm, size) }, &[], &[], am),
        }
        if sets_flag && !joined {
            let d = self.reg(flag);
            self.setcc(Cond::B as u8, d);
        }
        if let Some(k) = traps {
            self.span(self.f.spans[i]);
            self.trap_if(k as u8, TrapCode::Overflow);
        }
        true
    }
    fn traps_right_before(&self, i: InstId, v: Value) -> bool {
        if self.def_block(v) != self.cur {
            return false;
        }
        let insts = &self.f.blocks[self.cur].insts;
        let Some(at) = insts.iter().rposition(|x| *x == i) else { return false };
        for x in &insts[at + 1..] {
            match &self.f.insts[*x].op {
                Inst::Store(w, ..) if *w == v => return true,
                op if op.is_pure() && !op.may_ub() || *op == Inst::Nop => {}
                _ => return false,
            }
        }
        false
    }

    fn ordered(&mut self, r: Value) -> bool {
        let Some(o) = self.order(r) else { return false };
        let (z, d) = (self.cleared(), self.reg(r));
        let k = self.compare_in_order(r, o);
        self.setcc_in(k, d, z);
        true
    }
    fn bin_b1(&mut self, r: Value, o: BinOp, a: Value, b: Value) {
        use BinOp::*;
        if self.ordered(r) {
            return;
        }
        let d = self.reg(r);
        let (x, y) = (self.reg(a), self.reg(b));
        match o {
            Add | Sub | Xor => self.alu_rr(Alu::Xor, 4, d, x, y),
            And | Mul | UMin | SMax => self.alu_rr(Alu::And, 4, d, x, y),
            Or | UMax | SMin | UAddSat | SAddSat => self.alu_rr(Alu::Or, 4, d, x, y),
            AndNot | USubSat | SSubSat => {
                let t = self.gpr();
                self.alu_ri(Alu::Xor, 4, t, y, 1);
                self.alu_rr(Alu::And, 4, d, x, t);
            }
            Shl | LShr | AShr | Rotl | Rotr | UDiv | SDiv => self.copy(d, x),
            URem | SRem | SMulHi | UMulHi => {
                let z = self.int(0);
                self.copy(d, z);
            }
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }

    fn shift_operand(&self, v: Value) -> Option<(Value, u8)> {
        if self.needed(v) || !self.single(v) || self.ty(v).bytes() < 4 {
            return None;
        }
        match self.def(v) {
            Some(Inst::Bin(BinOp::Shl, x, k)) => match self.iconst(k) {
                Some(k @ 1..=3) => Some((x, 1 << k)),
                _ => None,
            },
            _ => None,
        }
    }
    fn scaled_operand(&self, v: Value) -> Option<(Value, u8, u8)> {
        if self.needed(v) || !self.single(v) || self.ty(v).bytes() < 4 {
            return None;
        }
        let Some(Inst::Bin(BinOp::Mul, x, k)) = self.def(v) else { return None };
        let k = self.iconst(k)?;
        let s = 1 << k.trailing_zeros().min(3);
        (s > 1 && matches!(k / s, 3 | 5 | 9)).then(|| (x, (k / s) as u8, s as u8))
    }

    pub fn bin(&mut self, r: Value, o: BinOp, a: Value, b: Value, ty: Type) {
        use BinOp::*;
        let size = alu_size(ty);
        let bits = ty.scalar_bits();
        let (a, b) = if o.commutative() && self.iconst(a).is_some() && self.iconst(b).is_none() { (b, a) } else { (a, b) };
        match o {
            Add => self.add(r, a, b, size),
            Sub => self.sub(r, a, b, size),
            Mul => self.mul(r, a, b, size),
            And => self.and(r, a, b, size),
            Or | Xor => {
                let d = self.reg(r);
                let op = if o == Or { Alu::Or } else { Alu::Xor };
                if o == Xor && self.iconst(b) == Some(-1) {
                    let x = self.reg(a);
                    self.push(MInst::new(Op::Not, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]);
                    return;
                }
                let (a, b) = self.prefer_load_second(a, b, size);
                let x = self.reg(a);
                let y = self.rmi_sized(b, size);
                self.alu_src(op, size, d, x, y);
            }
            AndNot => {
                let d = self.reg(r);
                if let Some(k) = self.imm32(b) {
                    let x = self.reg(a);
                    self.alu_ri(Alu::And, size, d, x, !k);
                    return;
                }
                let n = self.reg(b);
                let x = self.rm_sized(a, size);
                self.bmi3(vop::ANDN, size, d, n, x);
            }
            Shl | LShr | AShr | Rotl | Rotr => self.shift(r, o, a, b, ty, size, bits),
            SMin | SMax | UMin | UMax => {
                let d = self.reg(r);
                let signed = matches!(o, SMin | SMax);
                let (x, y) = (self.ext(a, signed), self.ext(b, signed));
                let other = self.other_extreme(o, a, b);
                self.min_max(o, size, d, x, y);
                if let Some((o, d)) = other {
                    self.cmov(extreme(o) as u8, size, d, y, x);
                }
            }
            SAddSat | SSubSat | UAddSat | USubSat => self.saturating(r, o, a, b, ty, size, bits),
            SMulHi | UMulHi => {
                let d = self.reg(r);
                let signed = o == SMulHi;
                if bits == 64 {
                    let lo = self.gpr();
                    let x = self.reg(a);
                    let y = self.rm(b);
                    self.mul_wide(signed, lo, d, x, y);
                    return;
                }
                let (x, y, p) = (self.gpr(), self.gpr(), self.gpr());
                if bits == 32 {
                    if signed {
                        self.sext_to(a, 8, x);
                        self.sext_to(b, 8, y);
                    } else {
                        let (s, t) = (self.reg(a), self.reg(b));
                        self.mov32(x, s);
                        self.mov32(y, t);
                    }
                } else {
                    let (s, t) = (self.ext(a, signed), self.ext(b, signed));
                    self.copy(x, s);
                    self.copy(y, t);
                }
                let n = if bits == 32 { 8 } else { 4 };
                self.push(MInst::new(Op::Imul, n), &[Opnd::tied(p, 3)], &[Opnd::reg(x), Opnd::mem_ok(y)]);
                self.shift_imm(Shift::Shr, n, d, p, bits as u8);
            }
            UDiv | SDiv | URem | SRem => self.div(r, o, a, b, size, bits),
            FAdd | FSub | FMul | FDiv | FMin | FMax | FCopysign => unreachable!(),
        }
    }
    fn min_max(&mut self, o: BinOp, size: u8, d: VReg, x: VReg, y: VReg) {
        self.push(MInst::new(Op::Cmp, size), &[], &[Opnd::reg(x), Opnd::reg(y)]);
        self.cmov(extreme(o) as u8, size, d, y, x);
    }
    fn other_extreme(&mut self, o: BinOp, a: Value, b: Value) -> Option<(BinOp, VReg)> {
        let f = self.f;
        let wanted = match o {
            BinOp::SMin => BinOp::SMax,
            BinOp::SMax => BinOp::SMin,
            BinOp::UMin => BinOp::UMax,
            _ => BinOp::UMin,
        };
        let insts = &f.blocks[self.cur].insts;
        let end = (self.root_pos as usize - 1).min(insts.len());
        let i = *insts[end.saturating_sub(SIBLINGS)..end].iter().rev().find(|&&i| matches!(f.insts[i].op, Inst::Bin(p, x, y) if p == wanted && ((x, y) == (a, b) || (y, x) == (a, b))))?;
        let r = f.insts[i].first;
        if !self.needed(r) || !self.can_sink(i) {
            return None;
        }
        self.mark_done(i);
        Some((wanted, self.reg(r)))
    }
    fn prefer_load_second(&self, a: Value, b: Value, size: u8) -> (Value, Value) {
        if self.iconst(b).is_none() && self.ty(a).bytes() == size as u32 && self.load_foldable(a) && !self.load_foldable(b) { (b, a) } else { (a, b) }
    }
    pub fn bmi3(&mut self, op: dream_x64::Vop, size: u8, d: VReg, a: VReg, b: Src) {
        if op == vop::ANDN && self.is_before_avx() {
            return self.without_bits(size, d, a, b);
        }
        let i = MInst { vop: op, ..MInst::new(Op::Bmi3, size) };
        match b {
            Src::R(b) => self.push(i, &[Opnd::reg(d)], &[Opnd::reg(a), Opnd::mem_ok(b)]),
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..i }, &[Opnd::reg(d)], &[Opnd::reg(a)], m),
            Src::I(_) => unreachable!(),
        }
    }
    pub fn mul_wide(&mut self, signed: bool, lo: VReg, hi: VReg, x: VReg, y: Src) {
        let flags = if matches!(y, Src::M(_)) { MInst::READS } else { 0 };
        if signed {
            let i = MInst { sub: Un1::Imul as u8, flags, ..MInst::new(Op::Mul1, 8) };
            self.push_rm(i, &[Opnd::fixed(lo, Reg::RAX), Opnd::fixed(hi, Reg::RDX)], &[Opnd::fixed(x, Reg::RAX)], y);
        } else if self.is_before_avx() {
            self.unsigned_product(lo, hi, x, y);
        } else {
            self.push_rm(MInst { flags, ..MInst::new(Op::Mulx, 8) }, &[Opnd::reg(lo), Opnd::reg(hi)], &[Opnd::fixed(x, Reg::RDX)], y);
        }
    }

    fn add(&mut self, r: Value, a: Value, b: Value, size: u8) {
        let d = self.reg(r);
        for (p, q) in [(a, b), (b, a)] {
            if let Some(v) = self.carried(q) {
                let x = self.reg(p);
                return self.add_carry(size, d, x, v, false);
            }
        }
        if let Some(k) = self.imm32(b) {
            if let Some(Inst::Bin(BinOp::Mul, x, m)) = self.def(a)
                && self.single(a)
                && !self.needed(a)
                && self.ty(a).bytes() >= 4
                && let Some(m @ (3 | 5 | 9)) = self.iconst(m)
            {
                let x = self.reg(x);
                self.lea(size, d, Am { base: Some(x), index: Some(x), scale: m as u8 - 1, disp: k, ..Am::NONE });
                return;
            }
            if let Some((x, s)) = self.shift_operand(a) {
                let x = self.reg(x);
                self.lea(size, d, Am { index: Some(x), scale: s, disp: k, ..Am::NONE });
                return;
            }
            if let Some(Inst::Bin(BinOp::Add, x, y)) = self.def(a)
                && self.single(a)
                && !self.needed(a)
                && self.ty(a).bytes() >= 4
                && self.iconst(y).is_none()
            {
                let (x, y) = (self.reg(x), self.reg(y));
                self.lea(size, d, Am { base: Some(x), index: Some(y), disp: k, ..Am::NONE });
                return;
            }
            let x = self.reg(a);
            self.add_imm(size, d, x, k);
            return;
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some((x, s)) = self.shift_operand(p) {
                let (x, q) = (self.reg(x), self.reg(q));
                self.lea(size, d, Am { base: Some(q), index: Some(x), scale: s, ..Am::NONE });
                return;
            }
            if let Some((x, m, s)) = self.scaled_operand(p) {
                let (t, x, q) = (self.gpr(), self.reg(x), self.reg(q));
                self.lea(size, t, Am { base: Some(x), index: Some(x), scale: m - 1, ..Am::NONE });
                self.lea(size, d, Am { base: Some(q), index: Some(t), scale: s, ..Am::NONE });
                return;
            }
        }
        for (p, q) in [(a, b), (b, a)] {
            if let Some(Inst::Bin(BinOp::Add, x, y)) = self.def(p)
                && self.single(p)
                && !self.needed(p)
                && self.ty(a).bytes() >= 4
                && !self.load_foldable(q)
                && let Some(k) = self.imm32(y)
            {
                let (x, q) = (self.reg(x), self.reg(q));
                self.lea(size, d, Am { base: Some(q), index: Some(x), disp: k, ..Am::NONE });
                return;
            }
        }
        let (a, b) = self.prefer_load_second(a, b, size);
        let x = self.reg(a);
        match self.rm_sized(b, size) {
            Src::M(m) => self.alu_src(Alu::Add, size, d, x, Src::M(m)),
            Src::R(y) => self.push(MInst::new(Op::Add, size), &[Opnd::reg(d)], &[Opnd::reg(x), Opnd::reg(y)]),
            Src::I(_) => unreachable!(),
        }
    }
    fn sub(&mut self, r: Value, a: Value, b: Value, size: u8) {
        let d = self.reg(r);
        if let Some(v) = self.carried(b) {
            let x = self.reg(a);
            return self.add_carry(size, d, x, v, true);
        }
        if let Some(k) = self.imm32(b)
            && k != i32::MIN
        {
            let x = self.reg(a);
            self.add_imm(size, d, x, -k);
            return;
        }
        if self.iconst(a) == Some(0) {
            let x = self.reg(b);
            self.push(MInst::new(Op::Neg, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]);
            return;
        }
        let x = self.reg(a);
        let y = self.rm_sized(b, size);
        self.alu_src(Alu::Sub, size, d, x, y);
    }
    fn mul(&mut self, r: Value, a: Value, b: Value, size: u8) {
        let d = self.reg(r);
        if let Some(k) = self.iconst(b) {
            let x = self.reg(a);
            if !self.mul_beside_power(r, a, size, d, x, k) {
                self.mul_const(size, d, x, k);
            }
            return;
        }
        let (a, b) = self.prefer_load_second(a, b, size);
        let x = self.reg(a);
        match self.rm_sized(b, size) {
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Imul, size) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x)], m),
            Src::R(y) => self.push(MInst::new(Op::Imul, size), &[Opnd::tied(d, 3)], &[Opnd::reg(x), Opnd::mem_ok(y)]),
            Src::I(_) => unreachable!(),
        }
    }
    fn mul_beside_power(&mut self, r: Value, a: Value, size: u8, d: VReg, x: VReg, k: i64) -> bool {
        let power = |k: i64| (k as u64).is_power_of_two() && k.trailing_zeros() < size as u32 * 8;
        let (below, above) = (k > 9 && power(k - 1), k > 5 && k < i64::MAX && power(k + 1));
        if !(below || above) || !self.feeds_next_round(r, a) {
            return false;
        }
        let t = self.gpr();
        self.shift_imm(Shift::Shl, size, t, x, (if below { k - 1 } else { k + 1 }).trailing_zeros() as u8);
        if below {
            self.lea(size, d, Am { base: Some(t), index: Some(x), ..Am::NONE });
        } else {
            self.alu_src(Alu::Sub, size, d, t, Src::R(x));
        }
        true
    }
    pub fn mul_const(&mut self, size: u8, d: VReg, x: VReg, k: i64) {
        let scaled = |m: i64| Am { base: Some(x), index: Some(x), scale: (m - 1) as u8, ..Am::NONE };
        match k {
            0 => {
                let z = self.int(0);
                self.copy(d, z);
            }
            1 => {
                if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
            }
            -1 => self.push(MInst::new(Op::Neg, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]),
            3 | 5 | 9 => self.lea(size, d, scaled(k)),
            _ if (k as u64).is_power_of_two() => {
                let n = k.trailing_zeros() as u8;
                if n >= size * 8 {
                    let z = self.int(0);
                    self.copy(d, z);
                } else {
                    self.shift_imm(Shift::Shl, size, d, x, n)
                }
            }
            _ => {
                for m in [3i64, 5, 9] {
                    if k % m == 0 && k / m > 0 && ((k / m) as u64).is_power_of_two() && k / m <= 1 << 30 {
                        let t = self.gpr();
                        self.lea(size, t, scaled(m));
                        self.shift_imm(Shift::Shl, size, d, t, (k / m).trailing_zeros() as u8);
                        return;
                    }
                }
                for m in [3i64, 5, 9] {
                    if k % m == 0 && matches!(k / m, 3 | 5 | 9) {
                        let t = self.gpr();
                        self.lea(size, t, scaled(m));
                        self.lea(size, d, Am { base: Some(t), index: Some(t), scale: (k / m - 1) as u8, ..Am::NONE });
                        return;
                    }
                }
                if let Ok(k) = i32::try_from(k) {
                    self.push(MInst { imm: k, ..MInst::new(Op::ImulImm, size) }, &[Opnd::reg(d)], &[Opnd::mem_ok(x)]);
                } else {
                    let c = self.int(k);
                    self.push(MInst::new(Op::Imul, size), &[Opnd::tied(d, 3)], &[Opnd::reg(x), Opnd::reg(c)]);
                }
            }
        }
    }

    fn masked_part(&mut self, d: VReg, v: Value, mask: i64) -> bool {
        let bytes = match mask {
            1..=0xff => 1,
            0x100..=0xffff => 2,
            0x1_0000..=0xffff_ffff => 4,
            _ => return false,
        };
        let Some((x, from)) = self.moved_down(v) else { return false };
        let ty = self.ty(x);
        let s = if let Some(m) = self.fold_part_of_load(x, from, bytes) {
            Src::M(m)
        } else if from == 8 && mask == 0xff {
            let x = self.reg(x);
            if self.is_before_avx() {
                let t = self.gpr();
                self.shift_imm(Shift::Shr, 4, t, x, 8);
                self.movzx(1, d, Src::R(t));
                return true;
            }
            self.push(MInst::new(Op::SecondByte, 4), &[Opnd::reg(d)], &[Opnd::reg(x)]);
            return true;
        } else if !self.single(x) && from as u32 + mask.ilog2() < ty.scalar_bits() {
            let (t, x) = (self.gpr(), self.reg(x));
            if self.is_before_avx() {
                self.shift_imm(Shift::Shr, ty.bytes() as u8, t, x, from as u8);
            } else {
                self.push(MInst { imm: from as i32, ..MInst::new(Op::Rorx, ty.bytes() as u8) }, &[Opnd::reg(t)], &[Opnd::reg(x)]);
            }
            Src::R(t)
        } else {
            return false;
        };
        if mask.count_ones() == 8 * bytes as u32 {
            self.movzx(bytes, d, s);
            return true;
        }
        let whole = match s {
            Src::R(r) => r,
            _ => {
                let t = self.gpr();
                self.movzx(bytes, t, s);
                t
            }
        };
        self.alu_ri(Alu::And, 4, d, whole, mask as i32);
        true
    }

    fn and(&mut self, r: Value, a: Value, b: Value, size: u8) {
        let d = self.reg(r);
        if let Some(k) = self.iconst(b) {
            let n = self.ty(a).bytes() as u8;
            if self.masked_part(d, a, k) {
                return;
            }
            match k {
                0xff if n > 1 => {
                    let s = if self.load_foldable(a) { Src::M(self.fold_load(a).unwrap()) } else { Src::R(self.reg(a)) };
                    return self.movzx(1, d, s);
                }
                0xffff if n > 2 => {
                    let s = if self.load_foldable(a) { Src::M(self.fold_load(a).unwrap()) } else { Src::R(self.reg(a)) };
                    return self.movzx(2, d, s);
                }
                0xffff_ffff if size == 8 => {
                    let s = if self.load_foldable(a) { Src::M(self.fold_load(a).unwrap()) } else { Src::R(self.reg(a)) };
                    return self.movzx(4, d, s);
                }
                _ => {}
            }
            let x = self.reg(a);
            if let Ok(i) = i32::try_from(k) {
                let size = if i >= 0 { 4 } else { size };
                self.alu_ri(Alu::And, size, d, x, i);
            } else if k > 0 && (k as u64 + 1).is_power_of_two() && !self.is_before_avx() {
                let n = self.int(k.count_ones() as i64);
                self.push(MInst { vop: vop::BZHI, ..MInst::new(Op::BmiShift, 8) }, &[Opnd::reg(d)], &[Opnd::reg(n), Opnd::mem_ok(x)]);
            } else {
                let c = self.int(k);
                self.alu_rr(Alu::And, size, d, x, c);
            }
            return;
        }
        if self.ty(a).bytes() >= 4 {
            for (p, q) in [(a, b), (b, a)] {
                if self.needed(q) || !self.single(q) {
                    continue;
                }
                match self.def(q) {
                    Some(Inst::Un(UnOp::Not, x)) => {
                        let n = self.reg(x);
                        let p = self.rm_sized(p, size);
                        return self.bmi3(vop::ANDN, size, d, n, p);
                    }
                    Some(Inst::Bin(BinOp::Xor, x, m)) if self.iconst(m) == Some(-1) => {
                        let n = self.reg(x);
                        let p = self.rm_sized(p, size);
                        return self.bmi3(vop::ANDN, size, d, n, p);
                    }
                    Some(Inst::Bin(BinOp::Add, x, m)) if x == p && self.iconst(m) == Some(-1) => return self.bls(1, size, d, p),
                    Some(Inst::Bin(BinOp::Sub, x, m)) if x == p && self.iconst(m) == Some(1) => return self.bls(1, size, d, p),
                    Some(Inst::Bin(BinOp::Sub, z, x)) if x == p && self.iconst(z) == Some(0) => return self.bls(3, size, d, p),
                    Some(Inst::Un(UnOp::Neg, x)) if x == p => return self.bls(3, size, d, p),
                    Some(Inst::Bin(BinOp::Add | BinOp::Sub, _, m)) if self.iconst(m).is_some_and(|m| matches!(m, 1 | -1)) && self.mask_width(q).is_some() => {
                        let n = self.mask_width(q).unwrap();
                        let most = size as i32 * 8 - 1;
                        let bounded = self.is_masked(n, most as i64);
                        let (n, p) = (self.reg(n), self.reg(p));
                        if self.is_before_avx() {
                            return self.below_bit(size, d, n, p);
                        }
                        let i = MInst { vop: vop::BZHI, ..MInst::new(Op::BmiShift, size) };
                        if bounded {
                            return self.push(i, &[Opnd::reg(d)], &[Opnd::reg(n), Opnd::mem_ok(p)]);
                        }
                        let t = self.gpr();
                        self.alu_ri(Alu::And, 4, t, n, most);
                        return self.push(i, &[Opnd::reg(d)], &[Opnd::reg(t), Opnd::mem_ok(p)]);
                    }
                    _ => {}
                }
            }
        }
        let (a, b) = self.prefer_load_second(a, b, size);
        let x = self.reg(a);
        let y = self.rm_sized(b, size);
        self.alu_src(Alu::And, size, d, x, y);
    }
    fn is_masked(&self, v: Value, most: i64) -> bool {
        match self.def(v) {
            Some(Inst::Bin(BinOp::And, _, m)) => self.iconst(m).is_some_and(|m| (0..=most).contains(&m)),
            Some(Inst::Cast(CastOp::Zext, _, x)) => self.ty(x) != Type::B1 && self.is_masked(x, most),
            Some(Inst::Bin(BinOp::LShr, x, k)) => {
                let bits = self.ty(x).scalar_bits() as i64;
                self.iconst(k).is_some_and(|k| (1..bits).contains(&k) && bits - k < 32 && (1i64 << (bits - k)) - 1 <= most)
            }
            _ => false,
        }
    }
    fn mask_width(&self, m: Value) -> Option<Value> {
        let s = match self.def(m)? {
            Inst::Bin(BinOp::Add, s, k) if self.iconst(k) == Some(-1) => s,
            Inst::Bin(BinOp::Sub, s, k) if self.iconst(k) == Some(1) => s,
            _ => return None,
        };
        self.single_bit(s)
    }
    fn bls(&mut self, kind: u8, size: u8, d: VReg, x: Value) {
        let x = self.reg(x);
        if self.is_before_avx() {
            return self.lowest_bit(kind, size, d, x);
        }
        self.push(MInst { sub: kind, ..MInst::new(Op::Bls, size) }, &[Opnd::reg(d)], &[Opnd::mem_ok(x)]);
    }

    fn masked_count(&mut self, b: Value, bits: u32) -> VReg {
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
        self.alu_ri(Alu::And, 4, t, n, bits as i32 - 1);
        t
    }
    fn shift(&mut self, r: Value, o: BinOp, a: Value, b: Value, ty: Type, size: u8, bits: u32) {
        let d = self.reg(r);
        let k = self.iconst(b).map(|k| k as u32 & (bits - 1));
        let rot = matches!(o, BinOp::Rotl | BinOp::Rotr);
        if rot {
            let sub = if o == BinOp::Rotl { Shift::Rol } else { Shift::Ror } as u8;
            let n = ty.bytes() as u8;
            let x = self.reg(a);
            if let Some(k) = k {
                let right = if o == BinOp::Rotl { (bits - k) % bits } else { k };
                if n >= 4 && !self.is_before_avx() {
                    self.push(MInst { imm: right as i32, ..MInst::new(Op::Rorx, n) }, &[Opnd::reg(d)], &[Opnd::reg(x)]);
                } else if right == 0 {
                    if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
                } else {
                    self.shift_imm(Shift::Ror, n, d, x, right as u8);
                }
                return;
            }
            let c = self.reg(b);
            self.push(MInst { sub, ..MInst::new(Op::ShiftCl, n) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x), Opnd::fixed(c, Reg::RCX).late()]);
            return;
        }
        if o == BinOp::LShr
            && let Some(from) = k.filter(|k| *k > 0 && matches!(bits - k, 8 | 16 | 32))
            && let Some(m) = self.fold_part_of_load(a, from as i64, ((bits - from) / 8) as u8)
        {
            return self.movzx(((bits - from) / 8) as u8, d, Src::M(m));
        }
        let x = match o {
            BinOp::Shl => self.reg(a),
            BinOp::LShr => self.ext(a, false),
            _ => self.ext(a, true),
        };
        let sub = match o {
            BinOp::Shl => Shift::Shl,
            BinOp::LShr => Shift::Shr,
            _ => Shift::Sar,
        };
        if let Some(k) = k {
            if k == 0 {
                if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
            } else {
                self.shift_imm(sub, size, d, x, k as u8);
            }
            return;
        }
        let n = self.masked_count(b, bits);
        if self.is_before_avx() {
            return self.shift_by(sub, size, d, x, n);
        }
        let op = match o {
            BinOp::Shl => vop::SHLX,
            BinOp::LShr => vop::SHRX,
            _ => vop::SARX,
        };
        self.push(MInst { vop: op, ..MInst::new(Op::BmiShift, size) }, &[Opnd::reg(d)], &[Opnd::reg(n), Opnd::mem_ok(x)]);
    }

    fn saturating(&mut self, r: Value, o: BinOp, a: Value, b: Value, ty: Type, size: u8, bits: u32) {
        use BinOp::*;
        let d = self.reg(r);
        let n = ty.bytes() as u8;
        if n < 4 {
            let signed = matches!(o, SAddSat | SSubSat);
            let (x, y) = (self.ext(a, signed), self.ext(b, signed));
            let t = self.gpr();
            match o {
                UAddSat => {
                    self.push(MInst::new(Op::Add, 4), &[Opnd::reg(t)], &[Opnd::reg(x), Opnd::reg(y)]);
                    let m = self.int((1 << bits) - 1);
                    self.min_max(UMin, 4, d, t, m);
                }
                USubSat => {
                    self.alu_rr(Alu::Sub, 4, t, x, y);
                    self.use_flags();
                    let z = self.int(0);
                    self.cmov(Cond::B as u8, 4, d, t, z);
                }
                _ => {
                    if o == SAddSat {
                        self.push(MInst::new(Op::Add, 4), &[Opnd::reg(t)], &[Opnd::reg(x), Opnd::reg(y)]);
                    } else {
                        self.alu_rr(Alu::Sub, 4, t, x, y);
                    }
                    let u = self.gpr();
                    let hi = self.int((1 << (bits - 1)) - 1);
                    self.min_max(SMin, 4, u, t, hi);
                    let lo = self.int((-(1i64 << (bits - 1))) as i32 as u32 as i64);
                    self.min_max(SMax, 4, d, u, lo);
                }
            }
            return;
        }
        let x = self.reg(a);
        let y = self.reg(b);
        let w = self.gpr();
        match o {
            UAddSat => {
                let m = self.int(if size == 8 { -1 } else { 0xffff_ffff });
                self.alu_rr(Alu::Add, size, w, x, y);
                self.use_flags();
                self.cmov(Cond::B as u8, size, d, w, m);
            }
            USubSat => {
                let z = self.int(0);
                self.alu_rr(Alu::Sub, size, w, x, y);
                self.use_flags();
                self.cmov(Cond::B as u8, size, d, w, z);
            }
            _ => {
                let (s, t, u) = (self.gpr(), self.gpr(), self.gpr());
                let op = if o == SAddSat { Alu::Add } else { Alu::Sub };
                if o == SAddSat {
                    self.push(MInst::new(Op::Add, size), &[Opnd::reg(s)], &[Opnd::reg(x), Opnd::reg(y)]);
                } else {
                    self.alu_rr(op, size, s, x, y);
                }
                self.shift_imm(Shift::Sar, size, t, s, bits as u8 - 1);
                if size == 8 {
                    let m = self.int(i64::MIN);
                    self.alu_rr(Alu::Xor, 8, u, t, m);
                } else {
                    self.alu_ri(Alu::Xor, 4, u, t, i32::MIN);
                }
                self.alu_rr(op, size, w, x, y);
                self.use_flags();
                self.cmov(Cond::O as u8, size, d, w, u);
            }
        }
    }

    fn div(&mut self, r: Value, o: BinOp, a: Value, b: Value, size: u8, bits: u32) {
        let d = self.reg(r);
        let signed = matches!(o, BinOp::SDiv | BinOp::SRem);
        let rem = matches!(o, BinOp::URem | BinOp::SRem);
        let x = self.ext(a, signed);
        if let Some(k) = self.iconst(b) {
            let k = if signed || bits == 64 { k } else { k & ((1i64 << bits) - 1) };
            if k != 0 {
                return self.div_const(d, x, k, size, signed, rem);
            }
        }
        let y = self.ext(b, signed);
        let other = self.gpr();
        let (q, m) = if rem { (other, d) } else { (d, other) };
        let i = MInst { sub: if signed { Un1::Idiv } else { Un1::Div } as u8, ..MInst::new(Op::Div1, size) };
        self.push(i, &[Opnd::fixed(q, Reg::RAX), Opnd::fixed(m, Reg::RDX).early()], &[Opnd::fixed(x, Reg::RAX), Opnd::mem_ok(y)]);
    }

    fn div_const(&mut self, d: VReg, x: VReg, k: i64, size: u8, signed: bool, rem: bool) {
        let bits = size as u32 * 8;
        let ku = k as u64;
        if !signed && ku.is_power_of_two() {
            let n = ku.trailing_zeros();
            if !rem {
                if n == 0 {
                    if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
                } else {
                    self.shift_imm(Shift::Shr, size, d, x, n as u8);
                }
            } else if n == 0 {
                let z = self.int(0);
                self.copy(d, z);
            } else if n <= 31 {
                self.alu_ri(Alu::And, 4, d, x, ((1i64 << n) - 1) as i32);
            } else if self.is_before_avx() {
                let mask = self.int(((1u64 << n) - 1) as i64);
                self.alu_rr(Alu::And, 8, d, x, mask);
            } else {
                let n = self.int(n as i64);
                self.push(MInst { vop: vop::BZHI, ..MInst::new(Op::BmiShift, 8) }, &[Opnd::reg(d)], &[Opnd::reg(n), Opnd::mem_ok(x)]);
            }
            return;
        }
        if signed && (k == 1 || k == -1) {
            if rem {
                let z = self.int(0);
                self.copy(d, z);
            } else if k == 1 {
                if size == 4 { self.mov32(d, x) } else { self.copy(d, x) }
            } else {
                self.push(MInst::new(Op::Neg, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]);
            }
            return;
        }
        let q = if rem { self.gpr() } else { d };
        if signed && k.unsigned_abs().is_power_of_two() {
            let n = k.unsigned_abs().trailing_zeros();
            let (s, t, u) = (self.gpr(), self.gpr(), self.gpr());
            let s = if n > 1 {
                self.shift_imm(Shift::Sar, size, s, x, bits as u8 - 1);
                s
            } else {
                x
            };
            self.shift_imm(Shift::Shr, size, t, s, (bits - n) as u8);
            self.push(MInst::new(Op::Add, size), &[Opnd::reg(u)], &[Opnd::reg(x), Opnd::reg(t)]);
            if rem {
                let v = self.gpr();
                if n < 32 {
                    self.alu_ri(Alu::And, size, v, u, (-1i64 << n) as i32);
                } else {
                    let m = self.int(-1i64 << n);
                    self.alu_rr(Alu::And, size, v, u, m);
                }
                self.alu_rr(Alu::Sub, size, d, x, v);
            } else if k > 0 {
                self.shift_imm(Shift::Sar, size, d, u, n as u8);
            } else {
                let v = self.gpr();
                self.shift_imm(Shift::Sar, size, v, u, n as u8);
                self.push(MInst::new(Op::Neg, size), &[Opnd::tied(d, 1)], &[Opnd::reg(v)]);
            }
            return;
        }
        if signed {
            let (m, s) = magic::signed(bits, k);
            let h = self.gpr();
            if bits == 32 {
                let (w, p) = (self.gpr(), self.gpr());
                self.movsx(4, 8, w, Src::R(x));
                self.push(MInst { imm: m as i32, ..MInst::new(Op::ImulImm, 8) }, &[Opnd::reg(p)], &[Opnd::reg(w)]);
                self.shift_imm(Shift::Shr, 8, h, p, 32);
            } else {
                let lo = self.gpr();
                let c = self.int(m);
                self.mul_wide(true, lo, h, x, Src::R(c));
            }
            let mut h = h;
            if k > 0 && m < 0 {
                let t = self.gpr();
                self.push(MInst::new(Op::Add, size), &[Opnd::reg(t)], &[Opnd::reg(h), Opnd::reg(x)]);
                h = t;
            } else if k < 0 && m > 0 {
                let t = self.gpr();
                self.alu_rr(Alu::Sub, size, t, h, x);
                h = t;
            }
            let sign = self.gpr();
            self.shift_imm(Shift::Shr, size, sign, h, bits as u8 - 1);
            let t = if s > 0 {
                let t = self.gpr();
                self.shift_imm(Shift::Sar, size, t, h, s as u8);
                t
            } else {
                h
            };
            self.push(MInst::new(Op::Add, size), &[Opnd::reg(q)], &[Opnd::reg(t), Opnd::reg(sign)]);
        } else if ku > 1 << (bits - 1) {
            let (z, c) = (self.cleared(), self.int(k));
            self.push(MInst::new(Op::Cmp, size), &[], &[Opnd::reg(x), Opnd::reg(c)]);
            self.setcc_in(Cond::Ae as u8, q, z);
        } else if bits == 32 {
            let m = magic::unsigned(32, ku);
            if !m.add && m.pre == 0 && m.mul <= i32::MAX as u64 {
                let (w, p) = (self.gpr(), self.gpr());
                self.mov32(w, x);
                self.push(MInst { imm: m.mul as i32, ..MInst::new(Op::ImulImm, 8) }, &[Opnd::reg(p)], &[Opnd::reg(w)]);
                self.shift_imm(Shift::Shr, 8, q, p, 32 + m.post as u8);
            } else {
                let (w, lo) = (self.gpr(), self.gpr());
                self.mov32(w, x);
                let c = self.int((1u128 << 64).div_ceil(ku as u128) as i64);
                self.mul_wide(false, lo, q, w, Src::R(c));
            }
        } else {
            let m = magic::unsigned(64, ku);
            let y = if m.pre > 0 {
                let t = self.gpr();
                self.shift_imm(Shift::Shr, 8, t, x, m.pre as u8);
                t
            } else {
                x
            };
            let c = self.int(m.mul as i64);
            let lo = self.gpr();
            let direct = !m.add && m.post == 0;
            let h = if direct { q } else { self.gpr() };
            self.mul_wide(false, lo, h, y, Src::R(c));
            if m.add {
                let (t, u, v) = (self.gpr(), self.gpr(), self.gpr());
                self.alu_rr(Alu::Sub, 8, t, x, h);
                self.shift_imm(Shift::Shr, 8, u, t, 1);
                self.push(MInst::new(Op::Add, 8), &[Opnd::reg(v)], &[Opnd::reg(u), Opnd::reg(h)]);
                self.shift_imm(Shift::Shr, 8, q, v, m.post as u8 - 1);
            } else if !direct {
                self.shift_imm(Shift::Shr, 8, q, h, m.post as u8);
            }
        }
        if rem {
            let t = self.gpr();
            self.mul_const(size, t, q, k);
            self.alu_rr(Alu::Sub, size, d, x, t);
        }
    }

    pub fn un(&mut self, r: Value, o: UnOp, a: Value) {
        if o == UnOp::Not && self.ordered(r) {
            return;
        }
        let ty = self.ty(a);
        let d = self.reg(r);
        let size = alu_size(ty);
        let bits = ty.scalar_bits();
        if ty == Type::B1 {
            let x = self.reg(a);
            match o {
                UnOp::Not | UnOp::Clz | UnOp::Ctz => self.alu_ri(Alu::Xor, 4, d, x, 1),
                _ => self.copy(d, x),
            }
            return;
        }
        match o {
            UnOp::Neg | UnOp::Not => {
                let x = self.reg(a);
                self.push(MInst::new(if o == UnOp::Neg { Op::Neg } else { Op::Not }, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]);
            }
            UnOp::Abs => {
                let x = self.ext(a, true);
                let t = self.gpr();
                self.push(MInst { flags: MInst::FLAGS_USED, ..MInst::new(Op::Neg, size) }, &[Opnd::tied(t, 1)], &[Opnd::reg(x)]);
                self.cmov(Cond::S as u8, size, d, t, x);
            }
            UnOp::Clz | UnOp::Ctz if self.is_before_avx() => {
                if bits >= 32 {
                    let never_zero = self.is_never_zero(a);
                    let x = self.rm(a);
                    return self.search(o, size, d, x, never_zero);
                }
                let t = self.gpr();
                if o == UnOp::Ctz {
                    let x = self.reg(a);
                    self.alu_ri(Alu::Or, 4, t, x, 1 << bits);
                    return self.search(o, 4, d, Src::R(t), true);
                }
                let x = self.ext(a, false);
                self.search(o, 4, t, Src::R(x), false);
                self.add_imm(4, d, t, bits as i32 - 32);
            }
            UnOp::Popcnt | UnOp::Clz | UnOp::Ctz => {
                let op = match o {
                    UnOp::Popcnt => Op::Popcnt,
                    UnOp::Clz => Op::Lzcnt,
                    _ => Op::Tzcnt,
                };
                if bits >= 32 {
                    let x = self.rm(a);
                    self.unary_rm(op, size, d, x);
                    return;
                }
                if o == UnOp::Ctz {
                    let x = self.reg(a);
                    let t = self.gpr();
                    self.alu_ri(Alu::Or, 4, t, x, 1 << bits);
                    self.unary_rm(op, 4, d, Src::R(t));
                    return;
                }
                let x = self.ext(a, false);
                if o == UnOp::Popcnt {
                    self.unary_rm(op, 4, d, Src::R(x));
                } else {
                    let t = self.gpr();
                    self.unary_rm(op, 4, t, Src::R(x));
                    self.add_imm(4, d, t, bits as i32 - 32);
                }
            }
            UnOp::Bswap => {
                let x = self.reg(a);
                match bits {
                    8 => self.copy(d, x),
                    16 => self.shift_imm(Shift::Rol, 2, d, x, 8),
                    _ => self.push(MInst::new(Op::Bswap, size), &[Opnd::tied(d, 1)], &[Opnd::reg(x)]),
                }
            }
            UnOp::Bitrev => {
                let x = self.reg(a);
                self.bitrev(d, x, size, bits);
            }
            _ => unreachable!(),
        }
    }
    fn unary_rm(&mut self, op: Op, size: u8, d: VReg, x: Src) {
        match x {
            Src::R(x) => self.push(MInst::new(op, size), &[Opnd::reg(d)], &[Opnd::mem_ok(x)]),
            Src::M(m) => self.push_mem(MInst { flags: MInst::READS, ..MInst::new(op, size) }, &[Opnd::reg(d)], &[], m),
            Src::I(_) => unreachable!(),
        }
    }
    fn bitrev(&mut self, d: VReg, x: VReg, size: u8, bits: u32) {
        let mut v = self.gpr();
        self.push(MInst::new(Op::Bswap, size), &[Opnd::tied(v, 1)], &[Opnd::reg(x)]);
        for (n, m) in [(4u8, 0x0f0f_0f0f_0f0f_0f0fu64), (2, 0x3333_3333_3333_3333), (1, 0x5555_5555_5555_5555)] {
            let m = if size == 4 { m as u32 as i32 as i64 } else { m as i64 };
            let (hi, h, l, lo, o) = (self.gpr(), self.gpr(), self.gpr(), self.gpr(), self.gpr());
            self.shift_imm(Shift::Shr, size, hi, v, n);
            let k = self.int(if size == 4 { m as u32 as i64 } else { m });
            self.alu_rr(Alu::And, size, h, hi, k);
            self.alu_rr(Alu::And, size, l, v, k);
            self.shift_imm(Shift::Shl, size, lo, l, n);
            self.alu_rr(Alu::Or, size, o, lo, h);
            v = o;
        }
        if bits < 32 {
            self.shift_imm(Shift::Shr, 4, d, v, 32 - bits as u8);
        } else {
            self.copy(d, v);
        }
    }

    fn cast(&mut self, r: Value, o: CastOp, to: Type, a: Value) {
        let from = self.ty(a);
        match o {
            CastOp::Zext => {
                let d = self.reg(r);
                if self.compares_scalars(a) {
                    return self.zero_or_one(a, d);
                }
                if self.upper_zero(a) && !self.load_foldable(a) {
                    let x = self.reg(a);
                    self.as_one(d, x);
                    return;
                }
                let x = self.rm(a);
                self.movzx(from.bytes() as u8, d, x);
            }
            CastOp::Sext => {
                let d = self.reg(r);
                self.sext_to(a, alu_size(to), d);
            }
            CastOp::Trunc | CastOp::Exact => {
                let d = self.reg(r);
                if to == Type::B1 {
                    let x = self.reg(a);
                    self.alu_ri(Alu::And, 4, d, x, 1);
                } else if self.load_foldable(a) {
                    let m = self.fold_load(a).unwrap();
                    let n = to.bytes() as u8;
                    let op = if n < 4 { Op::Movzx } else { Op::Load };
                    self.push_mem(MInst { flags: MInst::READS, ..MInst::new(op, n) }, &[Opnd::reg(d)], &[], m);
                } else if let Some(m) = self.moved_down(a).and_then(|(x, from)| self.fold_part_of_load(x, from, to.bytes() as u8)) {
                    self.movzx(to.bytes() as u8, d, Src::M(m));
                } else {
                    let x = self.reg(a);
                    self.as_one(d, x);
                }
            }
            CastOp::PtrToInt | CastOp::IntToPtr => {
                let d = self.reg(r);
                let x = self.reg(a);
                self.as_one(d, x);
            }
            _ => self.float_cast(r, o, to, a),
        }
    }

    fn checked(&mut self, o: CkOp, a: Value, b: Value, d: VReg) -> u8 {
        let ty = self.ty(a);
        let n = ty.bytes() as u8;
        let commutes = matches!(o, CkOp::SAdd | CkOp::UAdd | CkOp::SMul | CkOp::UMul);
        let (a, b) = if commutes && self.iconst(a).is_some() { (b, a) } else { (a, b) };
        let most = u64::MAX >> (64 - ty.bytes() * 8);
        match o {
            CkOp::SAdd | CkOp::UAdd | CkOp::SSub | CkOp::USub => {
                let op = if matches!(o, CkOp::SAdd | CkOp::UAdd) { Alu::Add } else { Alu::Sub };
                let (a, b) = if op == Alu::Add { self.prefer_load_second(a, b, n) } else { (a, b) };
                let x = self.reg(a);
                let y = match self.rmi_sized(b, n) {
                    Src::I(k) if n == 2 && k as i8 as i32 != k => Src::R(self.reg(b)),
                    y => y,
                };
                self.alu_src(op, n, d, x, y);
                self.use_flags();
                if matches!(o, CkOp::SAdd | CkOp::SSub) { Cond::O as u8 } else { Cond::B as u8 }
            }
            CkOp::SMul if n >= 2 => {
                if let Some(k) = self.imm32(b) {
                    let x = self.rm(a);
                    match x {
                        Src::R(x) => self.push(MInst { imm: k, ..MInst::new(Op::ImulImm, n) }, &[Opnd::reg(d)], &[Opnd::mem_ok(x)]),
                        x => self.imul_imm(n, d, x, k),
                    }
                } else {
                    let (a, b) = self.prefer_load_second(a, b, n);
                    let x = self.reg(a);
                    match self.rm(b) {
                        Src::R(y) => self.push(MInst::new(Op::Imul, n), &[Opnd::tied(d, 3)], &[Opnd::reg(x), Opnd::mem_ok(y)]),
                        y => self.push_rm(MInst { flags: MInst::READS, ..MInst::new(Op::Imul, n) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x)], y),
                    }
                }
                self.use_flags();
                Cond::O as u8
            }
            CkOp::SMul => {
                let (x, y) = (self.ext(a, true), self.ext(b, true));
                self.push(MInst::new(Op::Imul, 4), &[Opnd::tied(d, 3)], &[Opnd::reg(x), Opnd::reg(y)]);
                let t = self.gpr();
                self.movsx(1, 4, t, Src::R(d));
                self.push(MInst::new(Op::Cmp, 4), &[], &[Opnd::reg(t), Opnd::reg(d)]);
                Cond::Ne as u8
            }
            CkOp::UMul if self.iconst(b).is_some_and(|k| k as u64 & most >= 2) => {
                let k = self.iconst(b).unwrap() as u64 & most;
                let (x, wide) = if n >= 4 { (self.reg(a), n) } else { (self.ext(a, false), 4) };
                self.mul_const(wide, d, x, k as i64);
                if n == 8 && k.is_power_of_two() {
                    let lost = self.gpr();
                    self.shift_imm(Shift::Shr, 8, lost, x, 64 - k.trailing_zeros() as u8);
                    self.cmp_imm(lost, 8, 0);
                    return Cond::Ne as u8;
                }
                self.cmp_imm(x, wide, (most / k) as i64);
                Cond::A as u8
            }
            CkOp::UMul if n >= 4 => {
                let x = self.reg(a);
                let y = self.rm(b);
                let hi = self.gpr();
                let flags = if matches!(y, Src::M(_)) { MInst::READS } else { 0 };
                let i = MInst { sub: Un1::Mul as u8, flags, ..MInst::new(Op::Mul1, n) };
                self.push_rm(i, &[Opnd::fixed(d, Reg::RAX), Opnd::fixed(hi, Reg::RDX)], &[Opnd::fixed(x, Reg::RAX)], y);
                self.use_flags();
                Cond::O as u8
            }
            CkOp::UMul => {
                let (x, y) = (self.ext(a, false), self.ext(b, false));
                self.push(MInst::new(Op::Imul, 4), &[Opnd::tied(d, 3)], &[Opnd::reg(x), Opnd::reg(y)]);
                let max = (1i32 << (n * 8)) - 1;
                self.push(MInst { imm: max, flags: MInst::HAS_IMM, ..MInst::new(Op::CmpImm, 4) }, &[], &[Opnd::reg(d)]);
                Cond::A as u8
            }
        }
    }
    fn ovf(&mut self, o: CkOp, a: Value, b: Value, first: Value) -> u8 {
        if !self.needed(first)
            && matches!(o, CkOp::USub | CkOp::SSub)
        {
            let x = self.reg(a);
            let n = self.ty(a).bytes() as u8;
            let y = self.reg(b);
            self.push(MInst::new(Op::Cmp, n), &[], &[Opnd::reg(x), Opnd::mem_ok(y)]);
            return if o == CkOp::USub { Cond::B as u8 } else { Cond::O as u8 };
        }
        let d = if self.needed(first) { self.reg(first) } else { self.gpr() };
        self.checked(o, a, b, d)
    }

    fn privileged(&mut self, op: PrivilegedOp, n: u32, args: [Value; 2], r: Value) {
        let mut uses = vec![];
        for (v, p) in args.into_iter().zip(dream_x64::abi::MACHINE_ARGS).take(op.takes()) {
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, p));
        }
        let d = self.reg(r);
        let i = MInst { flags: MInst::EFFECT | MInst::READS | MInst::WRITES, sub: op as u8, imm: n as i32, ..MInst::new(Op::Privileged, 8) };
        self.push(i, &[Opnd::fixed(d, Reg::RAX)], &uses);
    }
    fn syscall(&mut self, r: Value, l: dream_base::List<Value>) {
        const ARGS: [Reg; 8] = [Reg::RAX, Reg::RDI, Reg::RSI, Reg::RDX, Reg::R10, Reg::R8, Reg::R9, Reg::RCX];
        let vals = &self.f.vals[l];
        let taken = self.iconst(vals[0]).and_then(|n| self.cx.target.arguments_of_system_call(n)).unwrap_or(ARGS.len());
        let mut uses = vec![];
        for (&v, &p) in vals.iter().zip(&ARGS).take(1 + taken) {
            let x = self.reg(v);
            uses.push(Opnd::fixed(x, p));
        }
        let d = self.reg(r);
        self.push(MInst { flags: MInst::EFFECT | MInst::READS | MInst::WRITES, imm: (self.cx.target.os == Os::FreeBsd) as i32 + (vals.len() == ARGS.len()) as i32, ..MInst::new(Op::Syscall, 8) }, &[Opnd::fixed(d, Reg::RAX)], &uses);
    }
}


