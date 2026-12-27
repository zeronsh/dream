use super::address::{load_form, store_form};
use super::compare::Cnd;
use super::{*, MInst};
use crate::isel::Am;
use crate::mir::*;
use dream_a64::Encode;
use dream_a64::op::*;
use dream_cpu::Feature;
use dream_ir::*;

pub const INLINE_COPY: i64 = 256;
pub const INLINE_MOVE: i64 = 256;
pub const INLINE_EQ: i64 = 64;
pub const LINE: u32 = 64;
pub const MANY_LINES: u32 = 1 << 15;
const WHOLE: u32 = 16;
pub const EXCHANGES: [(Rmw, Option<Alu>); 5] = [(LDADD, Some(ADD)), (LDCLR, Some(BIC)), (LDSET, Some(ORR)), (LDEOR, Some(EOR)), (SWP, None)];
pub const COMPARES: u8 = EXCHANGES.len() as u8;

fn chunks(n: u32) -> Vec<(u32, u32)> {
    if n == 0 {
        return vec![];
    }
    let size = 1 << n.min(WHOLE).ilog2();
    (0..n.div_ceil(size)).map(|k| ((k * size).min(n - size), size)).collect()
}
fn sides(o: Order) -> (bool, bool) {
    match o {
        Order::Relaxed => (false, false),
        Order::Acquire => (true, false),
        Order::Release => (false, true),
        Order::AcqRel | Order::SeqCst => (true, true),
    }
}

impl Isel<'_, A64> {
    fn near_enough(&mut self, p: Value, n: u32, widest: u32) -> Am {
        let at_once = n.is_power_of_two() && n <= widest;
        let am = self.amode(p, 0, if at_once { n.ilog2() } else { super::address::NO_INDEX });
        let size = 1i32 << n.min(WHOLE).ilog2();
        if am.index.is_some() || am.sym != MSym::None || am.disp & (size - 1) == 0 && am.disp >= -256 && (am.disp as i64) < 4096 - 256 {
            return am;
        }
        let (b, off) = self.base_and_offset(am);
        let t = self.gpr();
        self.add_imm(8, t, b, off);
        Am::base(t, 0)
    }
    fn load_chunk(&mut self, am: Am, size: u32, vec: bool) -> VReg {
        let t = if vec { self.vec(size.max(8) as u8) } else { self.gpr() };
        self.load_as(load_form(vec, size), t, am, MInst::READS);
        t
    }
    fn store_chunk(&mut self, v: VReg, am: Am, size: u32) {
        let vec = self.out.class(v) == Class::Vec;
        self.store_as(store_form(vec, size), v, am, MInst::WRITES);
    }
    pub fn mem_copy(&mut self, d: Value, s: Value, n: Value) {
        if self.is_long(n) {
            let uses = [d, s, n].map(|v| Opnd::reg(self.reg(v)));
            let defs = [self.vec(16), self.vec(16), self.vec(16), self.gpr()].map(|v| Opnd::reg(v).early());
            return self.push(MInst { flags: EVERYTHING, ..MInst::new(Op::CopyLines, 8) }, &defs, &uses);
        }
        self.copy_chunks(d, s, n, 2);
    }
    pub fn mem_move(&mut self, d: Value, s: Value, n: Value) {
        self.copy_chunks(d, s, n, usize::MAX);
    }
    fn is_long(&self, n: Value) -> bool {
        self.iconst(n).is_none_or(|k| !(0..=INLINE_COPY).contains(&k))
    }
    fn copy_chunks(&mut self, d: Value, s: Value, n: Value, at_once: usize) {
        let n = self.iconst(n).filter(|k| (0..=INLINE_COPY).contains(k)).expect("a copy of unknown length must be expanded") as u32;
        if n == 0 {
            return;
        }
        let (to, from) = (self.near_enough(d, n, WHOLE), self.near_enough(s, n, WHOLE));
        for group in chunks(n).chunks(at_once) {
            let held: Vec<VReg> = group.iter().map(|&(at, size)| self.load_chunk(from.offset(at as i32), size, size == WHOLE)).collect();
            for (&(at, size), v) in group.iter().zip(held) {
                self.store_chunk(v, to.offset(at as i32), size);
            }
        }
    }
    fn sixteen_of(&mut self, b: Value) -> VReg {
        if let Some(c) = self.iconst(b) {
            return self.rodata(&[c as u8; 16]);
        }
        let x = self.reg(b);
        let v = self.vec(16);
        self.put(Kind::VBroadcastGpr, word(|e| e.dup(Arr::B16, V, O)), v, &[x]);
        v
    }
    pub fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        if self.is_long(n) {
            let v = self.sixteen_of(b);
            let uses = [v, self.reg(d), self.reg(n)].map(Opnd::reg);
            let whole_lines = self.iconst(b).is_some_and(|c| c as u8 == 0) && self.iconst(n).is_none_or(|k| k >= MANY_LINES as i64);
            return self.push(MInst { imm: whole_lines as i32, flags: EVERYTHING, ..MInst::new(Op::FillLines, 8) }, &[], &uses);
        }
        let n = self.iconst(n).unwrap() as u32;
        if n == 0 {
            return;
        }
        let to = self.near_enough(d, n, WHOLE);
        let v = if n < WHOLE && self.iconst(b).is_some_and(|c| c as u8 == 0) { self.int(0) } else { self.sixteen_of(b) };
        for (at, size) in chunks(n) {
            self.store_chunk(v, to.offset(at as i32), size);
        }
    }
    pub fn mem_eq(&mut self, a: Value, b: Value, n: Value) -> Cnd {
        let n = self.iconst(n).filter(|k| (0..=INLINE_EQ).contains(k)).expect("a comparison of unknown length must be expanded") as u32;
        if n == 0 {
            return Cnd::Known(true);
        }
        let (p, q) = (self.near_enough(a, n, 8), self.near_enough(b, n, 8));
        if n <= 16 {
            let size = 1 << n.min(8).ilog2();
            let w = if size == 8 { Width::X } else { Width::W };
            let count = n.div_ceil(size);
            let pairs: Vec<(VReg, VReg)> = (0..count)
                .map(|k| {
                    let at = (k * size).min(n - size) as i32;
                    (self.load_chunk(p.offset(at), size, false), self.load_chunk(q.offset(at), size, false))
                })
                .collect();
            for (k, &(x, y)) in pairs.iter().enumerate() {
                if k == 0 {
                    self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, y]);
                } else {
                    let i = MInst { disp: NO_RESULT, flags: SETS | TESTS, ..plain(Kind::Alu, word(|e| e.ccmp(CCMP, w, O, O, 0, Cond::Eq))) };
                    self.push(i, &[], &[Opnd::reg(x), Opnd::reg(y)]);
                }
            }
            return Cnd::Is(Cond::Eq);
        }
        let mut all = None;
        for (at, size) in chunks(n) {
            let (x, y) = (self.load_chunk(p.offset(at as i32), size, true), self.load_chunk(q.offset(at as i32), size, true));
            let t = self.vec(16);
            self.put(Kind::VLogic, word(|e| e.v3(EOR_V, Arr::B16, V, V, V)), t, &[x, y]);
            all = Some(match all {
                None => t,
                Some(before) => {
                    let u = self.vec(16);
                    self.put(Kind::VLogic, word(|e| e.v3(ORR_V, Arr::B16, V, V, V)), u, &[before, t]);
                    u
                }
            });
        }
        let (m, g) = (self.vec(16), self.gpr());
        let all = all.unwrap();
        self.put(Kind::VMinMax, word(|e| e.v3(UMAXP, Arr::S4, V, V, V)), m, &[all, all]);
        self.put(Kind::VToGpr, word(|e| e.fmov(Width::X, O, V)), g, &[m]);
        Cnd::Zero { size: 8, reg: g, not: false }
    }
    pub fn mem_cmp(&mut self, r: Value, a: Value, b: Value, n: Value) {
        let d = self.reg(r);
        let n = self.iconst(n).filter(|k| matches!(k, 0 | 1 | 2 | 4 | 8)).expect("a comparison of this length must be expanded") as u32;
        if n == 0 {
            let z = self.int(0);
            return self.copy(d, z);
        }
        let (p, q) = (self.amode(a, 0, n.ilog2()), self.amode(b, 0, n.ilog2()));
        let (mut x, mut y) = (self.load_chunk(p, n, false), self.load_chunk(q, n, false));
        let w = if n == 8 { Width::X } else { Width::W };
        if n > 1 {
            for v in [&mut x, &mut y] {
                let t = self.gpr();
                self.put(Kind::Bswap, word(|e| if n == 2 { e.alu2(REV16, w, O, O) } else { e.rev(w, O, O) }), t, &[*v]);
                *v = t;
            }
        }
        if n <= 2 {
            return self.put(Kind::Alu, word(|e| e.alu(SUB, w, O, O, O)), d, &[x, y]);
        }
        let more = self.gpr();
        self.test(Kind::Alu, word(|e| e.alu(SUBS, w, O, O, O)), &[x, y]);
        self.push(MInst { flags: TESTS, ..plain(Kind::Setcc, word(|e| e.cset(O, Cond::Hi))) }, &[Opnd::reg(more)], &[]);
        self.push(MInst { flags: TESTS, ..plain(Kind::Cmov, word(|e| e.sel(CSINV, Width::W, O, O, R::ZR, Cond::Hs))) }, &[Opnd::reg(d)], &[Opnd::reg(more)]);
    }

    pub fn fence(&mut self, o: Order) {
        let b = match o {
            Order::Relaxed => return,
            Order::Acquire => DMB_ISHLD,
            _ => DMB_ISH,
        };
        self.barrier(b);
    }
    pub fn barrier(&mut self, b: Barrier) {
        self.push(MInst { flags: EVERYTHING, ..plain(Kind::Xchg, Code(b.0)) }, &[], &[]);
    }
    fn at_address(&mut self, code: Code, layout: i32, defs: &[Opnd], uses: &[Opnd]) {
        self.push(MInst { disp: layout, flags: EVERYTHING, ..plain(Kind::Xchg, code) }, defs, uses);
    }
    fn exclusive(&mut self, sub: u8, ty: Type, o: Order, d: VReg, uses: &[Opnd]) {
        let (acquire, release) = sides(o);
        self.push(MInst { sub, imm: acquire as i32 | (release as i32) << 1, flags: EVERYTHING, ..MInst::new(Op::Exclusive, ty.bytes() as u8) }, &[Opnd::reg(d).early()], uses);
    }
    pub fn atomic_load(&mut self, r: Value, ty: Type, p: Value, o: Order) {
        let form = load_form(!ty.is_gpr(), ty.bytes());
        let log2 = form.log2();
        let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else if ty.is_gpr() { self.gpr() } else { self.vec(16) };
        if ty.bytes() > 8 || o == Order::Relaxed {
            let am = self.amode(p, 0, log2);
            self.load_as(form, d, am, EVERYTHING);
            if o != Order::Relaxed {
                self.barrier(DMB_ISH);
            }
            return;
        }
        let b = self.exact(p);
        let ordered = self.cx.cpu.features.has(Feature::Rcpc);
        let code = word(|e| e.sync(if o == Order::SeqCst || !ordered { LDAR } else { LDAPR }, log2, O, O));
        if ty.is_gpr() {
            return self.at_address(code, AT_ADDRESS, &[Opnd::reg(d)], &[Opnd::reg(b)]);
        }
        let t = self.gpr();
        self.at_address(code, AT_ADDRESS, &[Opnd::reg(t)], &[Opnd::reg(b)]);
        self.put(Kind::GprToV, word(|e| e.fmov(Width::X, V, O)), d, &[t]);
    }
    pub fn atomic_store(&mut self, v: Value, p: Value, o: Order) {
        let ty = self.ty(v);
        let mut x = self.reg(v);
        if ty.bytes() > 8 || o == Order::Relaxed {
            if o != Order::Relaxed {
                self.barrier(DMB_ISH);
            }
            let form = store_form(!ty.is_gpr(), ty.bytes());
            let am = self.amode(p, 0, form.log2());
            self.store_as(form, x, am, EVERYTHING);
            if o == Order::SeqCst {
                self.barrier(DMB_ISH);
            }
            return;
        }
        if !ty.is_gpr() {
            let t = self.gpr();
            self.put(Kind::VToGpr, word(|e| e.fmov(Width::X, O, V)), t, &[x]);
            x = t;
        }
        let b = self.exact(p);
        let x = self.or_zero(x);
        self.at_address(word(|e| e.sync(STLR, ty.bytes().ilog2(), O, O)), AT_ADDRESS, &[], &[x, Opnd::reg(b)]);
    }
    pub fn atomic_rmw(&mut self, r: Value, o: RmwOp, p: Value, v: Value, order: Order) {
        let ty = self.ty(v);
        assert!(ty.is_gpr(), "atomic operations need an integer or pointer operand");
        let o = if ty == Type::B1 && matches!(o, RmwOp::Add | RmwOp::Sub) { RmwOp::Xor } else { o };
        let known = self.iconst(v);
        let turned = |s: &mut Self, c: fn(i64) -> i64, alu: Alu| match known {
            Some(k) => s.int(c(k)),
            None => {
                let (x, t) = (s.reg(v), s.gpr());
                s.put_from_zero(Kind::Alu, word(|e| e.alu(alu, Width::X, O, O, O)), t, x);
                t
            }
        };
        let (x, o) = match o {
            RmwOp::Add => (self.reg(v), LDADD),
            RmwOp::Sub => (turned(self, i64::wrapping_neg, SUB), LDADD),
            RmwOp::And => (turned(self, |k| !k, ORN), LDCLR),
            RmwOp::Or => (self.reg(v), LDSET),
            RmwOp::Xor => (self.reg(v), LDEOR),
            RmwOp::Xchg => (self.reg(v), SWP),
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        };
        let b = self.exact(p);
        let d = if self.needed(r) { self.reg(r) } else { self.gpr() };
        let (acquire, release) = sides(order);
        let x = self.or_zero(x);
        if !self.cx.cpu.features.has(Feature::Lse) {
            let sub = EXCHANGES.iter().position(|k| k.0 == o).unwrap() as u8;
            return self.exclusive(sub, ty, order, d, &[x, Opnd::reg(b)]);
        }
        self.at_address(word(|e| e.rmw(o, ty.bytes().ilog2(), acquire, release, O, O, O)), EXCHANGED, &[Opnd::reg(d)], &[x, Opnd::reg(b)]);
    }
    pub fn cmpxchg(&mut self, first: Value, p: Value, e: Value, n: Value, o: Order) -> Cnd {
        let ty = self.ty(e);
        assert!(ty.is_gpr(), "atomic operations need an integer or pointer operand");
        let x = self.ext(e, false);
        let y = self.reg(n);
        let b = self.exact(p);
        let d = if self.needed(first) { self.reg(first) } else { self.gpr() };
        let (acquire, release) = sides(o);
        let y = self.or_zero(y);
        if self.cx.cpu.features.has(Feature::Lse) {
            self.at_address(word(|e| e.cas(ty.bytes().ilog2(), acquire, release, O, O, O)), COMPARED, &[Opnd::tied(d, 1)], &[Opnd::reg(x), y, Opnd::reg(b)]);
        } else {
            self.exclusive(COMPARES, ty, o, d, &[Opnd::reg(x), y, Opnd::reg(b)]);
        }
        self.test(Kind::Alu, word(|e| e.alu(SUBS, width(ty), O, O, O)), &[d, x]);
        Cnd::Is(Cond::Eq)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn chunks_cover_exactly() {
        for n in 1..=128u32 {
            let mut seen = vec![false; n as usize];
            for (o, s) in super::chunks(n) {
                assert!(s.is_power_of_two() && s <= 16);
                seen[o as usize..(o + s) as usize].fill(true);
            }
            assert!(seen.iter().all(|x| *x), "{n}");
        }
    }
}
