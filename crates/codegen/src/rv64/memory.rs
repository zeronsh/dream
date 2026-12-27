use super::address::{load_form, store_form};
use super::condition::Cnd;
use super::{*, MInst};
use crate::isel::Am;
use crate::mir::*;
use dream_ir::*;
use dream_rv64::op::*;

pub const INLINE_COPY: i64 = 64;
pub const INLINE_EQUAL: i64 = 32;
const WHOLE: u32 = 8;

pub const SWAPS: u8 = 0;
pub const SWAPS_PART: u8 = 1;
pub const CHANGES_PART: u8 = 2;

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
fn wide(form: Amo, bytes: u32) -> Amo {
    if bytes == 8 { Amo(form.0 | 0x1000) } else { form }
}
pub fn exclusive(bytes: u32, o: Order) -> (Amo, Amo) {
    let (acquire, release) = sides(o);
    (wide(LR_W, bytes).ordered(acquire, o == Order::SeqCst), wide(SC_W, bytes).ordered(false, release))
}

struct Part {
    word: VReg,
    by: VReg,
    mask: VReg,
}

impl Isel<'_, Rv64> {
    fn load_chunk(&mut self, am: Am, size: u32) -> VReg {
        let t = self.gpr();
        self.load_as(load_form(false, size), t, am, MInst::READS);
        t
    }
    fn store_chunk(&mut self, v: VReg, am: Am, size: u32) {
        self.store_as(store_form(false, size), v, am, MInst::WRITES);
    }
    fn length(&self, n: Value, most: i64) -> u32 {
        self.iconst(n).filter(|k| (0..=most).contains(k)).expect("what is done to memory of this length must be expanded") as u32
    }
    pub fn copy_chunks(&mut self, d: Value, s: Value, n: Value, at_once: usize) {
        let n = self.length(n, INLINE_COPY);
        if n == 0 {
            return;
        }
        let (to, from) = (self.amode(d, 0, n as i64), self.amode(s, 0, n as i64));
        for group in chunks(n).chunks(at_once) {
            let held: Vec<VReg> = group.iter().map(|&(at, size)| self.load_chunk(from.offset(at as i32), size)).collect();
            for (&(at, size), v) in group.iter().zip(held) {
                self.store_chunk(v, to.offset(at as i32), size);
            }
        }
    }
    pub fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        let n = self.length(n, INLINE_COPY);
        if n == 0 {
            return;
        }
        let size = n.min(WHOLE).ilog2();
        let each = 0x0101_0101_0101_0101u64 >> (64 - (8 << size));
        let v = match self.iconst(b) {
            Some(c) => {
                let whole = (c as u8 as u64).wrapping_mul(each);
                let beyond = 64 - (8 << size);
                self.int((whole << beyond) as i64 >> beyond)
            }
            None if size == 0 => self.reg(b),
            None => {
                let (x, k, t) = (self.ext(b, false), self.int(each as i64), self.gpr());
                self.rrr(MUL, t, x, k);
                t
            }
        };
        let to = self.amode(d, 0, n as i64);
        for (at, size) in chunks(n) {
            self.store_chunk(v, to.offset(at as i32), size);
        }
    }
    pub fn mem_eq(&mut self, a: Value, b: Value, n: Value) -> Cnd {
        let n = self.length(n, INLINE_EQUAL);
        if n == 0 {
            return Cnd::Known(true);
        }
        let (p, q) = (self.amode(a, 0, n as i64), self.amode(b, 0, n as i64));
        let all = chunks(n);
        let mut any = None;
        for &(at, size) in &all {
            let (x, y) = (self.load_chunk(p.offset(at as i32), size), self.load_chunk(q.offset(at as i32), size));
            if all.len() == 1 {
                return Cnd::Is(BEQ, x, y);
            }
            let t = self.gpr();
            self.rrr(XOR, t, x, y);
            any = Some(match any {
                None => t,
                Some(before) => {
                    let u = self.gpr();
                    self.rrr(OR, u, before, t);
                    u
                }
            });
        }
        let zero = self.int(0);
        Cnd::Is(BEQ, any.unwrap(), zero)
    }
    pub fn mem_cmp(&mut self, r: Value, a: Value, b: Value, n: Value) {
        let d = self.reg(r);
        let n = self.length(n, WHOLE as i64);
        if n == 0 {
            let z = self.int(0);
            return self.copy(d, z);
        }
        let (p, q) = (self.amode(a, 0, 1), self.amode(b, 0, 1));
        let (x, y) = (self.load_chunk(p, n), self.load_chunk(q, n));
        if n == 1 {
            return self.rrr(SUB, d, x, y);
        }
        let [x, y] = [x, y].map(|v| {
            let t = self.gpr();
            self.rr(REV8, t, v);
            t
        });
        let (more, less) = (self.gpr(), self.gpr());
        self.rrr(SLTU, more, y, x);
        self.rrr(SLTU, less, x, y);
        self.rrr(SUB, d, more, less);
    }

    pub fn fence(&mut self, o: Order) {
        match o {
            Order::Relaxed => {}
            Order::Acquire => self.barrier(FENCE_R_RW),
            Order::Release => self.barrier(FENCE_RW_W),
            Order::AcqRel => self.barrier(FENCE_TSO),
            Order::SeqCst => self.barrier(FENCE_RW_RW),
        }
    }
    pub fn barrier(&mut self, b: Fence) {
        self.push(MInst { flags: EVERYTHING, ..plain(b.0) }, &[], &[]);
    }
    pub fn atomic_load(&mut self, r: Value, ty: Type, p: Value, o: Order) {
        if o == Order::SeqCst {
            self.barrier(FENCE_RW_RW);
        }
        let am = self.amode(p, 0, 1);
        let d = if self.needed(r) || self.uses[r.0 as usize] > 0 { self.reg(r) } else { self.held(ty) };
        self.load_as(load_form(!ty.is_gpr(), ty.bytes()), d, am, EVERYTHING);
        if o != Order::Relaxed {
            self.barrier(FENCE_R_RW);
        }
    }
    pub fn atomic_store(&mut self, v: Value, p: Value, o: Order) {
        let (form, x) = self.stored(v);
        let am = self.amode(p, 0, 1);
        if o != Order::Relaxed {
            self.barrier(FENCE_RW_W);
        }
        self.store_as(form, x, am, EVERYTHING);
        if o == Order::SeqCst {
            self.barrier(FENCE_RW_RW);
        }
    }
    fn part_of_word(&mut self, b: VReg, bits: u32) -> Part {
        let [word, by, mask] = [(); 3].map(|()| self.gpr());
        self.rri(ANDI, word, b, -4);
        self.by(SLLIW, by, b, 3);
        let ones = self.int(super::int::low_mask(bits) as i64);
        self.rrr(SLLW, mask, ones, by);
        Part { word, by, mask }
    }
    fn alone(&mut self, sub: u8, does: u32, bytes: u32, o: Order, d: VReg, uses: &[VReg]) {
        let uses: Vec<Opnd> = uses.iter().map(|v| self.or_zero(*v)).collect();
        self.push(MInst { sub, vop: Code(does), imm: o as i32, flags: EVERYTHING, ..MInst::new(Op::Exclusive, bytes as u8) }, &[Opnd::reg(d).early()], &uses);
    }
    pub fn atomic_rmw(&mut self, r: Value, o: RmwOp, p: Value, v: Value, order: Order) {
        let ty = self.ty(v);
        assert!(ty.is_gpr(), "atomic operations need an integer or pointer operand");
        let o = if ty == Type::B1 && matches!(o, RmwOp::Add | RmwOp::Sub) { RmwOp::Xor } else { o };
        let (acquire, release) = sides(order);
        let d = if self.needed(r) { self.reg(r) } else { self.gpr() };
        if ty.bytes() < 4 {
            return self.change_part(d, r, o, p, v, order);
        }
        let form = match o {
            RmwOp::Add | RmwOp::Sub => AMOADD_W,
            RmwOp::And => AMOAND_W,
            RmwOp::Or => AMOOR_W,
            RmwOp::Xor => AMOXOR_W,
            RmwOp::Xchg => AMOSWAP_W,
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        };
        let x = match (o, self.iconst(v)) {
            (RmwOp::Sub, Some(c)) => self.int(c.wrapping_neg()),
            (RmwOp::Sub, None) => {
                let (x, t) = (self.reg(v), self.gpr());
                self.from_zero(SUB, t, x);
                t
            }
            _ => self.reg(v),
        };
        let b = self.exact(p);
        self.amo(wide(form, ty.bytes()).ordered(acquire, release), d, x, b);
    }
    fn change_part(&mut self, d: VReg, r: Value, o: RmwOp, p: Value, v: Value, order: Order) {
        let bits = self.ty(v).bytes() * 8;
        let (acquire, release) = sides(order);
        let b = self.exact(p);
        let Part { word, by, mask } = self.part_of_word(b, bits);
        let (x, moved, old) = (self.reg(v), self.gpr(), self.gpr());
        self.rrr(SLLW, moved, x, by);
        if matches!(o, RmwOp::And | RmwOp::Or | RmwOp::Xor) {
            let mut own = self.gpr();
            self.rrr(AND, own, moved, mask);
            let form = match o {
                RmwOp::And => {
                    let (others, both) = (self.gpr(), self.gpr());
                    self.rri(XORI, others, mask, -1);
                    self.rrr(OR, both, own, others);
                    own = both;
                    AMOAND_W
                }
                RmwOp::Or => AMOOR_W,
                _ => AMOXOR_W,
            };
            self.amo(form.ordered(acquire, release), old, own, word);
        } else {
            let does = match o {
                RmwOp::Add => ADD.0,
                RmwOp::Sub => SUB.0,
                _ => 0,
            };
            self.alone(CHANGES_PART, does, 4, order, old, &[moved, mask, word]);
        }
        if self.needed(r) {
            self.part_back(d, old, by, self.ty(v));
        }
    }
    fn part_back(&mut self, d: VReg, old: VReg, by: VReg, ty: Type) {
        if ty != Type::B1 {
            return self.rrr(SRLW, d, old, by);
        }
        let t = self.gpr();
        self.rrr(SRLW, t, old, by);
        self.rri(ANDI, d, t, 1);
    }
    pub fn cmpxchg(&mut self, first: Value, p: Value, e: Value, n: Value, o: Order) -> Cnd {
        let ty = self.ty(e);
        assert!(ty.is_gpr(), "atomic operations need an integer or pointer operand");
        let b = self.exact(p);
        let d = if self.needed(first) { self.reg(first) } else { self.gpr() };
        if ty.bytes() >= 4 {
            let (x, y) = (self.reg(e), self.reg(n));
            self.alone(SWAPS, 0, ty.bytes(), o, d, &[x, y, b]);
            return Cnd::Is(BEQ, d, x);
        }
        let Part { word, by, mask } = self.part_of_word(b, ty.bytes() * 8);
        let (x, y) = (self.ext(e, false), self.ext(n, false));
        let [want, new, old, own] = [(); 4].map(|()| self.gpr());
        self.rrr(SLLW, want, x, by);
        self.rrr(SLLW, new, y, by);
        self.alone(SWAPS_PART, 0, 4, o, old, &[want, new, mask, word]);
        self.rrr(AND, own, old, mask);
        if self.needed(first) {
            self.part_back(d, old, by, ty);
        }
        Cnd::Is(BEQ, own, want)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn chunks_cover_exactly() {
        for n in 1..=128u32 {
            let mut seen = vec![false; n as usize];
            for (o, s) in super::chunks(n) {
                assert!(s.is_power_of_two() && s <= 8);
                seen[o as usize..(o + s) as usize].fill(true);
            }
            assert!(seen.iter().all(|x| *x), "{n}");
        }
    }
}
