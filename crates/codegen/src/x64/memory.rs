use crate::isel::*;
use crate::mir::*;
use super::{MInst, Op, X64};
use dream_ir::*;
use dream_x64::abi::Reg;
use dream_x64::asm::{Alu, Cond, vop};

pub const INLINE_COPY: i64 = 256;
pub const INLINE_EQ: i64 = 128;

fn chunks(n: u32, widest: u32) -> Vec<(u32, u32)> {
    let mut out = vec![];
    let mut at = 0;
    while at < n {
        let rem = n - at;
        let fit = rem.next_power_of_two().min(widest);
        if fit <= n && fit > rem {
            out.push((n - fit, fit));
            break;
        }
        let size = if fit > rem { fit / 2 } else { fit };
        out.push((at, size));
        at += size;
    }
    out
}

const MEM_EFFECT: u8 = MInst::EFFECT | MInst::READS | MInst::WRITES;

impl Isel<'_, X64> {
    fn widest_copy(&self) -> u32 {
        if self.wide {
            self.cx.cpu.vector_bytes().max(32)
        } else if self.is_before_avx() {
            16
        } else {
            32
        }
    }
    fn load_chunk(&mut self, am: Am, size: u32) -> VReg {
        let flags = MInst::READS;
        if size >= 16 {
            let t = self.vec(size as u8);
            self.vload_bytes(t, size, am, flags);
            t
        } else {
            let t = self.gpr();
            let op = if size < 4 { Op::Movzx } else { Op::Load };
            self.push_mem(MInst { flags, ..MInst::new(op, size as u8) }, &[Opnd::reg(t)], &[], am);
            t
        }
    }
    fn store_chunk(&mut self, v: VReg, am: Am, size: u32) {
        if size >= 16 { self.vstore_bytes(v, size as u8, am) } else { self.store_reg(size as u8, v, am) }
    }

    pub fn mem_copy(&mut self, d: Value, s: Value, n: Value) {
        match self.iconst(n) {
            Some(k) if (0..=INLINE_COPY).contains(&k) => {
                if k == 0 {
                    return;
                }
                let (dm, sm) = (self.amode(d, 0), self.amode(s, 0));
                for (o, size) in chunks(k as u32, self.widest_copy()) {
                    let t = self.load_chunk(sm.offset(o as i32), size);
                    self.store_chunk(t, dm.offset(o as i32), size);
                }
            }
            _ => {
                let (d, s, n) = (self.reg(d), self.reg(s), self.reg(n));
                let t: [VReg; 3] = std::array::from_fn(|_| self.gpr());
                let i = MInst { flags: MEM_EFFECT, ..MInst::new(Op::RepMovs, 1) };
                self.push(i, &[Opnd::fixed(t[0], Reg::RDI), Opnd::fixed(t[1], Reg::RSI), Opnd::fixed(t[2], Reg::RCX)], &[Opnd::fixed(d, Reg::RDI), Opnd::fixed(s, Reg::RSI), Opnd::fixed(n, Reg::RCX)]);
            }
        }
    }
    pub fn mem_move(&mut self, d: Value, s: Value, n: Value) {
        let k = self.iconst(n).filter(|k| (0..=INLINE_COPY).contains(k)).expect("memmove of unknown length must be expanded");
        if k == 0 {
            return;
        }
        let (dm, sm) = (self.amode(d, 0), self.amode(s, 0));
        let widest = if k == 64 && X64::moves_whole_lines(self.cx.cpu) { 64 } else { self.widest_copy() };
        let loaded: Vec<(VReg, u32, u32)> = chunks(k as u32, widest).into_iter().map(|(o, size)| (self.load_chunk(sm.offset(o as i32), size), o, size)).collect();
        for (t, o, size) in loaded {
            self.store_chunk(t, dm.offset(o as i32), size);
        }
    }
    pub fn mem_set(&mut self, d: Value, b: Value, n: Value) {
        match self.iconst(n) {
            Some(k) if (0..=INLINE_COPY).contains(&k) => {
                if k == 0 {
                    return;
                }
                let dm = self.amode(d, 0);
                let k = k as u32;
                let cs = chunks(k, self.widest_copy());
                let widest = cs.iter().map(|c| c.1).max().unwrap();
                let c = self.iconst(b).map(|c| c as u8);
                let word = c.map(|c| c as u64 * 0x0101_0101_0101_0101);
                let mut v = None;
                let mut g = None;
                for (o, size) in cs {
                    let am = dm.offset(o as i32);
                    if size >= 16 {
                        let r = *v.get_or_insert_with(|| match c {
                            Some(c) => self.splat_bytes(&[c], widest as u8),
                            None => {
                                let x = self.reg(b);
                                let (t, u) = (self.vec(16), self.vec(widest as u8));
                                self.v2(vop::VMOVD, 16, t, x);
                                self.v2(vop::VPBROADCASTB, widest as u8, u, t);
                                u
                            }
                        });
                        self.vstore_bytes(r, size as u8, am);
                        continue;
                    }
                    if let Some(w) = word
                        && (size < 8 || w as i32 as i64 as u64 == w)
                    {
                        self.store_imm(size as u8, w as i32, am);
                        continue;
                    }
                    let r = *g.get_or_insert_with(|| match word {
                        Some(w) => self.int(w as i64),
                        None => {
                            let x = self.ext(b, false);
                            let ones = self.int(0x0101_0101_0101_0101);
                            let t = self.gpr();
                            self.push(MInst::new(Op::Imul, 8), &[Opnd::tied(t, 3)], &[Opnd::reg(x), Opnd::reg(ones)]);
                            t
                        }
                    });
                    self.store_reg(size as u8, r, am);
                }
            }
            _ => {
                let (d, b, n) = (self.reg(d), self.reg(b), self.reg(n));
                let t: [VReg; 2] = std::array::from_fn(|_| self.gpr());
                let i = MInst { flags: MEM_EFFECT, ..MInst::new(Op::RepStos, 1) };
                self.push(i, &[Opnd::fixed(t[0], Reg::RDI), Opnd::fixed(t[1], Reg::RCX)], &[Opnd::fixed(d, Reg::RDI), Opnd::fixed(b, Reg::RAX), Opnd::fixed(n, Reg::RCX)]);
            }
        }
    }

    pub fn mem_eq(&mut self, a: Value, b: Value, n: Value) -> u8 {
        let k = self.iconst(n).filter(|k| (0..=INLINE_EQ).contains(k)).expect("memeq of unknown length must be expanded") as u32;
        if k == 0 {
            return cc::TRUE;
        }
        let (am, bm) = (self.amode(a, 0), self.amode(b, 0));
        if matches!(k, 1 | 2 | 4 | 8) {
            let x = self.load_chunk(am, k);
            self.push_mem(MInst { flags: MInst::READS, ..MInst::new(Op::Cmp, k as u8) }, &[], &[Opnd::reg(x)], bm);
            return Cond::E as u8;
        }
        if k < 16 {
            let mut acc: Option<VReg> = None;
            for (o, size) in chunks(k, 32) {
                let x = self.load_chunk(am.offset(o as i32), size);
                let d = self.gpr();
                if size >= 4 {
                    self.alu_src(Alu::Xor, size as u8, d, x, Src::M(bm.offset(o as i32)));
                } else {
                    let y = self.load_chunk(bm.offset(o as i32), size);
                    self.alu_rr(Alu::Xor, 4, d, x, y);
                }
                acc = Some(match acc {
                    None => d,
                    Some(p) => {
                        let t = self.gpr();
                        self.alu_rr(Alu::Or, 8, t, p, d);
                        t
                    }
                });
            }
            self.group.last_mut().unwrap().flags |= MInst::FLAGS_USED;
            return Cond::E as u8;
        }
        let w = if k >= 32 && !self.is_before_avx() { 32 } else { 16 };
        let mut acc: Option<VReg> = None;
        let mut at = 0;
        while at < k {
            let o = at.min(k - w);
            let x = self.load_chunk(am.offset(o as i32), w);
            let d = self.vec(w as u8);
            self.v3m(vop::VPXOR, w as u8, d, x, Src::M(bm.offset(o as i32)));
            acc = Some(match acc {
                None => d,
                Some(p) => {
                    let t = self.vec(w as u8);
                    self.v3(vop::VPOR, w as u8, t, p, d);
                    t
                }
            });
            at += w;
        }
        let x = acc.unwrap();
        self.push(MInst { vop: vop::VPTEST, ..MInst::new(Op::VCmp, w as u8) }, &[], &[Opnd::reg(x), Opnd::reg(x)]);
        Cond::E as u8
    }

    pub fn mem_cmp(&mut self, r: Value, a: Value, b: Value, n: Value) {
        let d = self.reg(r);
        let k = self.iconst(n).filter(|k| matches!(k, 0 | 1 | 2 | 4 | 8)).expect("memcmp of this length must be expanded") as u32;
        if k == 0 {
            let z = self.int(0);
            return self.copy(d, z);
        }
        let (am, bm) = (self.amode(a, 0), self.amode(b, 0));
        let (mut x, mut y) = (self.load_chunk(am, k), self.load_chunk(bm, k));
        if k > 1 {
            for v in [&mut x, &mut y] {
                let t = self.gpr();
                if k == 2 {
                    let u = self.gpr();
                    self.push(MInst::new(Op::Bswap, 4), &[Opnd::tied(u, 1)], &[Opnd::reg(*v)]);
                    self.shift_imm(dream_x64::Shift::Shr, 4, t, u, 16);
                } else {
                    self.push(MInst::new(Op::Bswap, k as u8), &[Opnd::tied(t, 1)], &[Opnd::reg(*v)]);
                }
                *v = t;
            }
        }
        if k <= 2 {
            return self.alu_rr(Alu::Sub, 4, d, x, y);
        }
        let (above, below) = (self.gpr(), self.gpr());
        let (y1, y2) = (self.cleared(), self.cleared());
        self.push(MInst::new(Op::Cmp, k as u8), &[], &[Opnd::reg(x), Opnd::reg(y)]);
        self.set(Cond::A, above, y1);
        self.set(Cond::B, below, y2);
        self.alu_rr(Alu::Sub, 4, d, above, below);
    }

    fn atomic_operand(&mut self, v: Value) -> VReg {
        assert!(self.ty(v).is_gpr(), "atomic operations need an integer or pointer operand");
        self.reg(v)
    }
    pub fn atomic_store(&mut self, v: Value, p: Value, o: Order) {
        let size = self.ty(v).bytes() as u8;
        let r = self.atomic_operand(v);
        let am = self.amode(p, 0);
        if o == Order::SeqCst {
            let t = self.gpr();
            self.push_mem(MInst { flags: MEM_EFFECT, ..MInst::new(Op::Xchg, size) }, &[Opnd::tied(t, 1)], &[Opnd::reg(r)], am);
        } else {
            self.push_mem(MInst { flags: MEM_EFFECT, ..MInst::new(Op::Store, size) }, &[], &[Opnd::reg(r)], am);
        }
    }
    pub fn atomic_rmw(&mut self, r: Value, o: RmwOp, p: Value, v: Value) {
        let size = self.ty(v).bytes() as u8;
        let used = self.needed(r);
        let alu = match o {
            RmwOp::Add => Alu::Add,
            RmwOp::Sub => Alu::Sub,
            RmwOp::And => Alu::And,
            RmwOp::Or => Alu::Or,
            RmwOp::Xor | RmwOp::Xchg => Alu::Xor,
            RmwOp::SMin | RmwOp::SMax | RmwOp::UMin | RmwOp::UMax => unreachable!("written as a loop before"),
        };
        if o == RmwOp::Xchg {
            let x = self.atomic_operand(v);
            let am = self.amode(p, 0);
            let d = if used { self.reg(r) } else { self.gpr() };
            self.push_mem(MInst { flags: MEM_EFFECT, ..MInst::new(Op::Xchg, size) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x)], am);
        } else if !used {
            let k = self.imm32(v);
            match k {
                Some(k) => {
                    let am = self.amode(p, 0);
                    self.push_mem(MInst { sub: alu as u8, imm: k, flags: MEM_EFFECT | MInst::HAS_IMM, ..MInst::new(Op::LockAluImm, size) }, &[], &[], am);
                }
                None => {
                    let x = self.atomic_operand(v);
                    let am = self.amode(p, 0);
                    self.push_mem(MInst { sub: alu as u8, flags: MEM_EFFECT, ..MInst::new(Op::LockAlu, size) }, &[], &[Opnd::reg(x)], am);
                }
            }
        } else if matches!(o, RmwOp::Add | RmwOp::Sub) {
            let mut x = self.atomic_operand(v);
            if o == RmwOp::Sub {
                let t = self.gpr();
                self.push(MInst::new(Op::Neg, size.max(4)), &[Opnd::tied(t, 1)], &[Opnd::reg(x)]);
                x = t;
            }
            let am = self.amode(p, 0);
            let d = self.reg(r);
            self.push_mem(MInst { flags: MEM_EFFECT, ..MInst::new(Op::Xadd, size) }, &[Opnd::tied(d, 1)], &[Opnd::reg(x)], am);
        } else {
            let x = self.atomic_operand(v);
            let am = self.amode(p, 0);
            let (d, t) = (self.reg(r), self.gpr());
            let i = MInst { sub: alu as u8, flags: MEM_EFFECT, ..MInst::new(Op::RmwLoop, size) };
            self.push_mem(i, &[Opnd::fixed(d, Reg::RAX).early(), Opnd::reg(t).early()], &[Opnd::reg(x).late()], am);
            let last = self.group.last().unwrap();
            let r = last.range();
            for o in &mut self.out.ops[r.start + 2..r.end] {
                o.flags |= Opnd::LATE;
            }
        }
    }
    pub fn cmpxchg(&mut self, first: Value, p: Value, e: Value, n: Value) {
        let size = self.ty(e).bytes() as u8;
        let (x, y) = (self.atomic_operand(e), self.atomic_operand(n));
        let am = self.amode(p, 0);
        let d = if self.needed(first) { self.reg(first) } else { self.gpr() };
        self.push_mem(MInst { flags: MEM_EFFECT, ..MInst::new(Op::CmpXchg, size) }, &[Opnd::fixed(d, Reg::RAX)], &[Opnd::fixed(x, Reg::RAX), Opnd::reg(y)], am);
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn chunks_cover_exactly() {
        for (n, widest) in (1..=256u32).flat_map(|n| [(n, 32), (n, 64)]) {
            let mut seen = vec![false; n as usize];
            for (o, s) in super::chunks(n, widest) {
                assert!(s.is_power_of_two() && s <= widest);
                seen[o as usize..(o + s) as usize].fill(true);
            }
            assert!(seen.iter().all(|x| *x), "{n}");
        }
    }
}
