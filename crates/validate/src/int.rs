use crate::lift::{Ea, Lifter, Res, bad, unsupported};
use crate::state::*;
use dream_ir::*;
use dream_x64::abi::{Reg, lost_in_system};
use dream_x64::decode::{Arg, Decoded, Op};
use dream_x64::obj::{Os, RelocKind, RelocTarget};
use dream_x64::{Alu, Bls, Bt, Shift, Sz, Un1, Vop, vop};

const RAX: Reg = Reg::RAX;
const RDX: Reg = Reg::RDX;
const LEAST_FAILURE: i64 = -4095;
const LEFT_BY_A_SEARCH_IN_ZERO: i64 = 0x5a5a_a5a5;

impl Lifter<'_> {
    pub fn read(&mut self, d: &Decoded, k: usize) -> Res<Parts> {
        let (a, n) = d.args()[k];
        match a {
            Arg::R(r) => Ok(self.reg_parts(r, n)),
            Arg::SecondByte(r) => Ok(part(&self.reg_parts(r, 2), 1, 1)),
            Arg::M(m) => {
                let ea = self.ea(d, m)?;
                if m.each != 0 {
                    let lane = self.load_parts(ea, m.each, 1)?;
                    return Ok(joined((0..n / m.each).flat_map(|_| lane.iter().copied()).collect()));
                }
                self.load_parts(ea, n, 1)
            }
            Arg::I(c) => Ok(part(&[(Piece::Const(c as u64), 8)], 0, n.max(1))),
            Arg::Code(_) => unsupported(self.describe("a code address")),
        }
    }
    pub fn write(&mut self, d: &Decoded, k: usize, parts: Parts) -> Res<()> {
        match d.arg(k) {
            Arg::R(r) if r.is_vec() => {
                self.write_vec(r, parts);
                Ok(())
            }
            Arg::R(r) => self.write_gpr(r, part(&parts, 0, d.args()[k].1)),
            Arg::M(m) => {
                let ea = self.ea(d, m)?;
                self.store_parts(ea, &part(&parts, 0, d.args()[k].1), 1)
            }
            _ => bad(self.describe("a write to a constant")),
        }
    }
    fn result(&mut self, d: &Decoded, v: Value) -> Res<()> {
        let n = self.f.ty(v).bytes() as u8;
        self.write(d, 0, vec![(Piece::Val(v), n)])
    }
    fn number(&mut self, d: &Decoded, k: usize) -> Res<Value> {
        let p = self.read(d, k)?;
        let n = p.iter().map(|p| p.1).sum();
        let v = self.scalar(&p, n)?;
        Ok(v)
    }
    fn compare_flags(&mut self, a: Value, b: Value, r: Option<Value>) {
        self.s.flags = Flags::compare(a, b, r);
    }
    fn test_flags(&mut self, r: Value) {
        let z = self.int(self.f.ty(r), 0);
        self.s.flags = Flags::compare(r, z, Some(r));
    }
    fn result_flags(&mut self, r: Value, c: Flag, o: Flag) {
        self.s.flags = Flags { each: [c, Flag::Zero(r), Flag::Negative(r), o, Flag::Unknown], compared: None, floats: None };
    }
    fn sum(&mut self, a: &Parts, b: &Parts) -> Res<Value> {
        let (x, y) = (self.word(a)?, self.word(b)?);
        let (x, y) = if self.is_pointer(y) && !self.is_pointer(x) { (y, x) } else { (x, y) };
        if self.is_pointer(x) {
            let index = self.as_ty(y, Type::I64);
            return Ok(self.ins(Inst::Addr { base: x, index, scale: 1, disp: 0 }));
        }
        Ok(self.bin(BinOp::Add, x, y))
    }

    fn known_bytes(&mut self, d: &Decoded, k: usize) -> Parts {
        let (a, n) = d.args()[k];
        let parts = match a {
            Arg::R(r) => self.reg_parts(r, n),
            Arg::SecondByte(r) => part(&self.reg_parts(r, 2), 1, 1),
            Arg::M(m) if m.index.is_none() && m.each == 0 && !m.fs && !m.rip => match m.base.map(|r| self.reg_parts(r, 8)).as_deref() {
                Some([(Piece::Frame(f), 8)]) if !self.in_slot(f.plus(m.disp as i64)) => self.s.cell(f.plus(m.disp as i64), n as i64),
                _ => return vec![(Piece::Zero, n)],
            },
            _ => return vec![(Piece::Zero, n)],
        };
        self.resolved(parts)
    }

    fn partly_defined(&mut self, d: &Decoded) -> Res<bool> {
        let sz = d.sz.bytes() as u8;
        let mask = match (d.op, d.args().get(1)) {
            (Op::Alu(Alu::And), Some((Arg::I(c), _))) => *c as u64,
            _ => u64::MAX,
        };
        let sources: &[usize] = match d.op {
            _ if sz == 1 || d.lock || self.computes_with_garbage() => return Ok(false),
            Op::Alu(Alu::Xor | Alu::Sub) if d.arg(0) == d.arg(1) => return Ok(false),
            Op::Alu(Alu::Add | Alu::Sub | Alu::And | Alu::Or | Alu::Xor) | Op::Cmov(_) => &[0, 1],
            Op::Imul if d.args().len() == 3 => &[1, 2],
            Op::Imul => &[0, 1],
            Op::Unary(Un1::Neg | Un1::Not) | Op::Inc | Op::Dec => &[0],
            Op::Shift(Shift::Shl) if matches!(d.arg(1), Arg::I(_)) => &[0],
            Op::Vec(vop::ANDN) => &[1, 2],
            Op::Shift(Shift::Shl) => &[0],
            Op::Vec(vop::SHLX) => &[1],
            Op::Lea => &[],
            _ => return Ok(false),
        };
        let mut read = vec![];
        for k in sources {
            read.push(self.known_bytes(d, *k));
        }
        let address = match (d.op, d.args().get(1)) {
            (Op::Lea, Some((Arg::M(m), _))) if !m.rip && self.reloc_at(m.at).is_none() => Some(*m),
            (Op::Lea, _) => return Ok(false),
            _ => None,
        };
        if let Some(m) = address {
            for r in m.base.into_iter().chain(m.index.map(|i| i.0)) {
                let p = self.reg_parts(r, sz);
                read.push(self.resolved(p));
            }
        }
        let first = |p: &Parts| {
            let mut at = 0u8;
            for (p, n) in p {
                if *p == Piece::Undef {
                    match (at..at + n).find(|k| mask >> (8 * *k as u32) & 255 != 0) {
                        Some(k) => return k,
                        None => {}
                    }
                }
                at += n;
            }
            sz
        };
        let n = read.iter().map(first).min().unwrap_or(sz);
        let whole = read.iter().flatten().all(|p| p.0 != Piece::Undef);
        if whole {
            return Ok(false);
        }
        self.s.flags = if matches!(d.op, Op::Cmov(_) | Op::Lea | Op::Unary(Un1::Not) | Op::Vec(vop::SHLX)) { self.s.flags } else { Flags::all(Flag::Undef) };
        if n == 0 {
            self.write(d, 0, vec![(Piece::Undef, sz)])?;
            return Ok(true);
        }
        let n = 1 << n.ilog2();
        let ty = Type::int_of_bytes(n as u32);
        let mut v = vec![];
        for (k, s) in sources.iter().enumerate() {
            let p = if read[k][..] == [(Piece::Zero, sz)] { self.read(d, *s)? } else { read[k].clone() };
            let p: Parts = part(&p, 0, n).into_iter().map(|(p, n)| if p == Piece::Undef { (Piece::Zero, n) } else { (p, n) }).collect();
            v.push(self.scalar(&p, n)?);
        }
        let r = match d.op {
            Op::Alu(o) => {
                let o = match o {
                    Alu::Add => BinOp::Add,
                    Alu::Sub => BinOp::Sub,
                    Alu::And => BinOp::And,
                    Alu::Or => BinOp::Or,
                    _ => BinOp::Xor,
                };
                self.bin(o, v[0], v[1])
            }
            Op::Cmov(c) => {
                let c = self.cond(c)?;
                self.ins(Inst::Select(c, v[1], v[0]))
            }
            Op::Imul => self.bin(BinOp::Mul, v[0], v[1]),
            Op::Shift(_) | Op::Vec(vop::SHLX) if !matches!(d.args().last(), Some((Arg::I(_), _))) => {
                let wide = Type::int_of_bytes(sz as u32);
                let c = self.count(d, d.args().len() - 1, wide)?;
                let a = if n < sz { self.cast(CastOp::Zext, wide, v[0]) } else { v[0] };
                let r = self.bin(BinOp::Shl, a, c);
                if n < sz { self.cast(CastOp::Trunc, ty, r) } else { r }
            }
            Op::Vec(_) => self.bin(BinOp::AndNot, v[1], v[0]),
            Op::Unary(Un1::Not) => self.ins(Inst::Un(UnOp::Not, v[0])),
            Op::Unary(_) => self.ins(Inst::Un(UnOp::Neg, v[0])),
            Op::Inc | Op::Dec => {
                let one = self.int(ty, 1);
                self.bin(if d.op == Op::Inc { BinOp::Add } else { BinOp::Sub }, v[0], one)
            }
            Op::Shift(_) => {
                let Arg::I(k) = d.arg(1) else { unreachable!() };
                let k = k as u64 & if sz == 8 { 63 } else { 31 };
                if k >= ty.scalar_bits() as u64 {
                    self.int(ty, 0)
                } else {
                    let k = self.int(ty, k);
                    self.bin(BinOp::Shl, v[0], k)
                }
            }
            _ => {
                let m = address.unwrap();
                let mut all = self.int(ty, m.disp as i64 as u64);
                let scales = m.base.map(|_| 1).into_iter().chain(m.index.map(|i| i.1 as u64));
                for (p, scale) in read.iter().zip(scales) {
                    let x = self.scalar(&part(p, 0, n), n)?;
                    let k = self.int(ty, scale);
                    let x = if scale > 1 { self.bin(BinOp::Mul, x, k) } else { x };
                    all = self.bin(BinOp::Add, all, x);
                }
                all
            }
        };
        let mut out = vec![(Piece::Val(r), n)];
        if n < sz {
            out.push((Piece::Undef, sz - n));
        }
        self.write(d, 0, out)?;
        Ok(true)
    }

    pub fn step(&mut self, d: &Decoded) -> Res<()> {
        if self.uses_masks(d) {
            return self.under_mask(d);
        }
        let sz = d.sz.bytes() as u8;
        for &(a, n) in d.args() {
            if let (Arg::R(r), 1..8) = (a, n)
                && !r.is_vec()
                && r != Reg::RSP
                && let [(Piece::Frame(f), 8)] = self.s.gprs[r.0 as usize][..]
                && self.slot_near(f).is_some()
            {
                let p = self.slot_address(f)?;
                let whole = self.as_ty(p, Type::I64);
                self.s.gprs[r.0 as usize] = vec![(Piece::Val(whole), 8)];
            }
        }
        if self.partly_defined(d)? {
            return Ok(());
        }
        match d.op {
            Op::Nop | Op::Prefetch(_) | Op::Prefetchw | Op::Pause | Op::Lfence | Op::Sfence => Ok(()),
            Op::Alu(o) => {
                self.alu(d, o)?;
                self.probe_pages(d)
            }
            Op::Test if self.probe_page(d)? => Ok(()),
            Op::Test => {
                let (a, b) = (self.number(d, 0)?, self.number(d, 1)?);
                let r = if a == b || d.arg(0) == d.arg(1) { a } else { self.bin(BinOp::And, a, b) };
                self.test_flags(r);
                Ok(())
            }
            Op::Mov | Op::MovAbs | Op::Movnti => self.mov(d),
            Op::Movzx => {
                let mut p = self.read(d, 1)?;
                p.push((Piece::Zero, sz - d.args()[1].1));
                self.write(d, 0, p)
            }
            Op::Movsx => {
                let v = self.number(d, 1)?;
                let r = self.cast(CastOp::Sext, Type::int_of_bytes(sz as u32), v);
                self.result(d, r)
            }
            Op::Movbe => {
                let v = self.number(d, 1)?;
                let r = self.ins(Inst::Un(UnOp::Bswap, v));
                self.result(d, r)
            }
            Op::Bswap => {
                let v = self.number(d, 0)?;
                let r = self.ins(Inst::Un(UnOp::Bswap, v));
                self.result(d, r)
            }
            Op::Lea => self.lea(d),
            Op::Xchg => {
                if let (Arg::R(a), Arg::R(b)) = (d.arg(0), d.arg(1)) {
                    let (x, y) = (self.reg_parts(a, sz), self.reg_parts(b, sz));
                    self.write_gpr(a, y)?;
                    return self.write_gpr(b, x);
                }
                self.exchange(d, RmwOp::Xchg)
            }
            Op::Xadd if d.lock => self.exchange(d, RmwOp::Add),
            Op::Cmpxchg if d.lock => {
                let p = self.shared(d)?;
                let old = self.reg_parts(RAX, sz);
                let old = self.scalar(&old, sz)?;
                let new = self.number(d, 1)?;
                let (v, hit) = self.ins2(Inst::CmpXchg(p, old, new, Order::SeqCst));
                self.write_gpr(RAX, vec![(Piece::Val(v), sz)])?;
                self.s.flags = Flags::all(Flag::Unknown);
                self.s.flags.each[Z] = Flag::Val(hit);
                Ok(())
            }
            Op::Imul => {
                let (a, b) = if d.args().len() == 3 { (self.number(d, 1)?, self.number(d, 2)?) } else { (self.number(d, 0)?, self.number(d, 1)?) };
                let r = self.bin(BinOp::Mul, a, b);
                self.s.flags = Flags::all(Flag::Unknown);
                self.s.flags.each[C] = Flag::MulOverflow(a, b);
                self.s.flags.each[O] = Flag::MulOverflow(a, b);
                self.result(d, r)
            }
            Op::Unary(o) => self.unary(d, o),
            Op::Inc | Op::Dec => {
                let a = self.number(d, 0)?;
                let one = self.int(self.f.ty(a), 1);
                let add = d.op == Op::Inc;
                let r = self.bin(if add { BinOp::Add } else { BinOp::Sub }, a, one);
                let c = match self.s.flags.each[C] {
                    f @ (Flag::Undef | Flag::Unknown | Flag::Const(_)) if self.s.flags.compared.is_none() => f,
                    _ => Flag::Unknown,
                };
                self.result_flags(r, c, if add { Flag::AddOverflow(a, one) } else { Flag::SubOverflow(a, one) });
                self.result(d, r)
            }
            Op::Shift(o) => self.shift(d, o),
            Op::Shld | Op::Shrd => {
                let (a, b) = (self.number(d, 0)?, self.number(d, 1)?);
                let Arg::I(k) = d.arg(2) else { return unsupported(self.describe("a double shift by a register")) };
                let (ty, bits) = (self.f.ty(a), 8 * sz as u64);
                let k = k as u64 & if bits == 64 { 63 } else { 31 };
                if k == 0 || k >= bits {
                    return unsupported(self.describe("a double shift by zero"));
                }
                let (x, y) = (self.int(ty, k), self.int(ty, bits - k));
                let (o, i) = if d.op == Op::Shld { (BinOp::Shl, BinOp::LShr) } else { (BinOp::LShr, BinOp::Shl) };
                let (a, b) = (self.bin(o, a, x), self.bin(i, b, y));
                let r = self.bin(BinOp::Or, a, b);
                self.result_flags(r, Flag::Unknown, Flag::Unknown);
                self.result(d, r)
            }
            Op::Bt(o) => {
                if matches!((d.arg(0), d.arg(1)), (Arg::M(_), Arg::R(_))) {
                    return unsupported(self.describe("a bit string"));
                }
                let a = self.number(d, 0)?;
                let ty = self.f.ty(a);
                let k = self.count(d, 1, ty)?;
                let x = self.bin(BinOp::LShr, a, k);
                let c = self.cast(CastOp::Trunc, Type::B1, x);
                self.s.flags.each[C] = Flag::Val(c);
                self.s.flags = Flags { each: [Flag::Val(c), Flag::Unknown, Flag::Unknown, Flag::Unknown, Flag::Unknown], compared: None, floats: None };
                if o == Bt::Test {
                    return Ok(());
                }
                let one = self.int(ty, 1);
                let m = self.bin(BinOp::Shl, one, k);
                let r = match o {
                    Bt::Set => self.bin(BinOp::Or, a, m),
                    Bt::Flip => self.bin(BinOp::Xor, a, m),
                    _ => {
                        let m = self.ins(Inst::Un(UnOp::Not, m));
                        self.bin(BinOp::And, a, m)
                    }
                };
                self.result(d, r)
            }
            Op::Crc32 if d.arg(1) != d.arg(0) || sz == 8 => {
                let (a, b) = (self.number(d, 0)?, self.number(d, 1)?);
                let r = self.ins(Inst::Digest(DigestOp::Crc32c, a, b));
                self.result(d, r)
            }
            Op::Sha256rnds2 | Op::Sha256msg1 | Op::Sha256msg2 => {
                let ty = Type::I32.vec(4);
                let mut v = vec![];
                for k in 0..d.args().len() {
                    let p = self.read(d, k)?;
                    v.push(self.typed(&p, ty)?);
                }
                let r = self.ins(match d.op {
                    Op::Sha256rnds2 => Inst::Sha(ShaOp::Rounds, v[0], v[1], v[2]),
                    Op::Sha256msg1 => Inst::Digest(DigestOp::ShaMsg1, v[0], v[1]),
                    _ => Inst::Digest(DigestOp::ShaMsg2, v[0], v[1]),
                });
                self.write(d, 0, vec![(Piece::Val(r), 16)])
            }
            Op::Popcnt | Op::Lzcnt | Op::Tzcnt => {
                let a = self.number(d, 1)?;
                let o = match d.op {
                    Op::Popcnt => UnOp::Popcnt,
                    Op::Lzcnt => UnOp::Clz,
                    _ => UnOp::Ctz,
                };
                let r = self.ins(Inst::Un(o, a));
                self.s.flags = Flags::all(Flag::Unknown);
                self.s.flags.each[C] = if o == UnOp::Popcnt { Flag::Const(false) } else { Flag::Zero(a) };
                self.s.flags.each[Z] = Flag::Zero(r);
                self.result(d, r)
            }
            Op::Bsf | Op::Bsr => {
                let a = self.number(d, 1)?;
                let ty = self.f.ty(a);
                let place = match d.op {
                    Op::Bsf => self.ins(Inst::Un(UnOp::Ctz, a)),
                    _ => {
                        let above = self.ins(Inst::Un(UnOp::Clz, a));
                        let last = self.ins(Inst::Iconst(ty, ty.scalar_bits() as i64 - 1));
                        self.ins(Inst::Bin(BinOp::Xor, above, last))
                    }
                };
                let nothing = self.ins(Inst::Iconst(ty, 0));
                let none = self.ins(Inst::Cmp(Cc::Eq, a, nothing));
                let left = self.ins(Inst::Iconst(ty, LEFT_BY_A_SEARCH_IN_ZERO));
                let r = self.ins(Inst::Select(none, left, place));
                self.s.flags = Flags::all(Flag::Unknown);
                self.s.flags.each[Z] = Flag::Zero(a);
                self.result(d, r)
            }
            Op::SignToDx => {
                let a = self.reg_parts(RAX, sz);
                let a = self.scalar(&a, sz)?;
                self.write_gpr(RDX, vec![(Piece::Sign(a), sz)])
            }
            Op::Set(c) => {
                let v = self.cond(c)?;
                self.write(d, 0, vec![(Piece::Bool(v), 1)])
            }
            Op::Cmov(c) => {
                let c = self.cond(c)?;
                let (old, new) = (self.read(d, 0)?, self.read(d, 1)?);
                let (mut a, mut b) = if sz == 8 { (self.word(&new)?, self.word(&old)?) } else { (self.scalar(&new, sz)?, self.scalar(&old, sz)?) };
                if self.f.ty(a) != self.f.ty(b) {
                    (a, b) = (self.as_ty(a, Type::I64), self.as_ty(b, Type::I64));
                }
                let r = self.ins(Inst::Select(c, a, b));
                self.result(d, r)
            }
            Op::Push => {
                let p = self.read(d, 0)?;
                let p = if p.iter().map(|p| p.1).sum::<u8>() < 8 { vec![(p[0].0, 8)] } else { p };
                let sp = self.sp()?.plus(-8);
                self.write_gpr(Reg::RSP, vec![(Piece::Frame(sp), 8)])?;
                self.store_parts(Ea::Cell(sp), &p, 8)
            }
            Op::Pop => {
                let sp = self.sp()?;
                if self.f.attrs.own_stack && d.arg(0) == Arg::R(Reg::RSP) && sp == (Frame { aligned: false, off: 0 }) {
                    self.s.gprs[4] = vec![(Piece::Return, 8)];
                    return Ok(());
                }
                let p = self.load_parts(Ea::Cell(sp), 8, 8)?;
                self.write_gpr(Reg::RSP, vec![(Piece::Frame(sp.plus(8)), 8)])?;
                self.write(d, 0, p)
            }
            Op::Call => self.call(d),
            Op::Stc | Op::Clc => {
                self.s.flags = self.s.flags.with_carry(Flag::Const(d.op == Op::Stc));
                Ok(())
            }
            Op::Mfence => {
                self.ins2(Inst::Fence(Order::SeqCst));
                Ok(())
            }
            Op::Rdtsc => {
                let v = self.ins(Inst::CycleCount);
                self.write_gpr(RAX, vec![(Piece::Slice(v, 0), 4)])?;
                self.write_gpr(RDX, vec![(Piece::Slice(v, 4), 4)])
            }
            Op::Syscall => self.syscall(d),
            Op::RepMovs | Op::RepStos => self.string(d),
            Op::Vec(o) if d.args().iter().all(|a| !matches!(a.0, Arg::R(r) if r.is_vec())) => self.bmi(d, o),
            Op::Vec(o) => self.vector(d, o),
            Op::VecShift(o) => self.vector_shift(d, o),
            Op::Bls(o) => {
                let a = self.number(d, 1)?;
                let ty = self.f.ty(a);
                let (r, c) = match o {
                    Bls::I => {
                        let n = self.ins(Inst::Un(UnOp::Neg, a));
                        (self.bin(BinOp::And, a, n), Flag::Unknown)
                    }
                    _ => {
                        let one = self.int(ty, 1);
                        let b = self.bin(BinOp::Sub, a, one);
                        (self.bin(if o == Bls::R { BinOp::And } else { BinOp::Xor }, a, b), Flag::Zero(a))
                    }
                };
                self.result_flags(r, c, Flag::Const(false));
                self.result(d, r)
            }
            _ => unsupported(self.describe("an instruction that is not modelled")),
        }
    }

    fn mov(&mut self, d: &Decoded) -> Res<()> {
        if let Some(r) = self.reloc_at(d.imm_at).filter(|_| d.imm_at != 0) {
            let RelocTarget::Sym(s) = r.target else { return unsupported(self.describe("an address of the constants")) };
            let v = match (r.kind, d.args()[0].1, d.arg(0)) {
                (RelocKind::Abs32, 4, Arg::R(_)) | (RelocKind::Abs64, 8, Arg::R(_)) => self.symbol(s, r.addend)?,
                (RelocKind::Abs32, 8, Arg::M(_)) => self.symbol(s, r.addend)?,
                _ => return bad(self.describe("a relocation of the wrong kind")),
            };
            let all = vec![(Piece::Val(v), 8)];
            return if let Arg::R(r) = d.arg(0) { self.write_gpr(r, all) } else { self.write(d, 0, all) };
        }
        let p = self.read(d, 1)?;
        self.write(d, 0, p)
    }

    fn lea(&mut self, d: &Decoded) -> Res<()> {
        let Arg::M(m) = d.arg(1) else { unreachable!() };
        let Arg::R(to) = d.arg(0) else { unreachable!() };
        if d.sz != Sz::Q {
            if self.reloc_at(m.at).is_some() || d.sz != Sz::D {
                return unsupported(self.describe("a narrow address"));
            }
            let ty = Type::I32;
            let mut all = None;
            for (r, s) in m.base.map(|b| (b, 1)).into_iter().chain(m.index) {
                let p = self.reg_parts(r, 4);
                let mut v = self.scalar(&p, 4)?;
                if s > 1 {
                    let k = self.int(ty, s as u64);
                    v = self.bin(BinOp::Mul, v, k);
                }
                all = Some(all.map_or(v, |a| self.ins(Inst::Bin(BinOp::Add, a, v))));
            }
            let k = self.int(ty, m.disp as u32 as u64);
            let v = all.map_or(k, |a| if m.disp == 0 { a } else { self.ins(Inst::Bin(BinOp::Add, a, k)) });
            return self.write_gpr(to, vec![(Piece::Val(v), 4)]);
        }
        let plain = self.reloc_at(m.at).is_none() && !m.rip;
        if plain {
            let mut parts = vec![];
            for (r, s) in m.base.map(|b| (b, 1)).into_iter().chain(m.index) {
                let p = self.reg_parts(r, 8);
                if let ([(Piece::Frame(f), 8)], None) = (&p[..], m.index) {
                    return self.write_gpr(to, vec![(Piece::Frame(f.plus(m.disp as i64)), 8)]);
                }
                if matches!(p[..], [(Piece::Frame(_), 8)]) {
                    parts.clear();
                    break;
                }
                parts.push((self.word(&p)?, s));
            }
            if !parts.is_empty() && parts.iter().all(|p| !self.is_pointer(p.0)) {
                let mut all = None;
                for (mut v, s) in parts {
                    if s > 1 {
                        let k = self.int(Type::I64, s as u64);
                        v = self.bin(BinOp::Mul, v, k);
                    }
                    all = Some(all.map_or(v, |a| self.ins(Inst::Bin(BinOp::Add, a, v))));
                }
                let mut v = all.unwrap();
                if m.disp != 0 {
                    let k = self.int(Type::I64, m.disp as i64 as u64);
                    v = self.bin(BinOp::Add, v, k);
                }
                return self.write_gpr(to, vec![(Piece::Val(v), 8)]);
            }
        }
        let v = match self.ea(d, m)? {
            Ea::At(p, 0) => p,
            Ea::At(p, disp) => self.ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp }),
            Ea::Cell(f) => return self.write_gpr(to, vec![(Piece::Frame(f), 8)]),
            _ => return unsupported(self.describe("the address of a constant")),
        };
        self.write_gpr(to, vec![(Piece::Val(v), 8)])
    }

    fn alu(&mut self, d: &Decoded, o: Alu) -> Res<()> {
        let sz = d.sz.bytes() as u8;
        if d.lock {
            if let (Alu::Or, Arg::M(m), Arg::I(0)) = (o, d.arg(0), d.arg(1)) {
                if m.base == Some(Reg::RSP) && m.index.is_none() {
                    self.ins2(Inst::Fence(Order::SeqCst));
                    self.s.flags = Flags::all(Flag::Unknown);
                    return Ok(());
                }
            }
            let op = match o {
                Alu::Add => RmwOp::Add,
                Alu::Sub => RmwOp::Sub,
                Alu::And => RmwOp::And,
                Alu::Or => RmwOp::Or,
                Alu::Xor => RmwOp::Xor,
                _ => return unsupported(self.describe("a locked operation")),
            };
            let p = self.shared(d)?;
            let v = self.number(d, 1)?;
            self.ins2(Inst::AtomicRmw(op, p, v, Order::SeqCst));
            self.s.flags = Flags::all(Flag::Unknown);
            return Ok(());
        }
        if let (Arg::R(a), Arg::R(b)) = (d.arg(0), d.arg(1)) {
            if a == b && matches!(o, Alu::Xor | Alu::Sub) {
                let z = self.int(Type::int_of_bytes(sz as u32), 0);
                self.test_flags(z);
                return self.write_gpr(a, vec![(Piece::Zero, sz)]);
            }
            if a == b && o == Alu::Sbb {
                let c = self.flag(C)?;
                let v = self.cast(CastOp::Sext, Type::int_of_bytes(sz as u32), c);
                self.s.flags = Flags::all(Flag::Unknown);
                self.s.flags.each[C] = Flag::Val(c);
                return self.write_gpr(a, vec![(Piece::Val(v), sz)]);
            }
        }
        let a = self.read(d, 0)?;
        if let (Arg::R(r), Arg::I(k), [(Piece::Frame(f), 8)]) = (d.arg(0), d.arg(1), &a[..]) {
            let f = *f;
            match o {
                Alu::Add | Alu::Sub => {
                    self.s.flags = Flags::all(Flag::Unknown).with_carry(if o == Alu::Add { Flag::Const(false) } else { Flag::Unknown });
                    return self.write_gpr(r, vec![(Piece::Frame(f.plus(if o == Alu::Add { k } else { -k })), 8)]);
                }
                Alu::And if r == Reg::RSP && k < 0 && (k & k.wrapping_neg()) == -k && -k >= 16 => {
                    self.s.flags = Flags::all(Flag::Unknown);
                    return self.realign(-k);
                }
                Alu::And if k < 0 && (k & k.wrapping_neg()) == -k && -k > 16 => {
                    let at = |s: usize| self.t.code.slots[s].map(|a| a.0 as i64);
                    let found = self.t.f.slots.iter_enumerated().find(|(s, x)| 1i64 << x.align_log2 == -k && at(s.0 as usize).is_some_and(|a| a - k - 16 == f.off && !f.aligned && (a - 8) % 16 == 0));
                    if let Some((s, _)) = found {
                        let v = self.ins(Inst::SlotAddr(s, 0));
                        self.s.flags = Flags::all(Flag::Unknown);
                        return self.write_gpr(r, vec![(Piece::Val(v), 8)]);
                    }
                }
                _ => {}
            }
        }
        let b = self.read(d, 1)?;
        if sz == 8 && matches!(o, Alu::Add) {
            let v = self.sum(&a, &b)?;
            let (x, y) = (self.word(&a)?, self.word(&b)?);
            let (x, y) = (self.as_ty(x, Type::I64), self.as_ty(y, Type::I64));
            let r = self.as_ty(v, Type::I64);
            self.result_flags(r, Flag::AddCarry(x, y), Flag::AddOverflow(x, y));
            return self.result(d, v);
        }
        if sz == 8 && o == Alu::Sub {
            if let (Arg::I(k), [(Piece::Val(v), 8)]) = (d.arg(1), &a[..]) {
                if let (true, Ok(disp)) = (self.is_pointer(*v), i32::try_from(-k)) {
                    let v = *v;
                    let r = self.ins(Inst::Addr { base: v, index: Value::NONE, scale: 1, disp });
                    let (x, y) = (self.as_ty(v, Type::I64), self.scalar(&b, 8)?);
                    self.compare_flags(x, y, None);
                    return self.result(d, r);
                }
            }
        }
        let (a, b) = (self.scalar(&a, sz)?, self.scalar(&b, sz)?);
        let op = match o {
            Alu::Add => {
                let r = self.bin(BinOp::Add, a, b);
                self.result_flags(r, Flag::AddCarry(a, b), Flag::AddOverflow(a, b));
                return self.result(d, r);
            }
            Alu::Cmp => {
                let r = self.bin(BinOp::Sub, a, b);
                self.compare_flags(a, b, Some(r));
                return Ok(());
            }
            Alu::Sub => {
                let r = self.bin(BinOp::Sub, a, b);
                self.compare_flags(a, b, Some(r));
                return self.result(d, r);
            }
            Alu::Adc | Alu::Sbb => {
                let c = self.flag(C)?;
                if sz == 8 {
                    let (r, out) = self.ins2(Inst::Carry(o == Alu::Sbb, a, b, c));
                    self.result_flags(r, Flag::Val(out), Flag::Unknown);
                    return self.result(d, r);
                }
                let c = self.cast(CastOp::Zext, self.f.ty(a), c);
                let o = if o == Alu::Adc { BinOp::Add } else { BinOp::Sub };
                let r = self.bin(o, a, b);
                let r = self.bin(o, r, c);
                self.s.flags = Flags::all(Flag::Unknown);
                return self.result(d, r);
            }
            Alu::And => BinOp::And,
            Alu::Or => BinOp::Or,
            Alu::Xor => BinOp::Xor,
        };
        let r = self.bin(op, a, b);
        self.test_flags(r);
        self.result(d, r)
    }

    fn unary(&mut self, d: &Decoded, o: Un1) -> Res<()> {
        let sz = d.sz.bytes() as u8;
        let ty = Type::int_of_bytes(sz as u32);
        if o == Un1::Not {
            let a = self.number(d, 0)?;
            let r = self.ins(Inst::Un(UnOp::Not, a));
            return self.result(d, r);
        }
        if o == Un1::Neg {
            let a = self.number(d, 0)?;
            let z = self.int(ty, 0);
            let r = self.bin(BinOp::Sub, z, a);
            self.compare_flags(z, a, Some(r));
            return self.result(d, r);
        }
        if sz < 4 {
            return unsupported(self.describe("a narrow division or product"));
        }
        let (low, high) = (self.reg_parts(RAX, sz), self.reg_parts(RDX, sz));
        let a = self.scalar(&low, sz)?;
        let b = self.number(d, 0)?;
        if matches!(o, Un1::Mul | Un1::Imul) {
            let signed = o == Un1::Imul;
            let (lo, hi) = if sz == 8 {
                self.ins2(Inst::MulWide(signed, a, b))
            } else {
                let c = if signed { CastOp::Sext } else { CastOp::Zext };
                let (a, b) = (self.cast(c, Type::I64, a), self.cast(c, Type::I64, b));
                let p = self.bin(BinOp::Mul, a, b);
                let k = self.int(Type::I64, 32);
                let h = self.bin(BinOp::LShr, p, k);
                (self.cast(CastOp::Trunc, ty, p), self.cast(CastOp::Trunc, ty, h))
            };
            let z = self.int(ty, 0);
            let c = if signed { Flag::Unknown } else { Flag::Val(self.cmp(Cc::Ne, hi, z)) };
            self.s.flags = Flags { each: [c, Flag::Unknown, Flag::Unknown, c, Flag::Unknown], compared: None, floats: None };
            self.write_gpr(RAX, vec![(Piece::Val(lo), sz)])?;
            return self.write_gpr(RDX, vec![(Piece::Val(hi), sz)]);
        }
        let signed = o == Un1::Idiv;
        let fits = match &high[..] {
            [(Piece::Zero | Piece::Const(0), _)] => !signed,
            [(Piece::Sign(v), _)] => {
                let v = *v;
                let computed = |v: Value| self.f.def_inst(v).filter(|op| op.is_pure());
                signed && (v == a || computed(v).is_some() && computed(v) == computed(a))
            }
            _ => false,
        };
        if !fits {
            return unsupported(self.describe("a division of a wide number"));
        }
        let ty = self.f.ty(b);
        let zero = self.int(ty, 0);
        let fine = self.cmp(Cc::Ne, b, zero);
        self.ins2(Inst::Assume(fine));
        if signed {
            let (least, minus) = (self.int(ty, 1 << (ty.scalar_bits() - 1)), self.int(ty, u64::MAX));
            let (x, y) = (self.cmp(Cc::Ne, a, least), self.cmp(Cc::Ne, b, minus));
            let fine = self.bin(BinOp::Or, x, y);
            self.ins2(Inst::Assume(fine));
        }
        let (q, r) = if signed { (BinOp::SDiv, BinOp::SRem) } else { (BinOp::UDiv, BinOp::URem) };
        let (q, r) = (self.bin(q, a, b), self.bin(r, a, b));
        self.s.flags = Flags::all(Flag::Undef);
        self.write_gpr(RAX, vec![(Piece::Val(q), sz)])?;
        self.write_gpr(RDX, vec![(Piece::Val(r), sz)])
    }

    fn count(&mut self, d: &Decoded, k: usize, ty: Type) -> Res<Value> {
        let bits = ty.scalar_bits() as u64;
        if let Arg::I(c) = d.arg(k) {
            return Ok(self.int(ty, c as u64 & (bits - 1)));
        }
        let Arg::R(r) = d.arg(k) else { return unsupported(self.describe("a count in memory")) };
        let n = d.args()[k].1.min(ty.bytes() as u8);
        let p = self.reg_parts(r, n);
        let p = self.resolved(p);
        let (n, p) = if p.len() > 1 && p.iter().skip(1).any(|p| p.0 == Piece::Undef) { (1, part(&p, 0, 1)) } else { (n, p) };
        let c = self.scalar(&p, n)?;
        let c = if (n as u32) < ty.bytes() { self.cast(CastOp::Zext, ty, c) } else { c };
        let m = self.int(ty, bits - 1);
        Ok(self.bin(BinOp::And, c, m))
    }

    fn shift(&mut self, d: &Decoded, o: Shift) -> Res<()> {
        let op = match o {
            Shift::Rol => BinOp::Rotl,
            Shift::Ror => BinOp::Rotr,
            Shift::Shl => BinOp::Shl,
            Shift::Shr => BinOp::LShr,
            Shift::Sar => BinOp::AShr,
            _ => return unsupported(self.describe("a rotation through the carry")),
        };
        let a = self.number(d, 0)?;
        let ty = self.f.ty(a);
        let bits = ty.scalar_bits() as u64;
        let rotates = matches!(o, Shift::Rol | Shift::Ror);
        if let Arg::I(k) = d.arg(1) {
            let k = k as u64 & if bits == 64 { 63 } else { 31 };
            if k == 0 {
                let p = self.read(d, 0)?;
                return self.write(d, 0, p);
            }
            if k >= bits && !rotates {
                return unsupported(self.describe("a shift by more than the width"));
            }
            let c = self.int(ty, k % bits);
            let r = self.bin(op, a, c);
            if rotates {
                self.s.flags = Flags::all(Flag::Unknown);
            } else {
                let last = self.int(ty, if o == Shift::Shl { bits - k } else { k - 1 });
                let out = self.bin(BinOp::LShr, a, last);
                let out = self.cast(CastOp::Trunc, Type::B1, out);
                self.result_flags(r, Flag::Val(out), Flag::Unknown);
            }
            return self.result(d, r);
        }
        let r = if bits >= 32 {
            let c = self.count(d, 1, ty)?;
            self.bin(op, a, c)
        } else if rotates {
            let p = self.reg_parts(Reg::RCX, 1);
            let c = self.scalar(&p, 1)?;
            let c = if bits == 8 { c } else { self.cast(CastOp::Zext, ty, c) };
            let m = self.int(ty, bits - 1);
            let c = self.bin(BinOp::And, c, m);
            self.bin(op, a, c)
        } else {
            let wide = self.cast(if o == Shift::Sar { CastOp::Sext } else { CastOp::Zext }, Type::I32, a);
            let c = self.count(d, 1, Type::I32)?;
            let r = self.bin(op, wide, c);
            self.cast(CastOp::Trunc, ty, r)
        };
        self.s.flags = Flags::all(Flag::Unknown);
        self.result(d, r)
    }

    fn bmi(&mut self, d: &Decoded, o: Vop) -> Res<()> {
        match o {
            vop::ANDN => {
                let (a, b) = (self.number(d, 1)?, self.number(d, 2)?);
                let r = self.bin(BinOp::AndNot, b, a);
                self.test_flags(r);
                self.result(d, r)
            }
            vop::PEXT | vop::PDEP => {
                let (a, b) = (self.number(d, 1)?, self.number(d, 2)?);
                let r = self.ins(Inst::Digest(if o == vop::PEXT { DigestOp::ExtractBits } else { DigestOp::DepositBits }, a, b));
                self.result(d, r)
            }
            vop::MULX => {
                let sz = d.sz.bytes() as u8;
                if sz != 8 {
                    return unsupported(self.describe("a narrow product"));
                }
                let a = self.reg_parts(RDX, sz);
                let a = self.scalar(&a, sz)?;
                let b = self.number(d, 2)?;
                let (lo, hi) = self.ins2(Inst::MulWide(false, a, b));
                self.write(d, 1, vec![(Piece::Val(lo), sz)])?;
                self.write(d, 0, vec![(Piece::Val(hi), sz)])
            }
            vop::SHLX | vop::SHRX | vop::SARX => {
                let a = self.number(d, 1)?;
                let c = self.count(d, 2, self.f.ty(a))?;
                let r = self.bin(if o == vop::SHLX { BinOp::Shl } else if o == vop::SHRX { BinOp::LShr } else { BinOp::AShr }, a, c);
                self.result(d, r)
            }
            vop::BZHI => {
                let a = self.number(d, 1)?;
                let (ty, Arg::R(r)) = (self.f.ty(a), d.arg(2)) else { unreachable!() };
                let p = self.reg_parts(r, 1);
                let c = self.scalar(&p, 1)?;
                let c = self.cast(CastOp::Zext, ty, c);
                let bits = ty.scalar_bits() as u64;
                let (one, most, width) = (self.int(ty, 1), self.int(ty, bits - 1), self.int(ty, bits));
                let k = self.bin(BinOp::And, c, most);
                let mask = self.bin(BinOp::Shl, one, k);
                let mask = self.bin(BinOp::Sub, mask, one);
                let low = self.bin(BinOp::And, a, mask);
                let fits = self.cmp(Cc::Ult, c, width);
                let r = self.ins(Inst::Select(fits, low, a));
                self.result_flags(r, Flag::Unknown, Flag::Unknown);
                self.result(d, r)
            }
            vop::RORX => {
                let a = self.number(d, 1)?;
                let c = self.count(d, 2, self.f.ty(a))?;
                let r = self.bin(BinOp::Rotr, a, c);
                self.result(d, r)
            }
            _ => unsupported(self.describe("an instruction that is not modelled")),
        }
    }

    fn shared(&mut self, d: &Decoded) -> Res<Value> {
        let Arg::M(m) = d.arg(0) else { return unsupported(self.describe("a locked register")) };
        match self.ea(d, m)? {
            Ea::At(p, 0) => Ok(p),
            Ea::At(p, disp) => Ok(self.ins(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp })),
            Ea::Cell(f) => {
                let p = self.word(&[(Piece::Frame(f), 8)])?;
                Ok(self.as_ty(p, Type::PTR))
            }
            _ => unsupported(self.describe("an atomic access to constants")),
        }
    }
    fn exchange(&mut self, d: &Decoded, o: RmwOp) -> Res<()> {
        let p = self.shared(d)?;
        let v = self.number(d, 1)?;
        let old = self.ins(Inst::AtomicRmw(o, p, v, Order::SeqCst));
        if o != RmwOp::Xchg {
            self.s.flags = Flags::all(Flag::Unknown);
        }
        self.write(d, 1, vec![(Piece::Val(old), d.sz.bytes() as u8)])
    }

    fn syscall(&mut self, d: &Decoded) -> Res<()> {
        let Some(n) = self.syscall_arity(d.at) else { return unsupported(self.describe("a system call of unknown shape")) };
        let mut args = vec![];
        for r in [RAX, Reg::RDI, Reg::RSI, RDX, Reg::R10, Reg::R8, Reg::R9].into_iter().take(n) {
            let p = self.reg_parts(r, 8);
            let v = self.word(&p)?;
            args.push(self.as_ty(v, Type::I64));
        }
        let l = self.f.vals.extend(args);
        let v = self.ins(Inst::Syscall(l));
        let (mut answer, mut flags) = (v, Flags::all(Flag::Undef));
        if self.t.system == Os::FreeBsd {
            let last = self.int(Type::I64, LEAST_FAILURE.wrapping_sub(1) as u64);
            let zero = self.int(Type::I64, 0);
            let failed = self.cmp(Cc::Ult, last, v);
            let number = self.bin(BinOp::Sub, zero, v);
            answer = self.ins(Inst::Select(failed, number, v));
            flags = flags.with_carry(Flag::Val(failed));
        }
        self.write_gpr(RAX, vec![(Piece::Val(answer), 8)])?;
        for r in lost_in_system(self.t.system).iter() {
            self.write_gpr(r, vec![(Piece::Undef, 8)])?;
        }
        self.s.flags = flags;
        Ok(())
    }

    fn string(&mut self, d: &Decoded) -> Res<()> {
        let sz = d.sz.bytes() as u64;
        let read = |l: &mut Self, r: Reg| {
            let p = l.reg_parts(r, 8);
            l.word(&p)
        };
        let (to, n) = (read(self, Reg::RDI)?, read(self, Reg::RCX)?);
        let to = self.as_ty(to, Type::PTR);
        let n = self.as_ty(n, Type::I64);
        let k = self.int(Type::I64, sz);
        let bytes = if sz == 1 { n } else { self.bin(BinOp::Mul, n, k) };
        if d.op == Op::RepMovs {
            let from = read(self, Reg::RSI)?;
            let from = self.as_ty(from, Type::PTR);
            self.ins2(Inst::MemCopy(to, from, bytes, 0));
            let end = self.ins(Inst::Addr { base: from, index: bytes, scale: 1, disp: 0 });
            self.write_gpr(Reg::RSI, vec![(Piece::Val(end), 8)])?;
        } else {
            let p = self.reg_parts(RAX, sz as u8);
            let b = match p[..] {
                [(Piece::Const(c), _)] if (0..sz).all(|k| c >> (8 * k) & 255 == c & 255) => self.int(Type::I8, c & 255),
                [(Piece::Zero, _)] => self.int(Type::I8, 0),
                _ if sz == 1 => self.scalar(&p, 1)?,
                _ => return unsupported(self.describe("a fill with a wide pattern")),
            };
            self.ins2(Inst::MemSet(to, b, bytes, 0));
        }
        let end = self.ins(Inst::Addr { base: to, index: bytes, scale: 1, disp: 0 });
        self.write_gpr(Reg::RDI, vec![(Piece::Val(end), 8)])?;
        self.write_gpr(Reg::RCX, vec![(Piece::Zero, 8)])
    }
}
