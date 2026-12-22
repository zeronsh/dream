use crate::x64::memory::{INLINE_COPY, INLINE_EQ};
use crate::x64::vector::b1_op;
use crate::x64::timing::feature;
use dream_cpu::Cpu;
use dream_ir::build::Builder;
use dream_ir::*;
use dream_x64::asm::vop;

const BYTES32: Type = Type::I8.vec(32);
const BYTES16: Type = Type::I8.vec(16);

pub fn expand(f: &Function, cpu: &Cpu) -> Option<Function> {
    if !f.has_wide_or_masked() {
        return expand_ops(f, cpu);
    }
    let f = f.halved(true, &|_| false);
    Some(expand_ops(&f, cpu).unwrap_or(f))
}

fn expand_ops(f: &Function, cpu: &Cpu) -> Option<Function> {
    let work: Vec<Block> = f.blocks.iter_enumerated().filter(|(_, d)| d.insts.iter().any(|i| needed(f, cpu, d.cold, &f.insts[*i].op))).map(|b| b.0).collect();
    if work.is_empty() {
        return None;
    }
    let mut f = f.clone();
    for b in work {
        let d = &mut f.blocks[b];
        let (insts, term, span, cold) = (std::mem::take(&mut d.insts), std::mem::replace(&mut d.term, Term::None), d.term_span, d.cold);
        let mut x = Expander { b: Builder::at(&mut f, b), cpu };
        for i in insts {
            let op = x.b.f.insts[i].op;
            if needed(x.b.f, cpu, cold, &op) {
                x.b.span = x.b.f.spans[i];
                let new = x.lower(op);
                x.b.f.insts[i].op = new;
                if new == Inst::Nop {
                    continue;
                }
            }
            let cur = x.b.cur;
            x.b.f.blocks[cur].insts.push(i);
        }
        let last = x.b.cur;
        let d = &mut f.blocks[last];
        d.term = term;
        d.term_span = span;
        f.blocks[last].cold = cold;
    }
    Some(f)
}

fn splat_bits(f: &Function, v: Value) -> Option<u64> {
    match f.def_inst(v)? {
        Inst::Splat(_, x) => f.as_iconst(x).map(|x| x as u64),
        Inst::Vconst(ty, c) => {
            let n = ty.scalar_bytes() as usize;
            let lanes = &f.consts[c];
            let mut first = [0; 8];
            first[..n].copy_from_slice(&lanes[..n]);
            lanes.chunks(n).all(|l| l == &lanes[..n]).then(|| u64::from_le_bytes(first))
        }
        _ => None,
    }
}
fn splat_value(f: &Function, v: Value) -> bool {
    splat_bits(f, v).is_some()
}

fn needed(f: &Function, cpu: &Cpu, cold: bool, op: &Inst) -> bool {
    use BinOp::*;
    let known = |n: Value, limit: i64| f.as_iconst(n).is_some_and(|k| (0..=limit).contains(&k));
    match *op {
        Inst::MemCopy(_, _, n, _) | Inst::MemSet(_, _, n, _) => !known(n, INLINE_COPY) && !cold,
        Inst::MemMove(_, _, n, _) => !known(n, INLINE_COPY),
        Inst::MemEq(_, _, n) => !known(n, INLINE_EQ),
        Inst::MemCmp(_, _, n) => !f.as_iconst(n).is_some_and(|k| matches!(k, 0 | 1 | 2 | 4 | 8)),
        Inst::Bin(o, a, b) => {
            let ty = f.ty(a);
            if !ty.is_vector() || o.is_float() {
                return false;
            }
            if ty.scalar() == Type::B1 {
                return b1_op(o).is_none();
            }
            let sb = ty.scalar_bytes();
            let has = |v| feature(v).is_some_and(|x| cpu.features.has(x));
            match o {
                Add | Sub | Mul | And | Or | Xor | AndNot => false,
                Shl | LShr | AShr if splat_value(f, b) => false,
                Shl | LShr | AShr if sb == 2 => !has(vop::VPSLLVW),
                Shl | LShr => sb < 4,
                AShr => sb < 4 || sb == 8 && !has(vop::VPSRAVQ),
                SMin | SMax | UMin | UMax => sb == 8 && !has(vop::VPMINSQ),
                Rotl | Rotr => sb < 4 || !has(vop::VPROLVD),
                SAddSat | SSubSat | UAddSat | USubSat => sb >= 4,
                SMulHi | UMulHi => matches!(sb, 1 | 8),
                _ => true,
            }
        }
        Inst::Un(o, a) => {
            let ty = f.ty(a);
            ty.is_vector() && (matches!(o, UnOp::Clz | UnOp::Ctz) || ty.scalar() == Type::B1 && !matches!(o, UnOp::Not | UnOp::MoveMask | UnOp::Popcnt))
        }
        Inst::Cast(o, to, a) => {
            let (from, to) = (f.ty(a), to);
            if !from.is_vector() || !to.is_vector() {
                return false;
            }
            let (s, t) = (from.scalar(), to.scalar());
            match o {
                CastOp::SiToFp => s != Type::I32,
                CastOp::UiToFp => s != Type::I32 || t != Type::F64,
                CastOp::FpToSi => t != Type::I32,
                CastOp::FpToUi => true,
                _ => false,
            }
        }
        _ => false,
    }
}

struct Expander<'a> {
    b: Builder<'a>,
    cpu: &'a Cpu,
}

impl Expander<'_> {
    fn ty(&self, v: Value) -> Type {
        self.b.f.ty(v)
    }
    fn splat(&mut self, ty: Type, v: i64) -> Value {
        let c = self.b.iconst(ty.scalar(), v);
        self.b.ins(Inst::Splat(ty, c))
    }
    fn copy(&mut self, v: Value) -> Inst {
        if self.ty(v) == Type::B1 {
            let z = self.b.iconst(Type::B1, 0);
            return Inst::Bin(BinOp::Or, v, z);
        }
        Inst::Cast(CastOp::Bitcast, self.ty(v), v)
    }

    fn lower(&mut self, op: Inst) -> Inst {
        match op {
            Inst::MemCopy(d, s, n, _) => self.copy_bytes(d, s, n, false),
            Inst::MemMove(d, s, n, _) => self.copy_bytes(d, s, n, true),
            Inst::MemSet(d, c, n, _) => self.set_bytes(d, c, n),
            Inst::MemEq(p, q, n) => self.equal_bytes(p, q, n),
            Inst::MemCmp(p, q, n) => self.compare_bytes(p, q, n),
            Inst::Bin(o, x, y) => self.bin(o, x, y),
            Inst::Un(o, x) => self.un(o, x),
            Inst::Cast(o, to, x) => self.cast(o, to, x),
            _ => unreachable!(),
        }
    }

    fn lanes(&mut self, to: Type, n: u32, mut f: impl FnMut(&mut Self, u8) -> Value) -> Inst {
        let zeros = vec![0u8; to.bytes() as usize];
        let mut acc = self.b.vconst(to, &zeros);
        for k in 0..n {
            let v = f(self, k as u8);
            let op = Inst::Insert(acc, v, k as u8);
            if k == n - 1 {
                return op;
            }
            acc = self.b.ins(op);
        }
        unreachable!()
    }
    fn bin(&mut self, o: BinOp, x: Value, y: Value) -> Inst {
        use BinOp::*;
        let ty = self.ty(x);
        let (sb, st) = (ty.scalar_bytes(), ty.scalar());
        let bits = ty.scalar_bits() as i64;
        if st == Type::B1 {
            return match o {
                Shl | LShr | AShr | Rotl | Rotr | UDiv | SDiv => {
                    let z = self.splat(ty, 0);
                    Inst::Bin(Or, x, z)
                }
                _ => Inst::Bin(Xor, x, x),
            };
        }
        match o {
            Rotl | Rotr if splat_bits(self.b.f, y).is_some() => {
                let left = splat_bits(self.b.f, y).unwrap() as i64 & (bits - 1);
                let left = if o == Rotl { left } else { -left & (bits - 1) };
                let (l, r) = (self.splat(ty, left), self.splat(ty, -left & (bits - 1)));
                let hi = self.shift(Shl, x, l);
                let lo = self.shift(LShr, x, r);
                Inst::Bin(Or, hi, lo)
            }
            Rotl | Rotr => {
                let m = self.splat(ty, bits - 1);
                let zero = self.splat(ty, 0);
                let n = self.b.bin(Sub, zero, y);
                let (n, y) = (self.b.bin(And, n, m), self.b.bin(And, y, m));
                let (l, r) = if o == Rotl { (y, n) } else { (n, y) };
                let hi = self.shift(Shl, x, l);
                let lo = self.shift(LShr, x, r);
                Inst::Bin(Or, hi, lo)
            }
            SMin | SMax | UMin | UMax => {
                let k = match o {
                    SMin => Cc::Slt,
                    SMax => Cc::Sgt,
                    UMin => Cc::Ult,
                    _ => Cc::Ugt,
                };
                let m = self.b.cmp(k, x, y);
                Inst::Select(m, x, y)
            }
            AShr if sb == 8 => {
                let sign = self.splat(ty, i64::MIN);
                let m = self.b.bin(LShr, sign, y);
                let t = self.b.bin(LShr, x, y);
                let t = self.b.bin(Xor, t, m);
                Inst::Bin(Sub, t, m)
            }
            Shl | LShr | AShr if sb < 4 => {
                let wide = Type::I32.vec(ty.lanes());
                let ext = if o == AShr { CastOp::Sext } else { CastOp::Zext };
                let m = self.splat(ty, bits - 1);
                let y = self.b.bin(And, y, m);
                let (a, n) = (self.b.cast(ext, wide, x), self.b.cast(CastOp::Zext, wide, y));
                let r = self.b.bin(o, a, n);
                Inst::Cast(CastOp::Trunc, ty, r)
            }
            SMulHi | UMulHi if sb == 1 => {
                let wide = Type::I16.vec(ty.lanes());
                let ext = if o == SMulHi { CastOp::Sext } else { CastOp::Zext };
                let (a, c) = (self.b.cast(ext, wide, x), self.b.cast(ext, wide, y));
                let p = self.b.bin(Mul, a, c);
                let eight = self.splat(wide, 8);
                let h = self.b.bin(LShr, p, eight);
                Inst::Cast(CastOp::Trunc, ty, h)
            }
            UAddSat if sb == 4 => {
                let ones = self.splat(ty, -1);
                let room = self.b.bin(Xor, y, ones);
                let most = self.b.bin(UMin, x, room);
                Inst::Bin(Add, most, y)
            }
            USubSat if sb == 4 => {
                let most = self.b.bin(UMax, x, y);
                Inst::Bin(Sub, most, y)
            }
            UAddSat => {
                let s = self.b.bin(Add, x, y);
                let m = self.b.cmp(Cc::Ult, s, x);
                Inst::Bin(Or, s, m)
            }
            USubSat => {
                let s = self.b.bin(Sub, x, y);
                let m = self.b.cmp(Cc::Ult, x, y);
                Inst::Bin(AndNot, s, m)
            }
            SAddSat | SSubSat => {
                let s = self.b.bin(if o == SAddSat { Add } else { Sub }, x, y);
                let a = self.b.bin(Xor, x, s);
                let c = if o == SAddSat { self.b.bin(Xor, y, s) } else { self.b.bin(Xor, x, y) };
                let v = self.b.bin(And, a, c);
                let zero = self.splat(ty, 0);
                let over = self.b.cmp(Cc::Slt, v, zero);
                let neg = self.b.cmp(Cc::Slt, s, zero);
                let min = self.splat(ty, if sb == 8 { i64::MIN } else { i32::MIN as i64 });
                let limit = self.b.bin(Xor, neg, min);
                Inst::Select(over, limit, s)
            }
            _ => self.lanes(ty, ty.lanes(), |s, k| {
                let (a, c) = (s.b.ins(Inst::Extract(x, k)), s.b.ins(Inst::Extract(y, k)));
                s.b.bin(o, a, c)
            }),
        }
    }
    fn shift(&mut self, o: BinOp, x: Value, n: Value) -> Value {
        let op = Inst::Bin(o, x, n);
        let op = if needed(self.b.f, self.cpu, false, &op) { self.bin(o, x, n) } else { op };
        self.b.ins(op)
    }
    fn un(&mut self, o: UnOp, x: Value) -> Inst {
        let ty = self.ty(x);
        if ty.scalar() == Type::B1 {
            return if matches!(o, UnOp::Clz | UnOp::Ctz) {
                Inst::Un(UnOp::Not, x)
            } else {
                let z = self.splat(ty, 0);
                Inst::Bin(BinOp::Or, x, z)
            };
        }
        let x = if o == UnOp::Clz { self.b.un(UnOp::Bitrev, x) } else { x };
        let one = self.splat(ty, 1);
        let below = self.b.bin(BinOp::Sub, x, one);
        let m = self.b.bin(BinOp::AndNot, below, x);
        Inst::Un(UnOp::Popcnt, m)
    }
    fn cast(&mut self, o: CastOp, to: Type, x: Value) -> Inst {
        let from = self.ty(x);
        let (s, t, n) = (from.scalar(), to.scalar(), to.lanes());
        let ints = Type::I32.vec(n);
        let signed = matches!(o, CastOp::SiToFp | CastOp::FpToSi);
        match o {
            CastOp::SiToFp | CastOp::UiToFp if s.scalar_bits() < 32 => {
                let w = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, ints, x);
                return Inst::Cast(CastOp::SiToFp, to, w);
            }
            CastOp::UiToFp if s == Type::I32 && t == Type::F32 => {
                let (low, sixteen) = (self.splat(from, 0xffff), self.splat(from, 16));
                let lo = self.b.bin(BinOp::And, x, low);
                let hi = self.b.bin(BinOp::LShr, x, sixteen);
                let (lo, hi) = (self.b.cast(CastOp::SiToFp, to, lo), self.b.cast(CastOp::SiToFp, to, hi));
                let k = self.b.f32(65536.0);
                let k = self.b.ins(Inst::Splat(to, k));
                let hi = self.b.bin(BinOp::FMul, hi, k);
                return Inst::Bin(BinOp::FAdd, hi, lo);
            }
            CastOp::FpToSi | CastOp::FpToUi if matches!(t, Type::I8 | Type::I16) => {
                let w = self.b.cast(CastOp::FpToSi, ints, x);
                let bits = t.scalar_bits();
                let (lo, hi) = if signed { (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1) } else { (0, (1i64 << bits) - 1) };
                let (lo, hi) = (self.splat(ints, lo), self.splat(ints, hi));
                let w = self.b.bin(BinOp::SMin, w, hi);
                let w = self.b.bin(BinOp::SMax, w, lo);
                return Inst::Cast(CastOp::Trunc, to, w);
            }
            _ => {}
        }
        self.lanes(to, n, |e, k| {
            let v = e.b.ins(Inst::Extract(x, k));
            e.b.cast(o, t, v)
        })
    }

    fn at(&mut self, p: Value, n: Value, back: i32) -> Value {
        self.b.addr(p, n, 1, -back)
    }
    fn get(&mut self, ty: Type, p: Value) -> Value {
        self.b.ins(Inst::Load(ty, p, 0, Mem::align(1)))
    }
    fn put(&mut self, v: Value, p: Value) {
        self.b.emit(Inst::Store(v, p, 0, Mem::align(1)));
    }
    fn at_least(&mut self, n: Value, k: i64, yes: Block, no: Block) {
        let k = self.b.i64(k);
        let c = self.b.cmp(Cc::Uge, n, k);
        self.b.br(c, yes, &[], no, &[]);
    }

    fn small_sizes(&mut self, n: Value, done: Block, f: &mut dyn FnMut(&mut Self, Type)) {
        for ty in [BYTES16, Type::I64, Type::I32, Type::I16] {
            let (yes, no) = (self.b.block(), self.b.block());
            self.at_least(n, ty.bytes() as i64, yes, no);
            self.b.switch_to(yes);
            f(self, ty);
            if !self.b.terminated() {
                self.b.jump(done, &[]);
            }
            self.b.switch_to(no);
        }
    }

    fn copy_bytes(&mut self, d: Value, s: Value, n: Value, overlap: bool) -> Inst {
        let done = self.b.block();
        let (large, small) = (self.b.block(), self.b.block());
        let zero = self.b.i64(0);
        self.at_least(n, 32, large, small);
        self.b.switch_to(small);
        self.small_sizes(n, done, &mut |e, ty| {
            let w = ty.bytes() as i32;
            let (st, dt) = (e.at(s, n, w), e.at(d, n, w));
            let (a, c) = (e.get(ty, s), e.get(ty, st));
            e.put(a, d);
            e.put(c, dt);
        });
        let one = self.b.block();
        let c = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(c, one, &[], done, &[]);
        self.b.switch_to(one);
        let v = self.get(Type::I8, s);
        self.put(v, d);
        self.b.jump(done, &[]);

        self.b.switch_to(large);
        let (st, dt) = (self.at(s, n, 32), self.at(d, n, 32));
        let (head, tail) = (self.get(BYTES32, s), self.get(BYTES32, st));
        let width = self.b.i64(32);
        let limit = self.b.bin(BinOp::Sub, n, width);
        let forward = self.b.block();
        if overlap {
            let backward = self.b.block();
            let (x, y) = (self.b.cast(CastOp::PtrToInt, Type::I64, d), self.b.cast(CastOp::PtrToInt, Type::I64, s));
            let gap = self.b.bin(BinOp::Sub, x, y);
            let c = self.b.cmp(Cc::Uge, gap, n);
            self.b.br(c, forward, &[], backward, &[]);
            self.b.switch_to(backward);
            let (top, body, last) = (self.b.block(), self.b.block(), self.b.block());
            self.b.jump(top, &[limit]);
            self.b.switch_to(top);
            let i = self.b.f.add_param(top, Type::I64);
            let c = self.b.cmp(Cc::Sgt, i, zero);
            self.b.br(c, body, &[], last, &[]);
            self.b.switch_to(body);
            let (p, q) = (self.b.addr(s, i, 1, 0), self.b.addr(d, i, 1, 0));
            let v = self.get(BYTES32, p);
            self.put(v, q);
            let step = self.b.i64(32);
            let i = self.b.bin(BinOp::Sub, i, step);
            self.b.jump(top, &[i]);
            self.b.switch_to(last);
            self.put(head, d);
            self.b.jump(done, &[]);
        } else {
            self.b.jump(forward, &[]);
        }
        self.b.switch_to(forward);
        self.loop32(limit, &mut |e, i| {
            let (p, q) = (e.b.addr(s, i, 1, 0), e.b.addr(d, i, 1, 0));
            let v = e.get(BYTES32, p);
            e.put(v, q);
        });
        self.put(tail, dt);
        self.b.jump(done, &[]);
        self.b.switch_to(done);
        Inst::Nop
    }
    fn loop32(&mut self, limit: Value, f: &mut dyn FnMut(&mut Self, Value)) {
        let (body, out) = (self.b.block(), self.b.block());
        let zero = self.b.i64(0);
        let c = self.b.cmp(Cc::Ne, limit, zero);
        self.b.br(c, body, &[zero], out, &[]);
        self.b.switch_to(body);
        let i = self.b.f.add_param(body, Type::I64);
        f(self, i);
        let step = self.b.i64(32);
        let next = self.b.bin(BinOp::Add, i, step);
        let c = self.b.cmp(Cc::Ult, next, limit);
        self.b.br(c, body, &[next], out, &[]);
        self.b.switch_to(out);
    }

    fn set_bytes(&mut self, d: Value, c: Value, n: Value) -> Inst {
        let done = self.b.block();
        let (large, small) = (self.b.block(), self.b.block());
        let v = self.b.ins(Inst::Splat(BYTES32, c));
        self.at_least(n, 32, large, small);
        self.b.switch_to(small);
        self.small_sizes(n, done, &mut |e, ty| {
            let part = if ty == BYTES16 {
                e.b.ins(Inst::Splat(BYTES16, c))
            } else {
                let lanes = e.b.cast(CastOp::Bitcast, ty.vec(32 / ty.bytes()), v);
                e.b.ins(Inst::Extract(lanes, 0))
            };
            let dt = e.at(d, n, ty.bytes() as i32);
            e.put(part, d);
            e.put(part, dt);
        });
        let one = self.b.block();
        let zero = self.b.i64(0);
        let k = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(k, one, &[], done, &[]);
        self.b.switch_to(one);
        self.put(c, d);
        self.b.jump(done, &[]);
        self.b.switch_to(large);
        let dt = self.at(d, n, 32);
        let back = self.b.i64(32);
        let limit = self.b.bin(BinOp::Sub, n, back);
        self.loop32(limit, &mut |e, i| {
            let q = e.b.addr(d, i, 1, 0);
            e.put(v, q);
        });
        self.put(v, dt);
        self.b.jump(done, &[]);
        self.b.switch_to(done);
        Inst::Nop
    }

    fn equal_bytes(&mut self, p: Value, q: Value, n: Value) -> Inst {
        let done = self.b.block();
        let r = self.b.f.add_param(done, Type::B1);
        let (large, small) = (self.b.block(), self.b.block());
        let (zero, yes, no) = (self.b.i64(0), self.b.iconst(Type::B1, 1), self.b.iconst(Type::B1, 0));
        self.at_least(n, 32, large, small);
        self.b.switch_to(small);
        self.small_sizes(n, done, &mut |e, ty| {
            let w = ty.bytes() as i32;
            let (pt, qt) = (e.at(p, n, w), e.at(q, n, w));
            let (a, c) = (e.get(ty, p), e.get(ty, pt));
            let (x, y) = (e.get(ty, q), e.get(ty, qt));
            let (x, y) = (e.b.bin(BinOp::Xor, a, x), e.b.bin(BinOp::Xor, c, y));
            let both = e.b.bin(BinOp::Or, x, y);
            let k = if ty == BYTES16 {
                let zeros = e.b.vconst(BYTES16, &[0; 16]);
                let m = e.b.cmp(Cc::Eq, both, zeros);
                let m = e.b.un(UnOp::MoveMask, m);
                let full = e.b.iconst(Type::I32, 0xffff);
                e.b.cmp(Cc::Eq, m, full)
            } else {
                let zero = e.b.iconst(ty, 0);
                e.b.cmp(Cc::Eq, both, zero)
            };
            e.b.jump(done, &[k]);
        });
        let one = self.b.block();
        let c = self.b.cmp(Cc::Ne, n, zero);
        self.b.br(c, one, &[], done, &[yes]);
        self.b.switch_to(one);
        let (a, c) = (self.get(Type::I8, p), self.get(Type::I8, q));
        let k = self.b.cmp(Cc::Eq, a, c);
        self.b.jump(done, &[k]);

        self.b.switch_to(large);
        let last = self.b.i64(32);
        let last = self.b.bin(BinOp::Sub, n, last);
        self.scan(p, q, last, &mut |e, _, _| e.b.jump(done, &[no]));
        self.b.jump(done, &[yes]);
        self.b.switch_to(done);
        self.copy(r)
    }

    fn scan(&mut self, p: Value, q: Value, last: Value, differ: &mut dyn FnMut(&mut Self, Value, Value)) {
        let (top, next, found, end) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        let zero = self.b.i64(0);
        self.b.jump(top, &[zero]);
        self.b.switch_to(top);
        let i = self.b.f.add_param(top, Type::I64);
        let (pi, qi) = (self.b.addr(p, i, 1, 0), self.b.addr(q, i, 1, 0));
        let (a, c) = (self.get(BYTES32, pi), self.get(BYTES32, qi));
        let m = self.b.cmp(Cc::Eq, a, c);
        let m = self.b.un(UnOp::MoveMask, m);
        let full = self.b.iconst(Type::I32, -1);
        let same = self.b.cmp(Cc::Eq, m, full);
        self.b.br(same, next, &[], found, &[]);
        self.b.switch_to(found);
        let m = self.b.un(UnOp::Not, m);
        differ(self, i, m);
        self.b.switch_to(next);
        let step = self.b.i64(32);
        let i = self.b.bin(BinOp::Add, i, step);
        let i = self.b.bin(BinOp::UMin, i, last);
        let more = self.b.cmp(Cc::Ne, last, i);
        let repeat = self.b.block();
        self.b.br(more, top, &[i], repeat, &[]);
        self.b.switch_to(repeat);
        let (pi, qi) = (self.b.addr(p, last, 1, 0), self.b.addr(q, last, 1, 0));
        let (a, c) = (self.get(BYTES32, pi), self.get(BYTES32, qi));
        let m = self.b.cmp(Cc::Eq, a, c);
        let m = self.b.un(UnOp::MoveMask, m);
        let same = self.b.cmp(Cc::Eq, m, full);
        let found = self.b.block();
        self.b.br(same, end, &[], found, &[]);
        self.b.switch_to(found);
        let m = self.b.un(UnOp::Not, m);
        differ(self, last, m);
        self.b.switch_to(end);
    }

    fn compare_bytes(&mut self, p: Value, q: Value, n: Value) -> Inst {
        let done = self.b.block();
        let r = self.b.f.add_param(done, Type::I32);
        let (large, small) = (self.b.block(), self.b.block());
        let equal = self.b.iconst(Type::I32, 0);
        self.at_least(n, 32, large, small);
        self.b.switch_to(large);
        let last = self.b.i64(32);
        let last = self.b.bin(BinOp::Sub, n, last);
        self.scan(p, q, last, &mut |e, i, m| {
            let k = e.b.un(UnOp::Ctz, m);
            let k = e.b.cast(CastOp::Zext, Type::I64, k);
            let k = e.b.bin(BinOp::Add, i, k);
            let (pk, qk) = (e.b.addr(p, k, 1, 0), e.b.addr(q, k, 1, 0));
            let v = e.byte_order(pk, qk);
            e.b.jump(done, &[v]);
        });
        self.b.jump(done, &[equal]);

        self.b.switch_to(small);
        let (zero, eight) = (self.b.i64(0), self.b.i64(8));
        let (top, words, bytes) = (self.b.block(), self.b.block(), self.b.block());
        self.b.jump(top, &[zero]);
        self.b.switch_to(top);
        let i = self.b.f.add_param(top, Type::I64);
        let end = self.b.bin(BinOp::Add, i, eight);
        let c = self.b.cmp(Cc::Ule, end, n);
        self.b.br(c, words, &[], bytes, &[i]);
        self.b.switch_to(words);
        let (pi, qi) = (self.b.addr(p, i, 1, 0), self.b.addr(q, i, 1, 0));
        let (a, c) = (self.get(Type::I64, pi), self.get(Type::I64, qi));
        let same = self.b.cmp(Cc::Eq, a, c);
        let found = self.b.block();
        self.b.br(same, top, &[end], found, &[]);
        self.b.switch_to(found);
        let (a, c) = (self.b.un(UnOp::Bswap, a), self.b.un(UnOp::Bswap, c));
        let below = self.b.cmp(Cc::Ult, a, c);
        let (neg, pos) = (self.b.iconst(Type::I32, -1), self.b.iconst(Type::I32, 1));
        let v = self.b.ins(Inst::Select(below, neg, pos));
        self.b.jump(done, &[v]);

        self.b.switch_to(bytes);
        let j = self.b.f.add_param(bytes, Type::I64);
        let c = self.b.cmp(Cc::Ult, j, n);
        let each = self.b.block();
        self.b.br(c, each, &[], done, &[equal]);
        self.b.switch_to(each);
        let (pj, qj) = (self.b.addr(p, j, 1, 0), self.b.addr(q, j, 1, 0));
        let v = self.byte_order(pj, qj);
        let one = self.b.i64(1);
        let next = self.b.bin(BinOp::Add, j, one);
        let same = self.b.cmp(Cc::Eq, v, equal);
        self.b.br(same, bytes, &[next], done, &[v]);
        self.b.switch_to(done);
        self.copy(r)
    }
    fn byte_order(&mut self, p: Value, q: Value) -> Value {
        let (a, c) = (self.get(Type::I8, p), self.get(Type::I8, q));
        let (a, c) = (self.b.cast(CastOp::Zext, Type::I32, a), self.b.cast(CastOp::Zext, Type::I32, c));
        self.b.bin(BinOp::Sub, a, c)
    }
}
