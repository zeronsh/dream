use dream_base::List;
use dream_interp::machine::{Host, Machine};
use dream_interp::val::{Limits, Outcome, Val};
use dream_ir::*;
use dream_opt::{Opts, optimize};

struct NoCalls;
impl Host for NoCalls {}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }
    fn pick<T: Copy>(&mut self, s: &[T]) -> T {
        s[self.below(s.len())]
    }
}

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const BUFFER: u32 = 64;

struct Gen<'a> {
    r: Rng,
    b: Builder<'a>,
    live: Vec<Value>,
    slots: Vec<(Slot, u32)>,
    renews: bool,
    pointers: Vec<(Value, u32)>,
    callees: Vec<(FuncId, Sig)>,
    budget: i32,
    fails: Option<Vec<Type>>,
    rets: Vec<Type>,
}

impl Gen<'_> {
    fn constant(&mut self, ty: Type) -> Value {
        if ty == Type::B1 {
            let v = self.r.below(2) as i64;
            return self.b.iconst(ty, v);
        }
        if ty == Type::F64 {
            let v = self.r.pick(&[0.0, -0.0, 1.0, -1.0, 0.5, 2.0, 3.7, 1e300, f64::INFINITY, -8.0]);
            return self.b.f64(v);
        }
        let w = ty.scalar_bits();
        let v = match self.r.below(8) {
            0 => 0,
            1 => 1,
            2 => -1,
            3 => 1i64 << self.r.below(w as usize),
            4 => (1i64 << self.r.below(w as usize)).wrapping_sub(1),
            5 => self.r.below(12) as i64,
            6 => i64::MIN >> (64 - w),
            _ => self.r.next() as i64 >> self.r.below(64),
        };
        self.b.iconst(ty, v)
    }
    fn value(&mut self, ty: Type) -> Value {
        if self.r.chance(25) {
            return self.constant(ty);
        }
        let start = self.live.len().saturating_sub(if self.r.chance(70) { 8 } else { 1000 });
        let have: Vec<Value> = self.live[start..].iter().copied().filter(|v| self.b.f.ty(*v) == ty).collect();
        if !have.is_empty() && self.r.chance(92) {
            return self.r.pick(&have);
        }
        let ints: Vec<Value> = self.live.iter().copied().filter(|v| INTS.contains(&self.b.f.ty(*v))).collect();
        if ints.is_empty() || ty == Type::F64 {
            return self.constant(ty);
        }
        let v = self.r.pick(&ints);
        self.convert(v, ty)
    }
    fn convert(&mut self, v: Value, ty: Type) -> Value {
        let (a, b) = (self.b.f.ty(v).scalar_bits(), ty.scalar_bits());
        if a == b {
            v
        } else if a > b {
            self.b.cast(CastOp::Trunc, ty, v)
        } else {
            let op = if self.r.chance(50) { CastOp::Zext } else { CastOp::Sext };
            self.b.cast(op, ty, v)
        }
    }
    fn int(&mut self) -> Type {
        self.r.pick(&[Type::I32, Type::I64, Type::I64, Type::I32, Type::I8, Type::I16])
    }
    fn push(&mut self, v: Value) {
        self.live.push(v);
    }
    fn condition(&mut self) -> Value {
        let ty = self.int();
        match self.r.below(6) {
            0 => self.value(Type::B1),
            1 => {
                let (a, b) = (self.value(Type::B1), self.value(Type::B1));
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]);
                self.b.bin(op, a, b)
            }
            2 => {
                let a = self.value(Type::B1);
                self.b.un(UnOp::Not, a)
            }
            3 => {
                let x = self.value(ty);
                let (a, b) = (self.constant(ty), self.constant(ty));
                let (c1, c2) = (self.r.pick(Cc::ALL), self.r.pick(Cc::ALL));
                let (p, q) = (self.b.cmp(c1, x, a), self.b.cmp(c2, x, b));
                let op = self.r.pick(&[BinOp::And, BinOp::Or]);
                self.b.bin(op, p, q)
            }
            _ => {
                let (a, b) = (self.value(ty), self.value(ty));
                let cc = self.r.pick(Cc::ALL);
                self.b.cmp(cc, a, b)
            }
        }
    }
    fn pure(&mut self) {
        let ty = self.int();
        let w = ty.scalar_bits() as i64;
        let v = match self.r.below(23) {
            0..=7 => {
                let op = self.r.pick(&BinOp::ALL.iter().copied().filter(|o| !o.is_float() && !o.is_div()).collect::<Vec<_>>());
                let (a, b) = (self.value(ty), self.value(ty));
                self.b.bin(op, a, b)
            }
            8 => {
                let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                let a = self.value(ty);
                let k = match self.r.below(4) {
                    0 => 1 << self.r.below(w as usize),
                    1 => self.r.pick(&[3, 5, 7, 10, 100, 25, 12, 60, 127]),
                    2 => self.r.next() as i64 >> self.r.below(63),
                    _ => -(self.r.pick(&[3, 5, 7, 10, 100, 2, 8])),
                };
                let k = if k == 0 || k << (64 - w) >> (64 - w) == 0 || (k << (64 - w) >> (64 - w) == -1) { 6 } else { k };
                let b = self.b.iconst(ty, k);
                self.b.bin(op, a, b)
            }
            9 => {
                let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                let (a, b) = (self.value(ty), self.value(ty));
                let one = self.b.iconst(ty, 1);
                let half = self.b.bin(BinOp::LShr, b, one);
                let b = self.b.bin(BinOp::Or, half, one);
                self.b.bin(op, a, b)
            }
            10 | 11 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev]);
                let a = self.value(ty);
                self.b.un(op, a)
            }
            12 => {
                let from = self.int();
                let a = self.value(from);
                self.convert(a, ty)
            }
            13 | 14 => self.condition(),
            15 => {
                let c = self.condition();
                let (a, b) = (self.value(ty), self.value(ty));
                self.b.ins(Inst::Select(c, a, b))
            }
            16 => {
                let (a, b) = (self.value(ty), self.value(ty));
                let cc = self.r.pick(Cc::ALL);
                let c = self.b.cmp(cc, a, b);
                let n = self.b.un(UnOp::Neg, a);
                let (x, y) = self.r.pick(&[(a, b), (b, a), (a, n), (n, a)]);
                self.b.ins(Inst::Select(c, x, y))
            }
            17 => {
                let a = self.value(ty);
                let k = self.r.below(w as usize) as i64;
                let (n, m) = (self.b.iconst(ty, k), self.b.iconst(ty, w - k));
                let (l, r) = (self.b.bin(BinOp::Shl, a, n), self.b.bin(BinOp::LShr, a, m));
                self.b.bin(BinOp::Or, l, r)
            }
            18 => {
                let (a, n) = (self.value(ty), self.value(ty));
                let m = self.b.un(UnOp::Neg, n);
                let (l, r) = (self.b.bin(BinOp::Shl, a, n), self.b.bin(BinOp::LShr, a, m));
                self.b.bin(BinOp::Or, r, l)
            }
            19 => {
                let ty = self.r.pick(&[Type::I16, Type::I32, Type::I64]);
                let a = self.value(ty);
                let n = ty.bytes() as i64;
                let mut acc = Value::NONE;
                for k in 0..n {
                    let s = self.b.iconst(ty, k * 8);
                    let m = self.b.iconst(ty, 255);
                    let t = self.b.iconst(ty, (n - 1 - k) * 8);
                    let x = self.b.bin(BinOp::LShr, a, s);
                    let x = self.b.bin(BinOp::And, x, m);
                    let x = self.b.bin(BinOp::Shl, x, t);
                    acc = if acc.is_none() { x } else { self.b.bin(BinOp::Or, acc, x) };
                }
                acc
            }
            20 => {
                let (a, b) = (self.value(Type::I64), self.value(Type::I64));
                let signed = self.r.chance(50);
                let (l, h) = self.b.ins2(Inst::MulWide(signed, a, b));
                self.push(l);
                h
            }
            21 => {
                let (a, b, c) = (self.value(Type::I64), self.value(Type::I64), self.value(Type::B1));
                let subtracts = self.r.chance(50);
                let (l, h) = self.b.ins2(Inst::Carry(subtracts, a, b, c));
                self.push(l);
                h
            }
            _ => {
                let (a, b) = (self.value(ty), self.value(ty));
                let op = self.r.pick(CkOp::ALL);
                let (l, h) = self.b.ins2(Inst::Ovf(op, a, b));
                self.push(l);
                h
            }
        };
        self.push(v);
    }
    fn float(&mut self) {
        let (a, b) = (self.value(Type::F64), self.value(Type::F64));
        let v = match self.r.below(6) {
            0 => {
                let ty = self.r.pick(&[Type::I32, Type::I64]);
                let x = self.value(ty);
                let op = self.r.pick(&[CastOp::SiToFp, CastOp::UiToFp]);
                self.b.cast(op, Type::F64, x)
            }
            1 => {
                let ty = self.int();
                let op = self.r.pick(&[CastOp::FpToSi, CastOp::FpToUi]);
                self.b.cast(op, ty, a)
            }
            2 => {
                let cc = self.r.pick(Fcc::ALL);
                let c = self.b.ins(Inst::Fcmp(cc, a, b));
                let (x, y) = self.r.pick(&[(a, b), (b, a)]);
                self.push(c);
                self.b.ins(Inst::Select(c, x, y))
            }
            3 => {
                let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound]);
                self.b.un(op, a)
            }
            _ => {
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax, BinOp::FCopysign]);
                self.b.bin(op, a, b)
            }
        };
        self.push(v);
    }
    fn vector(&mut self) {
        let ty = Type::I32.vec(4);
        let (a, b) = (self.value(Type::I32), self.value(Type::I32));
        let x = self.b.ins(Inst::Splat(ty, a));
        let k: Vec<u8> = (0..16).map(|_| self.r.pick(&[0, 0, 1, 255, 7])).collect();
        let k = self.b.vconst(ty, &k);
        let op = self.r.pick(&[BinOp::Add, BinOp::Mul, BinOp::Xor, BinOp::UMax, BinOp::Shl, BinOp::And, BinOp::Sub]);
        let y = self.b.bin(op, x, k);
        let l = self.r.below(4) as u8;
        let y = self.b.ins(Inst::Insert(y, b, l));
        let y = if self.r.chance(50) {
            let idx: Box<[u8]> = (0..4).map(|_| self.r.below(8) as u8).collect();
            let c = self.b.f.consts.push(idx);
            self.b.ins(Inst::Shuffle(y, x, c))
        } else {
            let c = self.b.cmp(Cc::Slt, x, y);
            self.b.ins(Inst::Select(c, y, k))
        };
        let v = if self.r.chance(50) {
            let l = self.r.below(4) as u8;
            self.b.ins(Inst::Extract(y, l))
        } else {
            let op = self.r.pick(&[RedOp::Add, RedOp::Xor, RedOp::UMin]);
            self.b.ins(Inst::Reduce(op, y))
        };
        self.push(v);
    }
    fn place(&mut self, bytes: u32) -> (Value, i32) {
        let k = self.r.below(self.slots.len() + self.pointers.len());
        let is_plain = self.renews && k < self.slots.len() && k % 2 == 0;
        let (p, size) = if k < self.slots.len() {
            let (s, size) = self.slots[k];
            let off = if self.r.chance(30) { self.r.below(size as usize / 2) as u32 & !7 } else { 0 };
            (self.b.ins(Inst::SlotAddr(s, off as i32)), size - off)
        } else {
            self.pointers[k - self.slots.len()]
        };
        if !is_plain && self.r.chance(35) {
            let i = self.value(Type::I64);
            let m = self.b.i64((size / bytes) as i64 - 1);
            let i = self.b.bin(BinOp::And, i, m);
            return (self.b.addr(p, i, bytes, 0), 0);
        }
        let off = self.r.below((size / bytes) as usize) as u32 * bytes;
        if self.r.chance(30) { (self.b.addr(p, Value::NONE, 1, off as i32), 0) } else { (p, off as i32) }
    }
    fn renew(&mut self) {
        let (s, size) = self.r.pick(&self.slots.clone());
        let d = self.b.ins(Inst::SlotAddr(s, 0));
        let (v, n) = (self.constant(Type::I8), self.b.i64(size as i64));
        self.b.emit(Inst::MemSet(d, v, n, 0));
    }
    fn memory(&mut self) {
        if self.renews && self.r.chance(35) {
            return self.renew();
        }
        let ty = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::I64, Type::F64, Type::B1, Type::I64, Type::I32]);
        match self.r.below(12) {
            0..=4 => {
                let (p, o) = self.place(ty.bytes());
                if ty == Type::B1 {
                    let v = self.b.ins(Inst::Load(Type::I8, p, o, Mem::align(1)));
                    return self.push(v);
                }
                let v = self.b.ins(Inst::Load(ty, p, o, Mem::align(1)));
                self.push(v);
            }
            5..=9 => {
                let v = self.value(ty);
                let (p, o) = self.place(ty.bytes());
                self.b.emit(Inst::Store(v, p, o, Mem::align(1)));
            }
            10 => {
                let n = self.r.pick(&[8, 16, 16, 24, 32]);
                let (a, b) = (self.r.below(self.slots.len()), self.r.below(self.slots.len()));
                if a == b || self.slots[a].1 < n || self.slots[b].1 < n {
                    return;
                }
                let (d, s) = (self.b.ins(Inst::SlotAddr(self.slots[a].0, 0)), self.b.ins(Inst::SlotAddr(self.slots[b].0, 0)));
                let n = self.b.i64(n as i64);
                let op = if self.r.chance(70) { Inst::MemCopy(d, s, n, 0) } else { Inst::MemMove(d, s, n, 0) };
                self.b.emit(op);
            }
            _ => {
                let (s, size) = self.r.pick(&self.slots.clone());
                let d = self.b.ins(Inst::SlotAddr(s, 0));
                let v = if self.r.chance(50) { self.constant(Type::I8) } else { self.value(Type::I8) };
                let n = self.b.i64(self.r.pick(&[size as i64, 8, 4]));
                self.b.emit(Inst::MemSet(d, v, n, 0));
            }
        }
    }
    fn checks(&mut self) {
        let ty = self.r.pick(&[Type::I32, Type::I64]);
        match self.r.below(5) {
            0 => {
                let c = self.condition();
                let d = self.condition();
                let c = self.b.bin(BinOp::Or, c, d);
                let code = self.r.pick(&[TrapCode::Bounds, TrapCode::Assert]);
                self.b.emit(Inst::Check(c, code));
            }
            1 => {
                let x = self.value(ty);
                let k = self.b.iconst(ty, 15);
                let y = self.b.bin(BinOp::And, x, k);
                let cc = self.b.cmp(Cc::Sle, y, k);
                self.b.emit(Inst::Assume(cc));
                self.push(y);
            }
            _ => {
                let a = self.value(ty);
                let s = self.b.iconst(ty, self.r.pick(&[0, 8, 24, 40, 50]) & (ty.scalar_bits() as i64 - 1));
                let a = self.b.bin(BinOp::AShr, a, s);
                let b = self.constant(ty);
                let b = self.b.bin(BinOp::AShr, b, s);
                let op = self.r.pick(CkOp::ALL);
                let v = self.b.ins(Inst::Ck(op, a, b));
                self.push(v);
            }
        }
    }
    fn call(&mut self) {
        if self.callees.is_empty() {
            return;
        }
        let k = self.r.below(self.callees.len());
        let (id, sig) = self.callees[k].clone();
        let mut args = vec![];
        for p in &sig.params {
            if p.ty.is_ptr() {
                let used = self.slots.iter().enumerate().filter(|(k, s)| s.1 >= BUFFER && !(self.renews && k % 2 == 0)).map(|(_, s)| s.0).collect::<Vec<_>>();
                let v = if self.r.chance(70) || self.pointers.is_empty() {
                    let s = self.r.pick(&used);
                    self.b.ins(Inst::SlotAddr(s, 0))
                } else {
                    self.pointers[0].0
                };
                args.push(v);
            } else {
                args.push(self.value(p.ty));
            }
        }
        if let Some(errs) = &sig.errs {
            let (ok, err, join) = (self.b.block(), self.b.block(), self.b.block());
            let extra = self.value(Type::I64);
            let l = self.b.list(&args);
            let (ok_t, err_t) = (self.b.target(ok, &[]), self.b.target(err, &[extra]));
            self.b.term(Term::Invoke { callee: Callee::Func(id), args: l, ok: ok_t, err: err_t });
            self.b.switch_to(ok);
            let r: Vec<Value> = sig.rets.iter().map(|t| self.b.f.add_param(ok, *t)).collect();
            self.b.jump(join, &[r[0]]);
            self.b.switch_to(err);
            let e: Vec<Value> = errs.iter().map(|t| self.b.f.add_param(err, *t)).collect();
            let x = self.b.f.add_param(err, Type::I64);
            if self.fails.is_some() && self.r.chance(40) {
                self.b.fail(&[e[0]]);
            } else {
                let y = self.b.bin(BinOp::Add, e[0], x);
                self.b.jump(join, &[y]);
            }
            self.b.switch_to(join);
            let v = self.b.f.add_param(join, Type::I64);
            self.push(v);
        } else {
            let r = self.b.call(Callee::Func(id), &sig.rets, &args);
            self.live.extend(r);
        }
    }
    fn branch(&mut self, depth: u32) {
        let ty = self.int();
        let join = self.b.block();
        let n = self.r.below(3);
        let tys: Vec<Type> = (0..n).map(|_| self.r.pick(&[ty, Type::I64, Type::B1])).collect();
        let arms: Vec<Block> = if self.r.chance(25) {
            let ty = self.r.pick(&[Type::I32, Type::I64, Type::I8]);
            let v = self.value(ty);
            let k = self.b.iconst(ty, 7);
            let v = self.b.bin(BinOp::And, v, k);
            let arms: Vec<Block> = (0..3 + self.r.below(3)).map(|_| self.b.block()).collect();
            let cases: Vec<(i64, Target)> = arms[1..].iter().enumerate().map(|(k, b)| (k as i64, Target { block: *b, args: List::EMPTY })).collect();
            let cases = self.b.f.cases.extend(cases);
            self.b.term(Term::Switch { val: v, cases, default: Target { block: arms[0], args: List::EMPTY } });
            arms
        } else {
            let c = self.condition();
            let (t, e) = (self.b.block(), self.b.block());
            self.b.br(c, t, &[], e, &[]);
            vec![t, e]
        };
        let mark = self.live.len();
        for b in arms {
            self.b.switch_to(b);
            if self.r.chance(70) {
                self.body(depth + 1, 4);
            }
            if self.r.chance(8) {
                self.finish();
            } else {
                let args: Vec<Value> = tys.iter().map(|t| self.value(*t)).collect();
                self.b.jump(join, &args);
            }
            self.live.truncate(mark);
        }
        self.b.switch_to(join);
        for t in tys {
            let v = self.b.f.add_param(join, t);
            self.push(v);
        }
    }
    fn looped(&mut self, depth: u32) {
        let (head, body, exit) = (self.b.block(), self.b.block(), self.b.block());
        let ity = self.r.pick(&[Type::I64, Type::I32]);
        let ty = self.int();
        let zero = self.b.iconst(ity, 0);
        let (a, c) = (self.value(ty), self.value(Type::I64));
        let limit = if self.r.chance(50) {
            self.b.iconst(ity, self.r.below(9) as i64)
        } else {
            let v = self.value(ity);
            let k = self.b.iconst(ity, 7);
            self.b.bin(BinOp::And, v, k)
        };
        self.b.jump(head, &[zero, a, c]);
        let i = self.b.f.add_param(head, ity);
        let x = self.b.f.add_param(head, ty);
        let y = self.b.f.add_param(head, Type::I64);
        self.b.switch_to(head);
        let mark = self.live.len();
        self.live.extend([i, x, y]);
        let cc = self.r.pick(&[Cc::Slt, Cc::Ult, Cc::Ne]);
        let go = self.b.cmp(cc, i, limit);
        self.b.br(go, body, &[], exit, &[]);
        self.b.switch_to(body);
        self.body(depth + 1, 5);
        let one = self.b.iconst(ity, 1);
        let next = if self.r.chance(50) { self.b.ins(Inst::Ck(CkOp::SAdd, i, one)) } else { self.b.bin(BinOp::Add, i, one) };
        let (nx, ny) = (self.value(ty), self.value(Type::I64));
        if self.r.chance(20) {
            let c = self.condition();
            self.b.br(c, exit, &[], head, &[next, nx, ny]);
        } else {
            self.b.jump(head, &[next, nx, ny]);
        }
        self.live.truncate(mark);
        self.live.extend([i, x, y]);
        self.b.switch_to(exit);
    }
    fn body(&mut self, depth: u32, max: usize) {
        for _ in 0..1 + self.r.below(max) {
            self.budget -= 1;
            if self.budget < 0 {
                return;
            }
            match self.r.below(22) {
                0..=8 => self.pure(),
                9 => self.float(),
                10..=13 => self.memory(),
                14 | 15 => self.checks(),
                16 | 17 if depth < 4 => self.branch(depth),
                18 if depth < 3 => self.looped(depth),
                19 => self.call(),
                20 => self.vector(),
                _ => self.pure(),
            }
        }
    }
    fn finish(&mut self) {
        if self.fails.is_some() && self.r.chance(30) {
            let v = self.value(Type::I64);
            return self.b.fail(&[v]);
        }
        if self.r.chance(4) {
            return self.b.term(Term::Trap(TrapCode::Panic));
        }
        let mut acc = self.value(Type::I64);
        for _ in 0..4 {
            let ty = self.int();
            let v = self.value(ty);
            let v = self.convert(v, Type::I64);
            let k = self.b.i64(0x9e3779b1);
            let m = self.b.bin(BinOp::Mul, acc, k);
            acc = self.b.bin(BinOp::Xor, m, v);
        }
        let mut r = vec![acc];
        for k in 1..self.rets.len() {
            let v = self.value(self.rets[k]);
            r.push(v);
        }
        self.b.ret(&r);
    }
}

fn generate(seed: u64, slots: &[u32], renews: bool) -> Module {
    let mut m = Module::default();
    let mut r = Rng(seed);
    let count = 1 + r.below(4);
    let mut callees: Vec<(FuncId, Sig)> = vec![];
    for k in 0..count {
        let last = k + 1 == count;
        let params: Vec<Param> = if last {
            [Type::I64, Type::I64, Type::I32, Type::F64, Type::PTR].map(Param::new).to_vec()
        } else {
            let mut p: Vec<Param> = (0..r.below(4)).map(|_| Param::new(r.pick(&[Type::I64, Type::I32, Type::I8, Type::B1, Type::F64]))).collect();
            if r.chance(60) {
                let mut q = Param::new(Type::PTR);
                if r.chance(50) {
                    q.flags |= Param::NOALIAS;
                    q.deref = BUFFER;
                }
                p.push(q);
            }
            p
        };
        let errs = (!last && r.chance(30)).then(|| vec![Type::I64]);
        let rets = if last || r.chance(70) { vec![Type::I64] } else { vec![Type::I64, Type::I32] };
        let sig = Sig { params, rets: rets.clone(), errs: errs.clone(), conv: Conv::Dream };
        let attrs = FuncAttrs { export: last, ..FuncAttrs::default() };
        let id = m.declare(format!("f{k}"), sig.clone(), attrs);
        let mut f = Function { sig: sig.clone(), attrs, ..Function::default() };
        let mut b = Builder::start(&mut f);
        let slots: Vec<(Slot, u32)> = slots.iter().enumerate().map(|(k, s)| (b.slot(*s, if renews && *s < BUFFER && k % 3 != 0 { 32 } else { 16 }), *s)).collect();
        let init = b.iconst(Type::I8, 0);
        for (s, n) in slots.iter().filter(|_| !renews || r.chance(30)) {
            let p = b.ins(Inst::SlotAddr(*s, 0));
            let n = b.i64(*n as i64);
            b.emit(Inst::MemSet(p, init, n, 0));
        }
        let live: Vec<Value> = b.f.blocks[Function::ENTRY].params.iter().copied().filter(|v| !b.f.ty(*v).is_ptr()).collect();
        let pointers = b.f.blocks[Function::ENTRY].params.iter().copied().filter(|v| b.f.ty(*v).is_ptr()).map(|v| (v, BUFFER)).collect();
        let budget = 10 + r.below(50) as i32;
        let mut g = Gen { r: Rng(r.next()), b, live, slots, renews, pointers, callees: callees.clone(), budget, fails: errs, rets };
        g.body(0, 30);
        g.finish();
        m.define(id, f);
        callees.push((id, sig));
    }
    m
}

fn run(m: &Module, f: FuncId, args: &[u64; 4], data: &[u8]) -> (Outcome, Vec<u8>, Vec<u8>, bool) {
    let limits = Limits { fuel: 1 << 20, memory: 1 << 24, depth: 64, ..Limits::default() };
    let mut machine = Machine::with(m, limits, Box::new(NoCalls)).unwrap();
    let p = machine.buffer(data, 16).unwrap();
    let a = [Val::i64(args[0] as i64), Val::i64(args[1] as i64), Val::i32(args[2] as i32), Val::f64(f64::from_bits(args[3])), p];
    let r = machine.call(f, &a);
    let (bytes, undef) = machine.read(p, data.len() as u64).unwrap();
    (r, bytes, undef, machine.mem.loaded_undefined)
}

fn agree(a: &Val, b: &Val) -> bool {
    if a.ty != b.ty {
        return false;
    }
    (0..a.ty.lanes()).all(|i| {
        let u = a.lane_undef(i);
        let nan = dream_interp::sem::is_nan(a.ty, a.lane(i)) && dream_interp::sem::is_nan(b.ty, b.lane(i));
        nan || (a.lane(i) ^ b.lane(i)) & !u == 0 && b.lane_undef(i) & !u == 0
    })
}

fn same_bytes(a: &[u8], b: &[u8], undef: &[u8]) -> bool {
    let nan = |w: &[u8]| f64::from_le_bytes(w.try_into().unwrap()).is_nan();
    a.chunks(8).zip(b.chunks(8)).zip(undef.chunks(8)).all(|((a, b), u)| nan(a) && nan(b) || a.iter().zip(b).zip(u).all(|((a, b), u)| (a ^ b) & !u == 0))
}

fn compare(before: &Module, after: &Module, seed: u64) -> Result<bool, String> {
    let mut r = Rng(seed ^ 0xabcdef);
    let f = FuncId(before.decls.len() as u32 - 1);
    let mut conclusive = false;
    for _ in 0..6 {
        let edge = |r: &mut Rng| r.pick(&[0, 1, 2, 7, u64::MAX, 1 << 63, 1 << 31, 0xffff_ffff, 100]);
        let args = [0; 4].map(|_: u64| if r.chance(50) { edge(&mut r) } else { r.next() >> r.below(64) });
        let data: Vec<u8> = (0..BUFFER).map(|_| if r.chance(50) { 0 } else { r.next() as u8 }).collect();
        let (x, mx, ux, reads_what_nothing_wrote) = run(before, f, &args, &data);
        if x.is_ub() || x.is_inconclusive() {
            continue;
        }
        let (y, my, ..) = run(after, f, &args, &data);
        if reads_what_nothing_wrote && matches!(&y, Outcome::UndefinedBehaviour(why) if A_CHOICE_MAY_BECOME.iter().any(|w| why.starts_with(w))) {
            continue;
        }
        conclusive = true;
        let same = match (&x, &y) {
            (Outcome::Returned(p), Outcome::Returned(q)) => p.iter().zip(q).all(|(p, q)| agree(p, q)) && same_bytes(&mx, &my, &ux),
            (Outcome::Failed(p), Outcome::Failed(q)) => p.iter().zip(q).all(|(p, q)| agree(p, q)),
            (Outcome::Trapped(p, _), Outcome::Trapped(q, _)) => p == q,
            _ => false,
        };
        if !same {
            return Err(format!("args {args:x?}\nbefore: {x:?}\nafter:  {y:?}\nmemory before {mx:x?}\nmemory after  {my:x?}"));
        }
    }
    Ok(conclusive)
}

fn check(seed: u64, stepwise: bool) -> Result<bool, String> {
    let before = generate(seed, &[BUFFER, 16, 32], false);
    verify::module(&before).map_err(|e| format!("generator: {e}"))?;
    let step = |m: &Module, id: FuncId, pass: &str, a: &Function, b: &Function| {
        let (mut x, mut y) = (m.clone(), m.clone());
        x.bodies[id] = Some(a.clone());
        y.bodies[id] = Some(b.clone());
        compare(&x, &y, seed).map(|_| ()).map_err(|e| format!("{pass}: {e}"))
    };
    let mut opts = Opts { verify: true, ..Opts::from_env() };
    if stepwise {
        opts.validate = Some(&step);
    }
    let mut after = before.clone();
    optimize(&mut after, &opts);
    verify::module(&after).map_err(|e| format!("result: {e}"))?;
    compare(&before, &after, seed).map_err(|e| format!("{e}\n{before}\n=====\n{after}"))
}

#[test]
fn optimized_programs_behave_the_same() {
    let var = |n: &str| std::env::var(n).ok().and_then(|s| s.parse::<u64>().ok());
    if let Some(seed) = var("DREAM_FUZZ_SEED") {
        if let Err(e) = check(seed, true) {
            panic!("seed {seed}: {e}");
        }
        return;
    }
    let n = var("DREAM_FUZZ").unwrap_or(600);
    let from = var("DREAM_FUZZ_FROM").unwrap_or(0);
    let results = dream_base::par::par_map(n as usize, 8, |k| {
        let seed = from + k as u64;
        std::panic::catch_unwind(|| check(seed, false)).unwrap_or_else(|e| Err(e.downcast_ref::<String>().cloned().unwrap_or_default()))
    });
    let bad: Vec<_> = results.iter().enumerate().filter(|r| r.1.is_err()).collect();
    if let Some((k, Err(e))) = bad.first() {
        panic!("{} of {n} programs differ, first: DREAM_FUZZ_SEED={}\n{e}\nseeds: {:?}", bad.len(), from + *k as u64, bad.iter().map(|b| from + b.0 as u64).take(20).collect::<Vec<_>>());
    }
    let conclusive = results.iter().filter(|r| matches!(r, Ok(true))).count();
    assert!(conclusive * 10 > n as usize * 7, "only {conclusive} of {n} programs were conclusive");
}

const A_CHOICE_MAY_BECOME: [&str; 3] = ["branch on an uninitialized value", "switch on an uninitialized value", "check of an uninitialized value"];
const MANY_SLOTS: [u32; 9] = [16, BUFFER, 16, 32, 16, BUFFER, 32, 16, 8];

#[test]
fn slots_that_share_a_place_never_meet() {
    let var = |n: &str, usual: u64| std::env::var(n).ok().and_then(|s| s.parse::<u64>().ok()).unwrap_or(usual);
    let (n, from) = (var("DREAM_FUZZ", 6000), var("DREAM_FUZZ_FROM", 0));
    let opts = Opts { verify: true, cpu: dream_cpu::CpuName::WASM.get(), ..Opts::from_env() };
    let results = dream_base::par::par_map(n as usize, 8, |k| {
        let seed = from + k as u64;
        let before = generate(seed, &MANY_SLOTS, true);
        verify::module(&before).map_err(|e| format!("generator: {e}"))?;
        let (mut alone, mut whole) = (before.clone(), before.clone());
        dream_opt::optimize_with(&mut alone, &opts, &[dream_opt::pass_named("share-homes").unwrap()]);
        optimize(&mut whole, &opts);
        let places = |m: &Module| m.bodies.iter().flatten().map(|f| f.slots.len()).sum::<usize>();
        for m in [&alone, &whole] {
            verify::module(m).map_err(|e| format!("result: {e}"))?;
            compare(&before, m, seed).map_err(|e| format!("DREAM_FUZZ_FROM={seed} DREAM_FUZZ=1\n{e}\n{before}\n=====\n{m}"))?;
        }
        Ok((places(&before) - places(&alone), compare(&before, &alone, seed)?))
    });
    let bad: Vec<&String> = results.iter().filter_map(|r: &Result<_, String>| r.as_ref().err()).collect();
    assert!(bad.is_empty(), "{} of {n} programs differ, first: {}", bad.len(), bad[0]);
    let shared = results.iter().flatten().filter(|r| r.0 > 0 && r.1).count();
    assert!(n < 100 || shared * 4 > n as usize, "only {shared} of {n} programs were conclusive and share a place");
}
