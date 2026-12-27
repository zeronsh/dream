use super::*;

const WIDE_INTS: [Type; 2] = [Type::I64, Type::I32];

impl Gen<'_> {
    pub(super) fn fresh_load(&mut self, ty: Type) -> Option<Value> {
        let r = self.region(false, ty.bytes())?;
        let (p, off, align, valid) = self.place(r, ty.bytes(), ty.bytes());
        let m = self.mem_attr(r, align, valid, true);
        Some(self.raw(Inst::Load(ty, p, off, m)))
    }
    pub(super) fn operand(&mut self, ty: Type) -> Value {
        match self.r.below(10) {
            0..=2 if ty.is_vector() && ty.scalar_bytes() >= 4 && self.r.chance(30) => {
                let x = self.fresh_load(ty.scalar()).unwrap_or_else(|| self.val(ty.scalar()));
                self.raw(Inst::Splat(ty, x))
            }
            0..=2 if ty.scalar() != Type::B1 => self.fresh_load(ty).unwrap_or_else(|| self.val(ty)),
            3 | 4 => self.constant(ty),
            _ => self.val(ty),
        }
    }
    fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        self.raw(Inst::Bin(op, a, b))
    }
    pub(super) fn keep(&mut self, v: Value) {
        self.vals.push((self.f.ty(v), v));
    }
    fn mask_operand(&mut self, ty: Type) -> Value {
        let bits = ty.scalar_bits();
        match self.r.below(7) {
            0 | 1 => {
                let one = self.iconst(ty, 1);
                let n = self.val(ty);
                self.bin(BinOp::Shl, one, n)
            }
            2 => {
                let k = self.r.below(bits as usize);
                self.iconst(ty, 1i64 << k)
            }
            3 => {
                let k = self.r.below(bits as usize);
                self.iconst(ty, ((1u64 << k) - 1) as i64)
            }
            4 => {
                let k = self.r.pick(&[0x7f, 0x80, 0xff, 0x100, 0x7fff, 0xffff, 0x1_0000, 0x7fff_ffff, 0x8000_0000, 0xffff_ffff, -2, -128, -129, -0x8000_0000]);
                self.iconst(ty, k)
            }
            _ => self.operand(ty),
        }
    }
    fn compared(&mut self) -> Value {
        let cc = self.r.pick(Cc::ALL);
        match self.r.below(9) {
            8 => {
                let ty = if self.r.chance(60) { Type::I64 } else { self.int_ty() };
                let k = self.r.pick(&[0x7f, 0x80, 0xff, 0x8000, 0xffff, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_ffff, -0x8000_0000]);
                let (x, k) = (self.operand(ty), self.iconst(ty, k));
                let op = self.r.pick(&[BinOp::And, BinOp::And, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Add]);
                let v = self.bin(op, x, k);
                let (z, cc) = (self.iconst(ty, 0), self.r.pick(&[Cc::Slt, Cc::Sge, Cc::Sgt, Cc::Sle]));
                self.raw(Inst::Cmp(cc, v, z))
            }
            0 => {
                let (a, b) = (self.val(Type::B1), self.val(Type::B1));
                self.raw(Inst::Cmp(cc, a, b))
            }
            1 | 2 => {
                let ty = self.int_ty();
                let (x, y) = (self.operand(ty), self.mask_operand(ty));
                let v = self.bin(BinOp::And, x, y);
                let z = self.iconst(ty, 0);
                let cc = if self.r.chance(70) { self.r.pick(&[Cc::Eq, Cc::Ne]) } else { cc };
                self.raw(Inst::Cmp(cc, v, z))
            }
            3 => {
                let ty = self.int_ty();
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Add]);
                let (x, y) = (self.operand(ty), self.operand(ty));
                let v = self.bin(op, x, y);
                if self.r.chance(50) {
                    self.keep(v);
                }
                let z = self.iconst(ty, 0);
                self.raw(Inst::Cmp(cc, v, z))
            }
            4 => {
                let ty = self.int_ty();
                let x = self.operand(ty);
                let k = self.r.pick(&[0, 1, -1, 127, -128, 128, 255, 256, 32767, 0x7fff_fffe, 0x7fff_ffff]);
                let k = self.iconst(ty, k);
                let (a, b) = if self.r.chance(20) { (k, x) } else { (x, k) };
                self.raw(Inst::Cmp(cc, a, b))
            }
            _ => {
                let ty = self.int_ty();
                let (x, y) = (self.operand(ty), self.operand(ty));
                self.raw(Inst::Cmp(cc, x, y))
            }
        }
    }
    fn condition(&mut self, depth: usize) -> Value {
        match self.r.below(if depth < 2 { 14 } else { 9 }) {
            0..=3 => self.compared(),
            4 | 5 if self.c.floats => {
                let ty = self.r.pick(&[Type::F32, Type::F64]);
                let x = self.operand(ty);
                let y = if self.r.chance(15) { x } else { self.operand(ty) };
                let cc = self.r.pick(Fcc::ALL);
                self.raw(Inst::Fcmp(cc, x, y))
            }
            6 => {
                let ty = self.int_ty();
                let mut x = self.operand(ty);
                if self.r.chance(75) {
                    let op = self.r.pick(&[BinOp::LShr, BinOp::AShr]);
                    let n = if self.r.chance(50) { self.operand(ty) } else { let k = self.r.below(ty.scalar_bits() as usize); self.iconst(ty, k as i64) };
                    x = self.bin(op, x, n);
                }
                self.raw(Inst::Cast(CastOp::Trunc, Type::B1, x))
            }
            7 => {
                let ty = self.int_ty();
                let x = self.operand(ty);
                let y = if self.r.chance(30) { let k = self.r.pick(&[1, -1, 2, 127, 128, -128, -129, 0x7fff_ffff, -0x8000_0000]); self.iconst(ty, k) } else { self.operand(ty) };
                let op = self.r.pick(CkOp::ALL);
                let (v, o) = self.b().ins2(Inst::Ovf(op, x, y));
                if self.r.chance(50) {
                    self.keep(v);
                }
                o
            }
            8 => {
                let k = self.r.below(2) as i64;
                self.iconst(Type::B1, k)
            }
            9 | 10 => {
                let c = self.condition(depth + 1);
                if self.r.chance(50) {
                    return self.raw(Inst::Un(UnOp::Not, c));
                }
                let one = self.iconst(Type::B1, 1);
                self.bin(BinOp::Xor, c, one)
            }
            11 | 12 => {
                let (x, y) = (self.condition(depth + 1), self.condition(depth + 1));
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot]);
                self.bin(op, x, y)
            }
            _ => self.compared_bytes().unwrap_or_else(|| self.compared()),
        }
    }
    fn compared_bytes(&mut self) -> Option<Value> {
        let (a, b) = (self.region(false, 1)?, self.region(false, 1)?);
        let most = a.size.min(b.size);
        let (n, back) = self.length(most);
        let (p, q) = (self.edge(a, n, back), self.edge(b, n, back));
        if self.r.chance(50) {
            return Some(self.raw(Inst::MemEq(p, q, n)));
        }
        let v = self.raw(Inst::MemCmp(p, q, n));
        let z = self.iconst(Type::I32, 0);
        let cc = self.r.pick(&[Cc::Slt, Cc::Eq, Cc::Sgt, Cc::Sle, Cc::Ne, Cc::Sge]);
        Some(self.raw(Inst::Cmp(cc, v, z)))
    }

    fn use_condition(&mut self, depth: usize) -> bool {
        let before = (self.r.clone(), self.vals.len());
        let c = self.condition(0);
        match self.r.below(12) {
            0 | 1 => {
                let again = self.r.chance(30);
                for _ in 0..self.r.range(1, 3) {
                    let ty = self.any_ty();
                    let (a, b) = (self.operand(ty), self.operand(ty));
                    self.ins(Inst::Select(c, a, b));
                }
                if again {
                    self.keep(c);
                }
            }
            2 | 3 => {
                let ty = self.int_ty();
                let x = self.operand(ty);
                let op = if self.r.chance(80) { CastOp::Zext } else { CastOp::Sext };
                let z = self.raw(Inst::Cast(op, ty, c));
                let v = match self.r.below(4) {
                    0 => z,
                    1 => self.bin(BinOp::Add, x, z),
                    2 => self.bin(BinOp::Add, z, x),
                    _ => self.bin(BinOp::Sub, x, z),
                };
                self.keep(v);
            }
            4 => {
                let ty = self.int_ty();
                let k = self.r.int(ty.scalar_bits()) as i64;
                let step = self.r.pick(&[1, -1, 0, 7]);
                let (a, b) = if self.r.chance(30) { (1, 0) } else { (k.wrapping_add(step), k) };
                let (a, b) = (self.iconst(ty, a), self.iconst(ty, b));
                self.ins(Inst::Select(c, a, b));
            }
            5 | 6 if self.c.traps && depth < 4 && self.f.blocks.len() < 120 => {
                let (rng, mark) = before;
                let (t, e) = (self.f.add_block(), self.f.add_block());
                self.b().br(c, t, &[], e, &[]);
                return self.arms(&[t, e], depth, |g, k| {
                    let after = std::mem::replace(&mut g.r, rng.clone());
                    let vals = g.vals.split_off(mark);
                    let same = g.condition(0);
                    g.r = after;
                    g.vals.truncate(mark);
                    g.vals.extend(vals);
                    let holds = if k == 0 { same } else { g.raw(Inst::Un(UnOp::Not, same)) };
                    g.eff(Inst::Check(holds, TrapCode::Assert));
                    true
                });
            }
            7..=9 if depth < 4 && self.f.blocks.len() < 120 => {
                let (t, e) = (self.f.add_block(), self.f.add_block());
                let hint = self.r.pick(&[Hint::None, Hint::None, Hint::Likely, Hint::Unlikely]);
                self.f.blocks[t].cold = self.r.chance(20);
                self.f.blocks[e].cold = self.r.chance(20);
                let (then, els) = (self.target(t, &[]), self.target(e, &[]));
                self.b().term(Term::Br { cond: c, then, els, hint });
                return self.arms(&[t, e], depth, |_, _| true);
            }
            _ => self.keep(c),
        }
        true
    }

    fn arithmetic_shape(&mut self) {
        let ty = self.int_ty();
        let bits = ty.scalar_bits();
        let v = match self.r.below(14) {
            0 => {
                let k = self.r.pick(&[0, 1, -1, 2, 3, 5, 9, 6, 10, 12, 18, 20, 24, 36, 40, 72, 15, 25, 27, 45, 81, 7, 11, 100, 128, 256, 1 << 16, 1 << 31, 1 << 40, i64::MIN, i64::MAX, 0x1_0000_0001, -3, 0x7fff_ffff]);
                let k = if self.r.chance(80) { self.iconst(ty, k) } else { self.constant(ty) };
                let x = self.operand(ty);
                self.bin(BinOp::Mul, x, k)
            }
            1 => {
                let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                let shift = self.r.below(bits as usize);
                let k = match self.r.below(5) {
                    0 => 1i64 << shift,
                    1 => (1i64 << shift).wrapping_neg(),
                    2 => self.r.pick(&[1, 3, 5, 6, 7, 9, 10, 14, 25, 28, 100, 125, 641, 1000]),
                    3 => -self.r.pick(&[2, 3, 5, 6, 7, 10, 100]),
                    _ => self.r.next() as i64 >> self.r.below(60),
                };
                let v = self.iconst(ty, k);
                let k = self.f.as_iconst(v).unwrap();
                let signed = matches!(op, BinOp::SDiv | BinOp::SRem);
                let x = self.operand(ty);
                let x = if signed && k == -1 { let m = self.iconst(ty, i64::MAX >> (64 - bits)); self.bin(BinOp::And, x, m) } else { x };
                if k == 0 {
                    return;
                }
                self.bin(op, x, v)
            }
            2 => {
                let (x, y) = (self.operand(ty), self.operand(ty));
                let n = self.r.below(5) as i64;
                let (n, k) = (self.iconst(ty, n), self.constant(ty));
                let s = self.bin(BinOp::Shl, x, n);
                match self.r.below(3) {
                    0 => self.bin(BinOp::Add, s, k),
                    1 => self.bin(BinOp::Add, s, y),
                    _ => self.bin(BinOp::Add, y, s),
                }
            }
            3 => {
                let (x, y, k) = (self.operand(ty), self.operand(ty), self.constant(ty));
                match self.r.below(4) {
                    0 => {
                        let s = self.bin(BinOp::Add, x, y);
                        self.bin(BinOp::Add, s, k)
                    }
                    1 => {
                        let s = self.bin(BinOp::Add, x, k);
                        self.bin(BinOp::Add, s, y)
                    }
                    2 => {
                        let s = self.bin(BinOp::Add, x, k);
                        self.bin(BinOp::Add, y, s)
                    }
                    _ => {
                        let m = self.r.pick(&[3, 5, 9]);
                        let m = self.iconst(ty, m);
                        let s = self.bin(BinOp::Mul, x, m);
                        self.bin(BinOp::Add, s, k)
                    }
                }
            }
            4 | 5 => {
                let x = self.operand(ty);
                let (one, minus, zero) = (self.iconst(ty, 1), self.iconst(ty, -1), self.iconst(ty, 0));
                let q = match self.r.below(4) {
                    0 => self.bin(BinOp::Add, x, minus),
                    1 => self.bin(BinOp::Sub, x, one),
                    2 => self.bin(BinOp::Sub, zero, x),
                    _ => self.raw(Inst::Un(UnOp::Neg, x)),
                };
                if self.r.chance(50) { self.bin(BinOp::And, x, q) } else { self.bin(BinOp::And, q, x) }
            }
            6 => {
                let (x, y) = (self.operand(ty), self.operand(ty));
                let q = if self.r.chance(50) {
                    self.raw(Inst::Un(UnOp::Not, x))
                } else {
                    let m = self.iconst(ty, -1);
                    self.bin(BinOp::Xor, x, m)
                };
                if self.r.chance(50) { self.bin(BinOp::And, y, q) } else { self.bin(BinOp::And, q, y) }
            }
            7 => {
                let (x, n) = (self.operand(ty), self.operand(ty));
                let near = self.r.chance(25);
                let mut other = |k: i64, wrong: &[i64]| if near && self.r.chance(50) { self.r.pick(wrong) } else { k };
                let (one, less, more) = (other(1, &[2, 3, 0]), other(1, &[-1, -1, 2]), other(-1, &[1, 1, -2]));
                let one = self.iconst(ty, one);
                let s = self.bin(BinOp::Shl, one, n);
                let m = if self.r.chance(50) { let m = self.iconst(ty, less); self.bin(BinOp::Sub, s, m) } else { let m = self.iconst(ty, more); self.bin(BinOp::Add, s, m) };
                if self.r.chance(50) { self.bin(BinOp::And, x, m) } else { self.bin(BinOp::And, m, x) }
            }
            8 => {
                let (x, m) = (self.operand(ty), self.mask_operand(ty));
                self.bin(BinOp::And, x, m)
            }
            9 => {
                let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr, BinOp::Rotl, BinOp::Rotr]);
                let (x, mut n) = (self.operand(ty), self.operand(ty));
                if self.r.chance(50) {
                    let m = self.r.pick(&[63, 31, 15, 7, 127]);
                    let m = self.iconst(ty, m);
                    n = self.bin(BinOp::And, n, m);
                }
                self.bin(op, x, n)
            }
            10 => {
                let from = self.int_ty();
                let x = self.operand(from);
                let signed = self.r.chance(50);
                let op = if from.bytes() > ty.bytes() { CastOp::Trunc } else if from == ty { CastOp::Bitcast } else if signed { CastOp::Sext } else { CastOp::Zext };
                self.raw(Inst::Cast(op, ty, x))
            }
            11 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev]);
                let x = self.operand(ty);
                self.raw(Inst::Un(op, x))
            }
            12 => {
                let x = self.operand(ty);
                let k = self.r.pick(&[127, 128, -128, -129, 0x7fff_ffff, -0x7fff_ffff, -0x8000_0000, 0x8000_0000, -0x8000_0001]);
                let k = self.iconst(ty, k);
                let op = self.r.pick(&[BinOp::Sub, BinOp::Add]);
                self.bin(op, x, k)
            }
            _ => {
                let op = loop {
                    let op = self.r.pick(&BinOp::ALL[..25]);
                    if !op.is_div() {
                        break op;
                    }
                };
                let ty = if self.r.chance(10) { Type::B1 } else { ty };
                let (x, y) = (self.operand(ty), self.operand(ty));
                self.bin(op, x, y)
            }
        };
        self.keep(v);
    }

    fn update_in_place(&mut self) {
        let ty = self.int_ty();
        let Some(r) = self.region(true, ty.bytes()) else { return };
        let (p, off, align, valid) = self.place(r, ty.bytes(), ty.bytes());
        let m = self.mem_attr(r, align, valid, false);
        let x = self.raw(Inst::Load(ty, p, off, Mem { flags: m.flags & !Mem::PLAIN, ..m }));
        let y = self.operand(ty);
        let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Mul]);
        let v = if self.r.chance(75) { self.bin(op, x, y) } else { self.bin(op, y, x) };
        if self.r.chance(20) {
            self.keep(x);
        }
        if self.r.chance(15) {
            self.keep(v);
        }
        if self.r.chance(10) {
            self.store();
        }
        self.eff(Inst::Store(v, p, off, m));
        self.wrote(r);
    }
    fn converted_store(&mut self) {
        let (from, to) = (self.int_ty(), if self.r.chance(20) { Type::B1 } else { self.int_ty() });
        if from == to {
            return;
        }
        let Some(r) = self.region(true, to.bytes()) else { return };
        let x = self.operand(from);
        let op = if from.scalar_bits() > to.scalar_bits() { CastOp::Trunc } else { self.r.pick(&[CastOp::Zext, CastOp::Sext]) };
        let v = self.raw(Inst::Cast(op, to, x));
        let (p, off, align, valid) = self.place(r, to.bytes(), to.bytes());
        let m = self.mem_attr(r, align, valid, false);
        self.eff(Inst::Store(v, p, off, m));
        self.wrote(r);
        if to == Type::B1 {
            let m = self.mem_attr(r, align, valid, true);
            self.ins(Inst::Load(Type::I8, p, off, m));
        }
    }

    fn long_address(&mut self) {
        let write = self.r.chance(40);
        let ty = self.data_ty();
        let size = ty.bytes();
        let Some(r) = self.region(write, size) else { return };
        let last = (r.size - size) as i64;
        let scale = self.r.pick(&[1i64, 1, 2, 4, 8, 3, 5, 9, 6, 12, 16, 18, 24, 32, 7, 100]);
        let most = last / scale;
        let mut at = 0;
        let mut p = r.ptr;
        let far = self.r.pick(&[0, 0, 0, 8, -64, -9000, -50_000, 1 << 20, 1 << 25, -(1 << 21), i32::MAX as i64 - 40]);
        if far != 0 {
            p = self.raw(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: far as i32 });
            at += far;
        }
        if self.r.chance(12) {
            let scale = self.r.pick(&[1000, 1 << 30, i32::MAX as u32, 1 << 31, (1 << 31) + 1, u32::MAX]);
            let (x, m) = (self.val(Type::I64), self.r.pick(&[1, 7, 255]));
            let m = self.iconst(Type::I64, m);
            let i = self.bin(BinOp::And, x, m);
            let back = self.iconst(Type::I64, -(scale as i64));
            let back = self.bin(BinOp::Mul, i, back);
            p = self.raw(Inst::Addr { base: p, index: i, scale, disp: 0 });
            p = self.raw(Inst::Addr { base: p, index: back, scale: 1, disp: 0 });
        }
        if self.r.chance(80) {
            let bound = (most as u64 + 1).next_power_of_two() / if (most + 1).count_ones() == 1 { 1 } else { 2 };
            let from = self.r.pick(&WIDE_INTS);
            let x = self.val(from);
            let m = self.iconst(from, bound as i64 - 1);
            let mut i = self.bin(BinOp::And, x, m);
            if from == Type::I32 {
                i = self.raw(Inst::Cast(CastOp::Zext, Type::I64, i));
            }
            let mut step = scale;
            let mut disp = 0;
            if self.r.chance(40) {
                let k = self.r.pick(&[1i64, -1, 5, 1 << 22, 1 << 40]);
                let c = self.iconst(Type::I64, k);
                i = self.bin(BinOp::Add, i, c);
                if k.checked_mul(scale).is_some_and(|d| i32::try_from(d + 64).is_ok()) {
                    disp = -(k * scale);
                } else {
                    let c = self.iconst(Type::I64, -k);
                    i = self.bin(BinOp::Add, i, c);
                }
            }
            if self.r.chance(40) && scale % 2 == 0 {
                let k = if scale % 4 == 0 && self.r.chance(50) { 2 } else { 1 };
                let c = self.iconst(Type::I64, k);
                i = self.bin(BinOp::Shl, i, c);
                step >>= k;
            }
            if self.r.chance(20) {
                self.keep(i);
            }
            p = self.raw(Inst::Addr { base: p, index: i, scale: step as u32, disp: disp as i32 });
        } else if self.r.chance(50) {
            let k = self.r.below(most as usize + 1) as i64 + self.r.pick(&[0, 1 << 33]);
            let i = self.iconst(Type::I64, k);
            p = self.raw(Inst::Addr { base: p, index: i, scale: scale as u32, disp: 0 });
            at += (k - k % (1 << 33)) * scale;
            if at != far {
                let back = self.iconst(Type::I64, -(at - far));
                p = self.raw(Inst::Addr { base: p, index: back, scale: 1, disp: 0 });
                at = far;
            }
        }
        if self.r.chance(30) && at != 0 {
            p = self.raw(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: -at as i32 });
            at = 0;
        }
        let m = Mem::align(1);
        if write {
            let v = self.clean(ty);
            self.eff(Inst::Store(v, p, -at as i32, m));
            self.wrote(r);
        } else {
            self.ins(Inst::Load(ty, p, -at as i32, m));
        }
    }
    fn clean(&mut self, ty: Type) -> Value {
        let v = self.val(ty);
        if !ty.is_float() {
            return v;
        }
        let v = self.canon(v);
        self.raw(Inst::BlackBox(v))
    }

    fn pointers(&mut self) {
        let Some(r) = self.region(false, 16) else { return };
        let (i, j) = (self.r.below(9) as i32, self.r.below(9) as i32);
        let at = |g: &mut Self, d: i32| g.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: d });
        let (p, q) = (at(self, i), at(self, j));
        let c = self.val(Type::B1);
        let v = match self.r.below(4) {
            0 => self.raw(Inst::Select(c, p, q)),
            1 => self.raw(Inst::BlackBox(p)),
            2 if r.local => {
                let x = self.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, p));
                self.raw(Inst::Cast(CastOp::IntToPtr, Type::PTR, x))
            }
            _ => {
                let join = self.block_with(&[Type::PTR, Type::PTR]);
                let args = if self.r.chance(50) { [r.ptr, q] } else { [q, r.ptr] };
                self.b().br(c, join, &[p, q], join, &args);
                self.cur = join;
                let ps = self.f.blocks[join].params.clone();
                let ty = self.data_ty();
                if ty.bytes() <= 8 {
                    self.ins(Inst::Load(ty, ps[1], 0, Mem::align(1)));
                }
                ps[0]
            }
        };
        let ty = self.int_ty();
        self.ins(Inst::Load(ty, v, 0, Mem::align(1)));
        let (x, y) = (self.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, v)), self.raw(Inst::Cast(CastOp::PtrToInt, Type::I64, r.ptr)));
        self.ins(Inst::Bin(BinOp::Sub, x, y));
    }

    fn length(&mut self, most: u32) -> (Value, Option<u32>) {
        if self.r.chance(55) {
            let n = match self.r.below(4) {
                0 => most,
                1 => self.r.below(17).min(most as usize) as u32,
                _ => self.r.below(most as usize + 1) as u32,
            };
            return (self.iconst(Type::I64, n as i64), Some(n));
        }
        let x = self.val(Type::I64);
        let cut = self.r.pick(&[most, most, 8, 16, 33]).min(most);
        let m = self.iconst(Type::I64, cut as i64);
        (if self.r.chance(50) { self.bin(BinOp::UMin, x, m) } else { let k = self.iconst(Type::I64, cut as i64 + 1); self.bin(BinOp::URem, x, k) }, None)
    }
    fn edge(&mut self, r: Region, n: Value, known: Option<u32>) -> Value {
        match (self.r.below(3), known) {
            (0, _) => r.ptr,
            (1, Some(n)) => {
                let off = self.r.below((r.size - n) as usize + 1) as i32;
                self.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: off })
            }
            (_, Some(n)) => self.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: (r.size - n) as i32 }),
            _ => {
                let size = self.iconst(Type::I64, r.size as i64);
                let back = self.bin(BinOp::Sub, size, n);
                self.raw(Inst::Addr { base: r.ptr, index: back, scale: 1, disp: 0 })
            }
        }
    }
    fn block_operation(&mut self) {
        let Some(d) = self.region(true, 1) else { return };
        let Some(s) = self.region(false, 1) else { return };
        let same = d.group == s.group;
        let most = d.size.min(s.size);
        let (n, known) = self.length(most);
        self.cost += self.mult * most as u64 / 8;
        let p = self.edge(d, n, known);
        if self.r.chance(35) {
            let b = self.operand(Type::I8);
            self.eff(Inst::MemSet(p, b, n, 0));
        } else {
            let q = self.edge(s, n, known);
            let op = if same || self.r.chance(35) { Inst::MemMove(p, q, n, 0) } else { Inst::MemCopy(p, q, n, 0) };
            self.eff(op);
        }
        self.wrote(d);
    }

    fn atomic_shape(&mut self) {
        let ty = self.int_ty();
        let Some(r) = self.region(true, 8) else { return };
        let (p, off, align, _) = self.place(r, ty.bytes(), ty.bytes());
        if align < ty.bytes() {
            return;
        }
        let p = if off == 0 { p } else { self.raw(Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: off }) };
        self.writes = true;
        let order = self.r.pick(Order::ALL);
        if self.r.chance(70) {
            let v = self.operand(ty);
            let op = self.r.pick(RmwOp::OF_PROCESSORS);
            let v = self.raw(Inst::AtomicRmw(op, p, v, order));
            if self.r.chance(50) {
                self.keep(v);
            }
            return;
        }
        let e = if self.r.chance(60) { self.raw(Inst::AtomicLoad(ty, p, Order::Relaxed)) } else { self.operand(ty) };
        let n = self.operand(ty);
        let (old, ok) = self.b().ins2(Inst::CmpXchg(p, e, n, order));
        if self.r.chance(50) {
            self.keep(old);
        }
        let ty = self.any_ty();
        let (a, b) = (self.val(ty), self.val(ty));
        self.ins(Inst::Select(ok, a, b));
    }

    fn machine_shape(&mut self) {
        match self.r.below(6) {
            0 => {
                if let Some(r) = self.region(false, 1) {
                    let p = self.place(r, 1, 1).0;
                    self.eff(Inst::Prefetch(p));
                }
            }
            1 => {
                let v = self.raw(Inst::CycleCount);
                let z = self.iconst(Type::I64, 0);
                self.ins(Inst::Bin(BinOp::And, v, z));
            }
            2 => {
                let t = self.raw(Inst::ThreadPtr);
                let own = self.raw(Inst::Load(Type::PTR, t, 0, Mem::natural(Type::PTR)));
                self.ins(Inst::Cmp(Cc::Eq, own, t));
            }
            3 => {
                self.writes = true;
                let n = crate::diff::MISSING_SYSCALL + self.r.below(1000) as i64;
                let mut args = vec![self.iconst(Type::I64, n)];
                for _ in 0..self.r.below(7) {
                    args.push(self.val(Type::I64));
                }
                let l = self.b().list(&args);
                self.ins(Inst::Syscall(l));
            }
            4 => self.eff(Inst::Pause),
            _ => self.eff(Inst::Fence(Order::SeqCst)),
        }
    }

    fn rotation(&mut self) {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        if room < 100 || self.f.blocks.len() > 120 {
            return;
        }
        let kinds: Vec<Type> = (0..self.r.range(1, 3)).map(|_| self.any_ty()).collect();
        let tys: Vec<Type> = (0..self.r.range(2, 14)).map(|_| self.r.pick(&kinds)).collect();
        let (n, bound) = self.trip_count(5);
        let head = self.block_with(&[&[Type::I64][..], &tys].concat());
        let exit = self.f.add_block();
        let start: Vec<Value> = [n].into_iter().chain(self.args(&tys)).collect();
        self.b().jump(head, &start);
        let outer = self.mult;
        self.mult *= bound + 1;
        self.cur = head;
        let ps = self.f.blocks[head].params.clone();
        let (one, zero) = (self.iconst(Type::I64, 1), self.iconst(Type::I64, 0));
        let mark = self.vals.len();
        self.vals.extend(ps[1..].iter().zip(&tys).map(|(v, t)| (*t, *v)));
        for _ in 0..self.r.below(4) {
            self.arith();
        }
        let left = self.raw(Inst::Bin(BinOp::Sub, ps[0], one));
        let more = self.raw(Inst::Cmp(Cc::Sgt, left, zero));
        let mut next = vec![left];
        let turn = self.r.below(tys.len());
        for (k, t) in tys.iter().enumerate() {
            let same: Vec<Value> = ps[1..].iter().zip(&tys).filter(|(_, u)| *u == t).map(|(v, _)| *v).collect();
            let v = match self.r.below(8) {
                0 => self.val(*t),
                1 => self.constant(*t),
                2 => self.r.pick(&same),
                _ => same[(k + turn) % same.len()],
            };
            next.push(v);
        }
        self.b().br(more, head, &next, exit, &[]);
        self.mult = outer;
        self.vals.truncate(mark);
        self.vals.extend(ps[1..].iter().zip(&tys).map(|(v, t)| (*t, *v)));
        self.cur = exit;
    }
    fn two_entry_cycle(&mut self) {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        if room < 200 || self.f.blocks.len() > 120 {
            return;
        }
        let ty = self.any_ty();
        let (n, bound) = self.trip_count(4);
        let (a, b, out) = (self.block_with(&[Type::I64, ty]), self.block_with(&[Type::I64, ty]), self.block_with(&[ty]));
        let c = self.val(Type::B1);
        let (x, y) = (self.val(ty), self.val(ty));
        self.b().br(c, a, &[n, x], b, &[n, y]);
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult *= bound + 1;
        self.open(a);
        self.arith();
        let (i, x) = (self.f.blocks[a].params[0], self.val(ty));
        self.b().jump(b, &[i, x]);
        self.vals.truncate(mark);
        self.open(b);
        self.arith();
        let (i, one, zero) = (self.f.blocks[b].params[0], self.iconst(Type::I64, 1), self.iconst(Type::I64, 0));
        let left = self.raw(Inst::Bin(BinOp::Sub, i, one));
        let more = self.raw(Inst::Cmp(Cc::Sgt, left, zero));
        let (x, y) = (self.val(ty), self.val(ty));
        self.b().br(more, a, &[left, x], out, &[y]);
        self.vals.truncate(mark);
        self.mult = outer;
        self.open(out);
    }
    fn long_before_its_count(&mut self) {
        let room = self.c.dynamic.saturating_sub(self.cost) / self.mult;
        if room < 200 || self.f.blocks.len() > 120 {
            return;
        }
        let Some(r) = self.region(false, 64) else { return };
        let ty = self.data_ty();
        let ty = if ty.bytes() > 16 || ty.scalar() == Type::B1 { Type::I32 } else { ty };
        let scale = ty.scalar_bytes();
        let step = self.r.pick(&[1i64, 1, ty.lanes() as i64, 2]);
        let last = (r.size - ty.bytes()) as i64 / (step * scale as i64);
        let turns = self.r.range(1, last.clamp(1, 12) as usize + 1) as i64;
        let turns = turns.min(last);
        let (first, step) = if self.r.chance(30) { (turns * step, -step) } else { (0, step) };
        let around = (1u64 << (64 - scale.trailing_zeros().max(1))) as i64;
        let near = turns + self.r.range(0, 4) as i64 - 2;
        let end = match self.r.below(4) {
            0 => first.wrapping_add(step << 40),
            1 => first.wrapping_add(around >> 1).wrapping_add(near * step),
            _ => first.wrapping_add(around).wrapping_add(near * step),
        };
        let (from, end, turns_left) = (self.iconst(Type::I64, first), self.iconst(Type::I64, end), self.iconst(Type::I64, turns));
        let (zero, one) = (self.iconst(Type::I64, 0), self.iconst(Type::I64, 1));
        let end = if self.r.chance(60) { self.raw(Inst::BlackBox(end)) } else { end };
        let c = self.val(Type::B1);
        let x = self.clean(ty);
        let (before, head, out) = (self.f.add_block(), self.block_with(&[Type::I64, ty, Type::I64]), self.block_with(&[ty]));
        self.b().br(c, before, &[], out, &[x]);
        self.cur = before;
        self.b().jump(head, &[from, x, turns_left]);
        let mark = self.vals.len();
        let outer = self.mult;
        self.mult *= turns as u64 + 1;
        self.open(head);
        let (i, sum, left) = (self.f.blocks[head].params[0], self.f.blocks[head].params[1], self.f.blocks[head].params[2]);
        let early = self.raw(Inst::Cmp(Cc::Ne, left, zero));
        self.eff(Inst::Check(early, TrapCode::Bounds));
        let p = self.raw(Inst::Addr { base: r.ptr, index: i, scale, disp: 0 });
        let v = self.raw(Inst::Load(ty, p, 0, Mem::align(1)));
        let sum = self.raw(Inst::Bin(if ty.is_float() { BinOp::FMax } else { BinOp::Xor }, sum, v));
        let by = self.iconst(Type::I64, step);
        let next = self.raw(Inst::Bin(BinOp::Add, i, by));
        let done = self.raw(Inst::Cmp(Cc::Eq, next, end));
        let left = self.raw(Inst::Bin(BinOp::Sub, left, one));
        self.b().br(done, out, &[sum], head, &[next, sum, left]);
        self.vals.truncate(mark);
        self.mult = outer;
        self.open(out);
    }
    fn varied_switch(&mut self, depth: usize) -> bool {
        let ty = self.int_ty();
        let bits = ty.scalar_bits();
        let mut keys: Vec<i64> = match self.r.below(6) {
            0 => vec![],
            1 | 2 => {
                let first = self.r.pick(&[0, 1, -3, 100, -128, 0x7fff_fff0, i64::MAX - 40, i64::MIN]);
                (0..self.r.range(4, 24) as i64).filter(|_| self.r.chance(80)).map(|k| first.wrapping_add(k)).collect()
            }
            3 => (0..self.r.range(1, 12)).map(|_| self.r.next() as i64).collect(),
            4 => (0..self.r.range(4, 80) as i64).map(|k| k * 3).collect(),
            _ => (0..self.r.range(1, 8)).map(|_| self.r.int(bits) as i64).collect(),
        };
        keys.iter_mut().for_each(|k| *k = crate::sem::sx(*k as u64, bits));
        keys.sort();
        keys.dedup();
        let v = if keys.is_empty() || self.r.chance(30) {
            self.operand(ty)
        } else {
            let near = self.r.pick(&keys);
            let (near, x) = (self.iconst(ty, near), self.val(ty));
            let seven = self.iconst(ty, 7);
            let x = self.bin(BinOp::And, x, seven);
            self.bin(BinOp::Add, near, x)
        };
        for k in (1..keys.len()).rev() {
            let j = self.r.below(k + 1);
            keys.swap(k, j);
        }
        if bits < 64 && self.r.chance(30) {
            keys.iter_mut().filter(|k| **k < 0).for_each(|k| *k += 1 << bits);
        }
        let targets = self.r.range(1, 4);
        let tys = [self.any_ty()];
        let blocks: Vec<Block> = (0..targets).map(|_| self.block_with(&tys)).collect();
        let arg = self.val(tys[0]);
        let mut cases: Vec<(i64, Target)> = vec![];
        for (n, k) in keys.into_iter().enumerate() {
            let b = if n + 1 < targets { blocks[n + 1] } else if targets == 1 { blocks[0] } else { let k = self.r.range(1, targets - 1); blocks[k] };
            let a = if self.r.chance(30) { self.val(tys[0]) } else { arg };
            cases.push((k, self.target(b, &[a])));
        }
        let default = self.target(blocks[0], &[arg]);
        let used: Vec<Block> = blocks.iter().copied().filter(|b| *b == blocks[0] || cases.iter().any(|c| c.1.block == *b)).collect();
        blocks.iter().filter(|b| !used.contains(b)).for_each(|b| self.f.blocks[*b].term = Term::Unreachable);
        let cases = self.f.cases.extend(cases);
        self.b().term(Term::Switch { val: v, cases, default });
        self.arms(&used, depth, |_, _| true)
    }

    fn any_vector(&mut self) -> Type {
        loop {
            let s = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]);
            let wide = self.c.wide_vectors && self.r.chance(40);
            let t = if wide { s.vec(64 / s.scalar_bytes()) } else { s.vec(self.r.pick(&[2, 2, 4, 4, 8, 16, 32])) };
            let least = if self.c.tiny_vectors { 2 } else { 8 };
            if (least..=self.widest()).contains(&t.bytes()) && (self.c.floats || !s.is_float()) {
                return t;
            }
        }
    }
    fn vector_shape(&mut self) {
        let ty = self.any_vector();
        let (s, lanes) = (ty.scalar(), ty.lanes());
        let v = match self.r.below(18) {
            0 => {
                let op = if s.is_float() { self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax]) } else { self.r.pick(&BinOp::ALL[..25]) };
                if op.is_div() {
                    return self.divide(op, ty);
                }
                let (a, b) = (self.operand(ty), self.operand(ty));
                self.bin(op, a, b)
            }
            1 if !s.is_float() => {
                let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr, BinOp::Rotl, BinOp::Rotr]);
                let k = self.r.below(s.scalar_bits() as usize + 2) as i64;
                let k = if self.r.chance(80) { self.iconst(s, k) } else { self.val(s) };
                let (a, n) = (self.operand(ty), self.raw(Inst::Splat(ty, k)));
                self.bin(op, a, n)
            }
            2 => {
                let to = Type::I64.vec(self.r.pick(if self.c.wide_vectors { &[2, 4, 8] } else { &[2, 4] }));
                let from = self.r.pick(&[Type::I32, Type::I32, Type::I16, Type::I8]).vec(to.lanes());
                let (a, b) = (self.operand(from), self.operand(from));
                let ext = self.r.pick(&[CastOp::Sext, CastOp::Zext]);
                let other = if self.r.chance(80) { ext } else { CastOp::Zext };
                let (a, b) = (self.raw(Inst::Cast(ext, to, a)), self.raw(Inst::Cast(other, to, b)));
                self.bin(BinOp::Mul, a, b)
            }
            3 => {
                let (x, y) = (self.operand(ty), self.operand(ty));
                let m = if s.is_float() {
                    let cc = self.r.pick(Fcc::ALL);
                    self.raw(Inst::Fcmp(cc, x, y))
                } else {
                    let cc = self.r.pick(Cc::ALL);
                    self.raw(Inst::Cmp(cc, x, y))
                };
                let zero = self.lanes_const(ty, |_| 0);
                let z = self.operand(ty);
                let (a, b) = self.r.pick(&[(x, y), (y, x), (zero, z), (z, zero), (x, z), (z, x)]);
                self.raw(Inst::Select(m, a, b))
            }
            4 => {
                let to = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]).vec(lanes);
                if to.scalar_bits() == s.scalar_bits() && to.is_float() == s.is_float() || to.bytes() > self.widest() || to.bytes() < 2 || !self.c.floats && to.is_float() {
                    return;
                }
                let x = self.operand(ty);
                self.convert(x, to);
                return;
            }
            5 => {
                let op = if s.is_float() { self.r.pick(&[RedOp::FAdd, RedOp::FMin, RedOp::FMax]) } else { self.r.pick(&RedOp::ALL[..9]) };
                let x = self.operand(ty);
                self.raw(Inst::Reduce(op, x))
            }
            6 | 7 => {
                let n = lanes as usize;
                let kind = self.r.below(9);
                let swap = self.r.below(2) * n;
                let per = (16 / s.scalar_bytes() as usize).min(n);
                let by = self.r.below(per);
                let sources = [self.r.below(n), self.r.below(n)];
                let mut idx: Vec<usize> = (0..n)
                    .map(|i| match kind {
                        0 => i + self.r.below(2) * n,
                        1 => i / per * per + i % per / 2 + i % 2 * n,
                        2 => i / per * per + i % per / 2 + per / 2 + i % 2 * n,
                        3 => i / per * per + (i % per + by) % per + if i % per + by >= per { n } else { 0 },
                        4 => i / per * per + sources[i % 2] % per + if i % per >= per / 2 { n } else { 0 },
                        5 => (i % per + self.r.below(2) * per + self.r.below(2) * n) % (2 * n),
                        6 => i / per * per + sources[0] % per + i % 2 * n,
                        7 => sources[0] / per * per + i % per + i / per % 2 * n,
                        _ => self.r.below(2 * n),
                    })
                    .map(|k| (k + swap) % (2 * n))
                    .collect();
                if kind == 8 && n > 2 && self.r.chance(50) {
                    idx.truncate(n / 2);
                }
                let c = self.f.consts.push(idx.iter().map(|k| *k as u8).collect());
                let (a, b) = (self.operand(ty), self.operand(ty));
                self.raw(Inst::Shuffle(a, b, c))
            }
            8 => {
                let n = lanes as usize;
                if n < 4 {
                    return;
                }
                let part = n / self.r.pick(&[2, 2, 4]).min(n / 2);
                let first = self.r.below(n - part + 1);
                let c = self.f.consts.push((first..first + part).map(|k| k as u8).collect());
                let Some(x) = self.fresh_load(ty) else { return };
                if self.r.chance(30) {
                    self.keep(x);
                }
                self.raw(Inst::Shuffle(x, x, c))
            }
            9 => {
                let v = self.clean(ty);
                let l = self.r.below(lanes as usize) as u8;
                let l = if self.r.chance(50) { 0 } else { l };
                let x = self.raw(Inst::Extract(v, l));
                if let Some(r) = self.region(true, s.bytes()) {
                    let (p, off, align, valid) = self.place(r, s.bytes(), s.bytes());
                    let m = self.mem_attr(r, align, valid, false);
                    self.eff(Inst::Store(x, p, off, m));
                    self.wrote(r);
                }
                return;
            }
            10 => {
                let l = self.r.below(lanes as usize) as u8;
                let (a, x) = (self.operand(ty), self.operand(s));
                self.raw(Inst::Insert(a, x, l))
            }
            11 => {
                let x = self.operand(s);
                self.raw(Inst::Splat(ty, x))
            }
            12 => {
                let x = self.operand(ty);
                let x = self.canon(x);
                self.raw(Inst::Un(UnOp::MoveMask, x))
            }
            13 => return self.high_words(),
            14 => return self.thirds(),
            15 => return self.whole_comparison(),
            16 => return self.products_in_place(),
            _ => return self.lane_flags(),
        };
        self.keep(v);
    }
    fn high_words(&mut self) {
        let lanes = self.r.pick(if self.c.wide_vectors { &[4, 8, 16] } else { &[4, 4, 8] });
        let ty = self.r.pick(&[Type::I32, Type::I32, Type::I16]).vec(lanes);
        let bits = ty.scalar_bits();
        let factor = self.r.int(bits);
        let (x, y) = (self.operand(ty), self.lanes_const(ty, |_| factor));
        let (x, y) = if self.r.chance(80) { (x, y) } else { (y, x) };
        let op = self.r.pick(&[BinOp::UMulHi, BinOp::SMulHi]);
        let high = self.bin(op, x, y);
        if self.r.chance(15) {
            self.keep(high);
        }
        let by = 1 + self.r.below(bits as usize - 1) as u64;
        let by = self.lanes_const(ty, |_| by);
        let op = self.r.pick(&[BinOp::LShr, BinOp::AShr, BinOp::Shl, BinOp::Rotl]);
        let v = self.bin(op, high, by);
        self.keep(v);
    }
    fn whole_comparison(&mut self) {
        let s = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64]);
        let bytes = self.r.pick(if self.c.wide_vectors { &[16, 32, 64] } else { &[16, 32, 32] });
        let ty = s.vec(bytes / s.bytes());
        let x = self.operand(ty);
        let mut x = if self.r.chance(30) {
            let y = self.operand(ty);
            self.bin(BinOp::And, x, y)
        } else {
            x
        };
        let mut y = if self.r.chance(45) { self.lanes_const(ty, |_| 0) } else { self.operand(ty) };
        if self.r.chance(35) {
            let (l, v) = (self.r.below(ty.lanes() as usize) as u8, self.operand(s));
            y = self.raw(Inst::Insert(x, v, l));
        }
        if self.r.chance(60) {
            let c = self.val(Type::B1);
            if self.r.chance(50) { x = self.raw(Inst::Select(c, x, y)) } else { y = self.raw(Inst::Select(c, x, y)) }
        }
        let each = self.r.pick(&[Cc::Eq, Cc::Eq, Cc::Ne, Cc::Ne, Cc::Ult]);
        let m = self.raw(Inst::Cmp(each, x, y));
        let bits = self.raw(Inst::Un(UnOp::MoveMask, m));
        let full = if ty.lanes() < 64 { (1 << ty.lanes()) - 1 } else { -1 };
        let other = self.r.int(ty.lanes()) as i64;
        let want = self.r.pick(&[0, 0, 0, full, full, full, full >> 1, other]);
        let of = self.f.ty(bits);
        let want = self.iconst(of, if of == Type::I32 { want as i32 as i64 } else { want });
        let c = self.r.pick(&[Cc::Eq, Cc::Ne]);
        let c = self.raw(Inst::Cmp(c, bits, want));
        if self.r.chance(15) {
            self.keep(bits);
        }
        let (a, b) = (self.operand(Type::I64), self.operand(Type::I64));
        let v = self.raw(Inst::Select(c, a, b));
        self.keep(v);
    }
    fn products_in_place(&mut self) {
        let ty = Type::I64.vec(self.r.pick(if self.c.wide_vectors { &[2, 4, 8] } else { &[2, 4, 4] }));
        let factor = |g: &mut Self| {
            let x = g.operand(ty);
            if g.r.chance(15) {
                return x;
            }
            if g.r.chance(20) {
                let low = g.lanes_const(ty, |_| u32::MAX as u64);
                return g.bin(BinOp::And, x, low);
            }
            if g.r.chance(15) {
                let c = g.r.pick(&[3, 1 << 31, u32::MAX as u64, 1 << 32, 0x9e37_79b1, u64::MAX]);
                return g.lanes_const(ty, |_| c);
            }
            if g.r.chance(20) {
                let by = if g.r.chance(60) { 32 } else { 28 + g.r.below(20) as u64 };
                let by = g.lanes_const(ty, |_| by);
                return g.bin(BinOp::LShr, x, by);
            }
            let up = if g.r.chance(75) { 32 } else { 24 + g.r.below(16) as u64 };
            let down = if g.r.chance(85) { 32 } else { up };
            let (up, down) = (g.lanes_const(ty, |_| up), g.lanes_const(ty, |_| down));
            let x = g.bin(BinOp::Shl, x, up);
            let op = if g.r.chance(80) { BinOp::AShr } else { BinOp::LShr };
            g.bin(op, x, down)
        };
        let (x, y) = (factor(self), factor(self));
        let v = self.bin(BinOp::Mul, x, y);
        self.keep(v);
    }
    fn thirds(&mut self) {
        let sizes: &[Type] = if self.c.floats { &[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32] } else { &[Type::I8, Type::I16, Type::I32, Type::I64] };
        let s = self.r.pick(sizes);
        let ty = s.vec(16 / s.bytes());
        let Some(r) = self.region(false, 48) else { return };
        let (p, off, align, valid) = self.place(r, 48, 16);
        let m = self.mem_attr(r, align, valid, true);
        let from: [Value; 3] = std::array::from_fn(|k| self.raw(Inst::Load(ty, p, off + 16 * k as i32, m)));
        if self.r.chance(10) {
            let v = self.r.pick(&from);
            self.keep(v);
        }
        let n = ty.lanes() as usize;
        let mut order = vec![0, 1, 2];
        for k in 0..3 {
            order.swap(k, self.r.below(3));
        }
        if self.r.chance(50) {
            let at = 1 + self.r.below(3);
            order.insert(at, order[self.r.below(at)]);
        }
        let at = |which: usize, j: usize| 3 * j + which;
        let start = |g: &mut Self, which: usize| {
            let lanes = (0..n).map(|j| if at(which, j) < 2 * n { at(which, j) as u8 } else { 0 }).collect();
            let lanes = g.f.consts.push(lanes);
            g.raw(Inst::Shuffle(from[0], from[1], lanes))
        };
        let started: Option<[Value; 3]> = self.r.chance(60).then(|| std::array::from_fn(|which| start(self, which)));
        let mut parts: Vec<Value> = vec![];
        for which in order {
            let first = started.map_or_else(|| start(self, which), |s| s[which]);
            let lanes = (0..n).map(|j| if at(which, j) < 2 * n { j as u8 } else { (at(which, j) - n) as u8 }).collect();
            let lanes = self.f.consts.push(lanes);
            let part = self.raw(Inst::Shuffle(first, from[2], lanes));
            if self.r.chance(30) {
                let other = parts.last().copied().unwrap_or(part);
                let v = self.bin(if s.is_float() { BinOp::FMin } else { BinOp::Add }, part, other);
                self.keep(v);
            }
            parts.push(part);
        }
        parts.iter().for_each(|v| self.keep(*v));
        let Some(r) = self.region(true, 16).filter(|_| self.r.chance(70)) else { return };
        let op = if s.is_float() { BinOp::FMin } else { BinOp::Xor };
        let all = parts.into_iter().reduce(|a, b| self.bin(op, a, b)).unwrap();
        let all = self.canon(all);
        let (p, off, align, valid) = self.place(r, 16, 16);
        let m = self.mem_attr(r, align, valid, false);
        self.eff(Inst::Store(all, p, off, m));
        self.wrote(r);
    }
    fn lane_flags(&mut self) {
        let lanes = self.r.pick(if self.c.wide_vectors { &[2, 4, 8, 16, 32, 64] } else { &[2, 4, 8, 16, 32] });
        if lanes < 8 && !self.c.tiny_vectors {
            return;
        }
        let (flags, bytes) = (Type::B1.vec(lanes), Type::I8.vec(lanes));
        let make = |g: &mut Self| match g.pick_val(flags) {
            Some(v) if g.r.chance(50) => v,
            _ => {
                let x = g.operand(bytes);
                g.raw(Inst::Cast(CastOp::Trunc, flags, x))
            }
        };
        let (a, b) = (make(self), make(self));
        let wide = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64]).vec(lanes);
        let v = match self.r.below(10) {
            0 | 1 => {
                let op = loop {
                    let op = self.r.pick(&BinOp::ALL[..25]);
                    if !op.is_div() {
                        break op;
                    }
                };
                self.bin(op, a, b)
            }
            2 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev]);
                self.raw(Inst::Un(op, a))
            }
            3 => {
                let cc = self.r.pick(Cc::ALL);
                self.raw(Inst::Cmp(cc, a, b))
            }
            4 | 5 if wide.bytes() <= self.widest() => {
                let op = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
                self.raw(Inst::Cast(op, wide, a))
            }
            6 => {
                let (x, y) = (self.operand(bytes), self.operand(bytes));
                self.raw(Inst::Select(a, x, y))
            }
            7 => {
                let op = self.r.pick(&RedOp::ALL[..9]);
                self.raw(Inst::Reduce(op, a))
            }
            8 => self.raw(Inst::Un(UnOp::MoveMask, a)),
            _ => {
                let l = self.r.below(lanes as usize) as u8;
                self.keep(a);
                self.raw(Inst::Extract(b, l))
            }
        };
        self.keep(v);
    }
    fn float_shape(&mut self) {
        let s = self.r.pick(&[Type::F32, Type::F64]);
        let ty = if self.c.vectors && self.r.chance(40) {
            let n = self.r.pick(&[2, 4]);
            s.vec(if self.c.wide_vectors && self.r.chance(40) { 64 / s.scalar_bytes() } else { n })
        } else {
            s
        };
        let v = match self.r.below(8) {
            5.. => return self.clamped(),
            0 | 1 => {
                let part = |g: &mut Self| {
                    let v = g.operand(ty);
                    if g.r.chance(40) { g.raw(Inst::Un(UnOp::FNeg, v)) } else { v }
                };
                let (a, b, c) = (part(self), part(self), part(self));
                self.raw(Inst::Fma(a, b, c))
            }
            2 | 3 => {
                let (x, y) = (self.operand(s), self.operand(s));
                let cc = self.r.pick(Fcc::ALL);
                let c = self.raw(Inst::Fcmp(cc, x, y));
                let (zero, z) = (self.b().ins(Inst::Fconst(s, 0)), self.operand(s));
                let (a, b) = self.r.pick(&[(x, y), (y, x), (zero, z), (z, zero), (x, z), (z, x)]);
                self.raw(Inst::Select(c, a, b))
            }
            _ => {
                let from = if self.r.chance(15) { Type::B1 } else { self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]) };
                let to = self.r.pick(&[Type::B1, Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]);
                if from.is_float() == to.is_float() {
                    return;
                }
                let x = self.operand(from);
                self.convert(x, to);
                return;
            }
        };
        self.keep(v);
    }

    fn float_const(&mut self, ty: Type, x: f64) -> Value {
        let s = ty.scalar();
        let bits = if s == Type::F32 { (x as f32).to_bits() as u64 } else { x.to_bits() };
        if ty.is_vector() { self.lanes_const(ty, |_| bits) } else { self.b().ins(Inst::Fconst(s, bits)) }
    }
    fn clamped(&mut self) {
        let mut s = self.r.pick(&[Type::F32, Type::F64]);
        let to = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I32, Type::I32, Type::I64, Type::I64]);
        let signed = self.r.chance(60);
        let lanes = if self.c.vectors && signed && to == Type::I32 && self.r.chance(50) { self.r.pick(&[2, 4]) } else { 1 };
        let mut v = self.operand(s.vec(lanes));
        if self.r.chance(20) {
            let special = self.r.pick(&[f64::NAN, f64::NAN, 1e20, -1e20]);
            let c = self.float_const(s.vec(lanes), special);
            v = self.raw(Inst::BlackBox(c));
        }
        let exact = 2f64.powi(to.scalar_bits() as i32 - signed as i32);
        let mut held = 0;
        for _ in 0..1 + self.r.below(6) {
            let ty = s.vec(lanes);
            v = match self.r.below(14) {
                12 | 13 => {
                    let ends = [0.0, 0.0, 1.0, -1.0, 0.5, 255.0, exact - 1.0];
                    let (k, c) = (self.r.pick(&ends), self.r.pick(&ends));
                    let (k, c) = (self.float_const(ty, k), self.float_const(ty, c));
                    let (x, y) = if self.r.chance(50) { (c, v) } else { (v, c) };
                    let below = self.raw(Inst::Fcmp(Fcc::Lt, x, y));
                    let op = self.r.pick(&[BinOp::FMin, BinOp::FMax]);
                    let inner = if self.r.chance(80) { Inst::Bin(op, k, v) } else { Inst::Bin(op, v, k) };
                    let inner = self.raw(inner);
                    let (a, b) = if self.r.chance(80) { (inner, c) } else { (c, inner) };
                    self.raw(Inst::Select(below, a, b))
                }
                0..=2 => {
                    let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound, UnOp::FSqrt]);
                    self.raw(Inst::Un(op, v))
                }
                3 => {
                    let (op, to) = if s == Type::F32 { (CastOp::FpExt, Type::F64) } else { (CastOp::FpTrunc, Type::F32) };
                    s = to;
                    self.raw(Inst::Cast(op, to.vec(lanes), v))
                }
                k => {
                    let edge = if self.r.chance(80) { exact } else { 2f64.powi(self.r.pick(&[31, 7, 3])) };
                    let near = self.r.pick(&[0.0, -0.5, -0.5, -1.0, 1.0, 3.0, -3.0]);
                    held = if self.r.chance(75) { 1 - held } else { held };
                    let above = if self.r.chance(85) { held == 1 } else { self.r.chance(50) };
                    let c = match self.r.below(10) {
                        0..=5 if above => edge + near,
                        0..=5 => near - if signed { edge } else { 0.0 },
                        6 | 7 => near,
                        _ => self.r.pick(&[1e30, -1e30, edge * 1.0001]),
                    };
                    let op = if k < 6 { self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMul, BinOp::FDiv]) } else { [BinOp::FMax, BinOp::FMin][held] };
                    let c = self.float_const(ty, c);
                    let (a, b) = if self.r.chance(50) { (v, c) } else { (c, v) };
                    self.raw(Inst::Bin(op, a, b))
                }
            };
        }
        let r = self.raw(Inst::Cast(if signed { CastOp::FpToSi } else { CastOp::FpToUi }, to.vec(lanes), v));
        self.keep(r);
    }

    pub(super) fn shape(&mut self, depth: usize) -> bool {
        let c = self.c;
        let on = |b: bool, w: usize| if b { w } else { 0 };
        let nest = depth < 4 && self.f.blocks.len() < 120;
        let w = [16, 16, on(c.memory, 5), on(c.memory, 4), on(c.memory, 8), on(c.memory, 3), on(c.memory, 5), on(c.memory && c.atomics, 5), 1, on(c.loops, 3), on(c.loops, 1), on(c.loops && c.memory && c.traps, 1), on(nest, 3), on(c.vectors, 18), on(c.floats, 6), on(c.vectors && c.masks, 14)];
        match self.r.weighted(&w) {
            0 => return self.use_condition(depth),
            1 => self.arithmetic_shape(),
            2 => self.update_in_place(),
            3 => self.converted_store(),
            4 => self.long_address(),
            5 => self.pointers(),
            6 => self.block_operation(),
            7 => self.atomic_shape(),
            8 => self.machine_shape(),
            9 => self.rotation(),
            10 => self.two_entry_cycle(),
            11 => self.long_before_its_count(),
            12 => return self.varied_switch(depth),
            13 => self.vector_shape(),
            14 => self.float_shape(),
            _ => self.masks(),
        }
        true
    }
}
