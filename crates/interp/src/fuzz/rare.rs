use super::*;

impl Gen<'_> {
    pub(super) fn rare(&mut self, depth: usize) -> bool {
        let nest = depth < 4 && self.f.blocks.len() < 120;
        match self.r.below(24) {
            0..=2 if nest => return self.exhaustive_switch(depth),
            3..=5 if self.c.vectors && self.c.masks => self.merged(),
            6 if self.c.vectors => self.constant_flags(),
            7 | 8 if self.c.memory && self.mult <= 4 => self.nearly_equal(),
            9 if self.c.vectors && self.c.masks => self.flags_across_a_join(),
            10 | 11 if self.c.vectors => self.widened_lanes(),
            12 | 13 if self.c.vectors => self.placed_lane(),
            14 | 15 if self.c.memory => return self.changed_after_the_test(depth, nest),
            19 => self.widened_product(),
            20 if self.c.memory => self.words_that_overlap(),
            16..=18 => return self.long_number(depth, nest),
            21..=23 if nest => return self.asked_again(depth),
            _ => self.awkward_factor(),
        }
        true
    }

    fn exhaustive_switch(&mut self, depth: usize) -> bool {
        let ty = self.int_ty();
        let bits = ty.scalar_bits();
        let count = 1i64 << self.r.pick(&[0, 1, 1, 2, 2, 2, 3, 3, 4, 5, 7]);
        let (stride, first) = if self.r.chance(50) { (1, 0) } else { (self.r.pick(&[1, 1, 2, 3, -1, 40]), self.r.pick(&[0, 1, -3, 100, -128, 0x7fff_fff0])) };
        let key = |k: i64| crate::sem::sx((k * stride + first) as u64, bits);
        let mut keys: Vec<i64> = (0..count).map(key).collect();
        keys.sort();
        keys.dedup();
        if keys.len() != count as usize {
            return true;
        }
        let x = self.operand(ty);
        let m = self.iconst(ty, count - 1);
        let mut v = self.raw(Inst::Bin(BinOp::And, x, m));
        if (stride, first) != (1, 0) {
            let (s, o) = (self.iconst(ty, stride), self.iconst(ty, first));
            v = self.raw(Inst::Bin(BinOp::Mul, v, s));
            v = self.raw(Inst::Bin(BinOp::Add, v, o));
        }
        let impossible = self.r.chance(65);
        if !impossible {
            keys.retain(|_| self.r.chance(80));
        }
        if self.r.chance(35) {
            for _ in 0..self.r.range(1, 3) {
                let k = self.r.pick(&[-1, -2, count, count + 1, 200, i64::MAX, i64::MIN]);
                keys.push(crate::sem::sx(k as u64, bits));
            }
        }
        let mut seen = vec![];
        keys.retain(|k| {
            let new = !seen.contains(k);
            seen.push(*k);
            new
        });
        if self.r.chance(50) {
            for k in (1..keys.len()).rev() {
                let j = self.r.below(k + 1);
                keys.swap(k, j);
            }
        }
        let tys: Vec<Type> = (0..self.r.below(3)).map(|_| self.any_ty()).collect();
        let arms: Vec<Block> = (0..self.r.pick(&[1, 1, 2, 3, 4, 6])).map(|_| self.block_with(&tys)).collect();
        let mut used = vec![];
        let mut cases = vec![];
        for k in keys {
            let b = self.r.pick(&arms);
            if !used.contains(&b) {
                used.push(b);
            }
            let args = self.args(&tys);
            cases.push((k, self.target(b, &args)));
        }
        let default = if impossible || used.is_empty() {
            let b = self.block_with(&[]);
            if !impossible {
                used.push(b);
            }
            self.target(b, &[])
        } else {
            let args = self.args(&tys);
            self.target(used[0], &args)
        };
        if impossible {
            self.f.blocks[default.block].term = Term::Unreachable;
        }
        arms.iter().filter(|b| !used.contains(b)).for_each(|b| self.f.blocks[*b].term = Term::Unreachable);
        let cases = self.f.cases.extend(cases);
        self.b().term(Term::Switch { val: v, cases, default });
        self.arms(&used, depth, |_, _| true)
    }

    fn merged(&mut self) {
        let ty = self.some_vector();
        let s = ty.scalar();
        let (a, b, c) = (self.operand(ty), self.operand(ty), self.operand(ty));
        let what = self.r.below(8);
        let v = match what {
            0..=2 if s.is_float() => self.raw(Inst::Fma(a, b, c)),
            3 | 4 if s.is_float() => {
                let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FSqrt, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound]);
                self.raw(Inst::Un(op, a))
            }
            _ if s.is_float() => {
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax, BinOp::FCopysign]);
                let b = if op == BinOp::FCopysign { self.canon(b) } else { b };
                self.raw(Inst::Bin(op, a, b))
            }
            0 | 1 => {
                let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr, BinOp::Rotl, BinOp::Rotr]);
                let n = self.r.below(s.scalar_bits() as usize) as i64;
                let n = self.iconst(s, n);
                let n = if self.r.chance(80) { self.raw(Inst::Splat(ty, n)) } else { b };
                self.raw(Inst::Bin(op, a, n))
            }
            2 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Popcnt, UnOp::Bswap]);
                self.raw(Inst::Un(op, a))
            }
            3 => {
                let x = self.operand(s);
                self.raw(Inst::Splat(ty, x))
            }
            4 if s.scalar_bytes() > 1 => {
                let half = Type::int_of_bytes(s.scalar_bytes() / 2).vec(ty.lanes());
                let (x, op) = (self.operand(half), self.r.pick(&[CastOp::Zext, CastOp::Sext]));
                self.raw(Inst::Cast(op, ty, x))
            }
            5 => {
                let (x, y, op) = (self.operand(ty), self.r.pick(BinOp::ALL), self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]));
                let y = if matches!(y, BinOp::And | BinOp::Or | BinOp::Xor) { y } else { BinOp::Xor };
                let x = self.raw(Inst::Bin(y, x, b));
                self.raw(Inst::Bin(op, a, x))
            }
            _ => {
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot, BinOp::SMin, BinOp::UMax, BinOp::UAddSat, BinOp::SSubSat, BinOp::UMulHi]);
                self.raw(Inst::Bin(op, a, b))
            }
        };
        let m = self.lane_mask(ty.mask(), 1);
        let zero = self.lanes_const(ty, |_| 0);
        let other = self.val(ty);
        let pass = self.r.pick(&[a, a, b, c, zero, other]);
        let (x, y) = if self.r.chance(80) { (v, pass) } else { (pass, v) };
        self.ins(Inst::Select(m, x, y));
        if self.r.chance(25) {
            self.vals.push((ty, v));
        }
        if self.r.chance(40) {
            self.vals.push((ty, pass));
        }
    }

    fn widened(&mut self, half: Type, ty: Type) -> Value {
        let x = if half.bytes() * 2 <= self.widest() && self.r.chance(35) {
            let whole = half.scalar().vec(half.lanes() * 2);
            let v = self.operand(whole);
            let n = half.lanes() as u8;
            let first = self.r.pick(&[n, n, 0]);
            let m = self.f.consts.push((first..first + n).collect::<Vec<u8>>().into());
            self.raw(Inst::Shuffle(v, v, m))
        } else {
            self.operand(half)
        };
        let op = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
        self.raw(Inst::Cast(op, ty, x))
    }
    fn widened_product(&mut self) {
        let narrow = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I32]);
        let how = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
        let [a, b] = [0; 2].map(|_| {
            let x = self.operand(Type::I64);
            let x = self.raw(Inst::Cast(CastOp::Trunc, narrow, x));
            let how = if self.r.chance(90) { how } else { CastOp::Sext };
            self.raw(Inst::Cast(how, Type::I64, x))
        });
        let mut v = self.raw(Inst::Bin(BinOp::Mul, a, b));
        if self.r.chance(60) {
            let (base, op) = (self.operand(Type::I64), self.r.pick(&[BinOp::Add, BinOp::Sub]));
            let (a, b) = if self.r.chance(70) { (base, v) } else { (v, base) };
            v = self.raw(Inst::Bin(op, a, b));
        }
        self.keep(v);
    }

    fn widened_lanes(&mut self) {
        let ty = self.some_vector();
        let s = ty.scalar();
        if s.is_float() || s.scalar_bytes() < 2 || ty.bytes() < 16 && !self.c.tiny_vectors || ty.bytes() == 16 && !self.c.small_vectors {
            return;
        }
        let bits = s.scalar_bits();
        let half = Type::int_of_bytes(s.scalar_bytes() / 2).vec(ty.lanes());
        let w = self.widened(half, ty);
        let v = match self.r.below(4) {
            0 | 1 => {
                let k = self.r.below(bits as usize) as u64;
                let k = self.lanes_const(ty, |_| k);
                let op = self.r.pick(&[BinOp::Shl, BinOp::Shl, BinOp::LShr, BinOp::AShr, BinOp::Rotl, BinOp::Rotr]);
                self.raw(Inst::Bin(op, w, k))
            }
            2 => {
                let q = match self.r.below(3) {
                    0 => self.widened(half, ty),
                    1 => {
                        let edge = 1u64 << (bits / 2 - self.r.below(2) as u32);
                        let k = self.r.pick(&[edge - 1, edge, edge + 1, 3, 1, 0, edge.wrapping_neg(), !edge, u64::MAX]);
                        self.lanes_const(ty, |_| k)
                    }
                    _ => self.operand(ty),
                };
                let (a, b) = if self.r.chance(50) { (w, q) } else { (q, w) };
                let v = self.raw(Inst::Bin(BinOp::Mul, a, b));
                if self.r.chance(40) {
                    v
                } else {
                    let (base, op) = (self.operand(ty), self.r.pick(&[BinOp::Add, BinOp::Sub]));
                    let (a, b) = if self.r.chance(70) { (base, v) } else { (v, base) };
                    self.raw(Inst::Bin(op, a, b))
                }
            }
            _ => {
                let q = if self.r.chance(40) { self.widened(half, ty) } else { self.operand(ty) };
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Sub, BinOp::SMin, BinOp::UMax]);
                let (a, b) = if self.r.chance(50) { (w, q) } else { (q, w) };
                self.raw(Inst::Bin(op, a, b))
            }
        };
        self.vals.push((ty, v));
        if self.r.chance(15) {
            self.vals.push((ty, w));
        }
    }
    fn words_that_overlap(&mut self) {
        let part = self.r.pick(&[Type::I8, Type::I16, Type::I16, Type::I32]);
        let size = 4 * self.r.range(3, 6) as u32;
        let align = self.r.pick(&[2, 4, 8]);
        let slot = self.b().slot(size, align);
        let p = self.raw(Inst::SlotAddr(slot, 0));
        for at in (0..size).step_by(part.bytes() as usize) {
            let v = self.operand(part);
            self.eff(Inst::Store(v, p, at as i32, Mem::align(1)));
        }
        let from = 4 * self.r.below((size / 4 - 2) as usize) as u32;
        let mut reads = vec![(Type::I32, from), (Type::I64, from), (Type::I64, from + 4), (Type::I32, from + 8)];
        reads.retain(|_| self.r.chance(90));
        for _ in 0..self.r.below(3) {
            let ty = self.r.pick(&[Type::I32, Type::I64]);
            let step = self.r.pick(&[4, part.bytes()]);
            reads.push((ty, step * self.r.below(((size - ty.bytes()) / step) as usize + 1) as u32));
        }
        for k in (1..reads.len()).rev() {
            reads.swap(k, self.r.below(k + 1));
        }
        let change = self.r.below(reads.len() + 1);
        for (k, (ty, at)) in reads.into_iter().enumerate() {
            if k == change {
                let v = self.operand(part);
                let at = part.bytes() * self.r.below((size / part.bytes()) as usize) as u32;
                self.eff(Inst::Store(v, p, at as i32, Mem::align(1)));
            }
            let v = self.raw(Inst::Load(ty, p, at as i32, Mem::align(1)));
            self.keep(v);
        }
    }

    fn long_number(&mut self, depth: usize, nest: bool) -> bool {
        let words = self.r.pick(&[2, 3, 3, 4, 6, 12]);
        let subtracts = self.r.chance(50);
        let place = if self.c.memory && self.r.chance(65) {
            let slot = self.b().slot(8 * words as u32, 8);
            let p = self.raw(Inst::SlotAddr(slot, 0));
            for k in 0..words {
                let v = self.operand(Type::I64);
                self.eff(Inst::Store(v, p, 8 * k as i32, Mem::align(8)));
            }
            Some(p)
        } else {
            None
        };
        let mut carry = if self.r.chance(60) { None } else if self.r.chance(40) { Some(self.iconst(Type::B1, 1)) } else { Some(self.val(Type::B1)) };
        for k in 0..words {
            let at = 8 * k as i32;
            let a = match place {
                Some(p) => self.raw(Inst::Load(Type::I64, p, at, Mem::align(8))),
                None => self.operand(Type::I64),
            };
            let b = if self.r.chance(30) {
                let c = self.r.pick(&[0, 1, -1, 128, -128, 1 << 40, i64::MIN]);
                self.iconst(Type::I64, c)
            } else {
                self.operand(Type::I64)
            };
            let (a, b) = if self.r.chance(20) { (b, a) } else { (a, b) };
            let turns = self.r.chance(8);
            let (v, out) = match carry {
                None => self.b().ins2(Inst::Ovf(if subtracts != turns { CkOp::USub } else { CkOp::UAdd }, a, b)),
                Some(c) => self.b().ins2(Inst::Carry(subtracts != turns, a, b, c)),
            };
            match place {
                Some(p) if self.r.chance(85) => self.eff(Inst::Store(v, p, at, Mem::align(8))),
                _ => self.keep(v),
            }
            for _ in 0..self.r.pick(&[0, 0, 0, 1, 2]) {
                let (x, y) = (self.val(Type::I64), self.val(Type::I64));
                let (op, by) = (self.r.pick(&[BinOp::Add, BinOp::Mul, BinOp::Shl, BinOp::Xor]), self.r.pick(&[0, 0, 1, 3]));
                let between = match self.r.below(4) {
                    3 if let Some(p) = place => {
                        let base = self.raw(Inst::Addr { base: p, index: x, scale: 1, disp: 0 });
                        let disp = self.r.pick(&[0, 8, 24]);
                        let end = self.raw(Inst::Addr { base, index: y, scale: 1, disp });
                        let [from, to] = [p, end].map(|v| self.raw(Inst::Cast(CastOp::Bitcast, Type::I64, v)));
                        self.raw(Inst::Bin(BinOp::Sub, to, from))
                    }
                    0 => {
                        let by = self.iconst(Type::I64, by);
                        let y = self.raw(Inst::Bin(BinOp::Shl, y, by));
                        self.raw(Inst::Bin(BinOp::Add, x, y))
                    }
                    1 => self.iconst(Type::I64, 0),
                    _ => self.raw(Inst::Bin(op, x, y)),
                };
                self.keep(between);
            }
            if self.r.chance(15) {
                self.keep(out);
            }
            carry = Some(out);
        }
        let last = carry.unwrap();
        match self.r.below(4) {
            0 if nest => {
                let (t, e) = (self.f.add_block(), self.f.add_block());
                let (then, els) = (self.target(t, &[]), self.target(e, &[]));
                self.b().term(Term::Br { cond: last, then, els, hint: Hint::None });
                return self.arms(&[t, e], depth, |_, _| true);
            }
            1 => {
                let (x, y) = (self.operand(Type::I64), self.operand(Type::I64));
                self.ins(Inst::Select(last, x, y));
            }
            2 => {
                let one = self.raw(Inst::Cast(CastOp::Zext, Type::I64, last));
                let x = self.operand(Type::I64);
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub]);
                self.ins(Inst::Bin(op, x, one));
            }
            _ => self.keep(last),
        }
        true
    }

    fn asked_again(&mut self, depth: usize) -> bool {
        let ty = self.r.pick(&[Type::I8, Type::I32, Type::I32, Type::I64, Type::I64]);
        let place = if self.c.memory && self.r.chance(40) {
            let slot = self.b().slot(16, 8);
            let p = self.raw(Inst::SlotAddr(slot, 0));
            let v = self.operand(Type::I64);
            self.eff(Inst::Store(v, p, 0, Mem::align(8)));
            Some(p)
        } else {
            None
        };
        let x = self.operand(ty);
        let y = if self.r.chance(40) { let k = self.r.pick(&[0, 1, 5, 100, -1]); self.iconst(ty, k) } else { self.operand(ty) };
        let left = |g: &mut Self| match place {
            Some(p) => g.raw(Inst::Load(ty, p, 0, Mem::align(8))),
            None => x,
        };
        let cc = self.r.pick(&[Cc::Eq, Cc::Slt, Cc::Ult, Cc::Uge, Cc::Sgt]);
        let a = left(self);
        let c = self.raw(Inst::Cmp(cc, a, y));
        let tys: Vec<Type> = (0..self.r.below(4)).map(|_| self.r.pick(&[Type::I64, Type::I64, Type::I32, Type::F64])).collect();
        let blocks = [(); 2].map(|_| if self.r.chance(60) { self.block_with(&tys) } else { self.f.add_block() });
        let mut to = blocks.map(|b| {
            let given: Vec<Value> = self.f.blocks[b].params.iter().map(|v| self.f.ty(*v)).collect::<Vec<_>>().into_iter().map(|t| {
                let k = self.r.pick(&[0, 0, 1, 7]);
                if t.is_float() || self.r.chance(35) { self.operand(t) } else { self.iconst(t, k) }
            }).collect();
            self.target(b, &given)
        }).into_iter();
        self.b().term(Term::Br { cond: c, then: to.next().unwrap(), els: to.next().unwrap(), hint: Hint::None });
        self.arms(&blocks, depth, |g, _| {
            for _ in 0..g.r.range(1, 3) {
                let (v, w) = (g.operand(Type::I64), g.operand(Type::I64));
                match (g.r.below(5), place) {
                    (0 | 1, _) => {
                        let op = g.r.pick(&[CkOp::SAdd, CkOp::SAdd, CkOp::UAdd]);
                        let (sum, over) = g.b().ins2(Inst::Ovf(op, v, w));
                        let kept = g.raw(Inst::Select(over, v, sum));
                        g.keep(kept);
                    }
                    (2 | 3, Some(p)) => g.eff(Inst::Store(v, p, 0, Mem::align(8))),
                    _ => {
                        let sum = g.raw(Inst::Bin(BinOp::Add, v, w));
                        let kept = if g.r.chance(60) {
                            let zero = g.iconst(Type::I64, 0);
                            let cc = g.r.pick(&[Cc::Eq, Cc::Slt, Cc::Ne]);
                            let c = g.raw(Inst::Cmp(cc, sum, zero));
                            let other = g.operand(Type::I64);
                            g.raw(Inst::Select(c, other, sum))
                        } else {
                            sum
                        };
                        g.keep(kept);
                    }
                }
            }
            let cc = if g.r.chance(50) { cc } else { g.r.pick(&[Cc::Eq, Cc::Ne, Cc::Slt, Cc::Ule]) };
            let a = left(g);
            let again = g.raw(Inst::Cmp(cc, a, y));
            let (v, w) = (g.operand(Type::I64), g.operand(Type::I64));
            g.ins(Inst::Select(again, v, w));
            true
        })
    }

    fn changed_after_the_test(&mut self, depth: usize, nest: bool) -> bool {
        let ty = self.r.pick(&[Type::I32, Type::I64]);
        let size = self.r.pick(&[8u32, 16, 16, 24, 32, 48]);
        let slots = [0; 2].map(|_| self.b().slot(size, 16));
        let [a, b] = slots.map(|s| self.raw(Inst::SlotAddr(s, 0)));
        for at in (0..size as i32).step_by(8) {
            let v = self.operand(Type::I64);
            self.eff(Inst::Store(v, a, at, Mem::align(8)));
            self.eff(Inst::Store(v, b, at, Mem::align(8)));
        }
        let old = self.raw(Inst::Load(ty, a, 0, Mem::align(8)));
        let c = if self.r.chance(50) {
            let e = if self.r.chance(70) { old } else { self.operand(ty) };
            let n = self.operand(ty);
            let order = self.r.pick(Order::ALL);
            self.b().ins2(Inst::CmpXchg(a, e, n, order)).1
        } else {
            let n = self.r.pick(&[size, size, 8, size - 1, 5]);
            let n = self.iconst(Type::I64, n as i64);
            self.raw(Inst::MemEq(a, b, n))
        };
        for _ in 0..self.r.range(1, 2) {
            if self.r.chance(70) {
                let v = self.operand(ty);
                let to = self.r.pick(&[a, a, b]);
                self.eff(Inst::Store(v, to, 0, Mem::align(8)));
            } else {
                let v = self.raw(Inst::Load(ty, a, 0, Mem::align(8)));
                self.keep(v);
            }
        }
        if !nest || self.r.chance(40) {
            let (x, y) = (self.operand(Type::I64), self.operand(Type::I64));
            self.ins(Inst::Select(c, x, y));
            return true;
        }
        let (t, e) = (self.f.add_block(), self.f.add_block());
        let (then, els) = (self.target(t, &[]), self.target(e, &[]));
        self.b().term(Term::Br { cond: c, then, els, hint: Hint::None });
        self.arms(&[t, e], depth, |_, _| true)
    }

    fn placed_lane(&mut self) {
        let ty = self.some_vector();
        let s = ty.scalar();
        let one = |g: &mut Self| {
            let wide = g.r.pick(&[Type::I32, Type::I64, Type::I64]);
            if s.is_gpr() && wide.scalar_bits() > s.scalar_bits() && g.r.chance(70) {
                let x = g.operand(wide);
                g.raw(Inst::Cast(CastOp::Trunc, s, x))
            } else {
                g.operand(s)
            }
        };
        let mut v = match self.r.below(5) {
            0 | 1 => self.lanes_const(ty, |_| 0),
            2 | 3 => {
                let x = one(self);
                self.raw(Inst::Splat(ty, x))
            }
            _ => self.operand(ty),
        };
        for _ in 0..self.r.range(1, 2) {
            let x = one(self);
            let lane = if self.r.chance(45) { 0 } else { self.r.below(ty.lanes() as usize) as u8 };
            v = self.raw(Inst::Insert(v, x, lane));
        }
        self.vals.push((ty, v));
        let x = self.r.below(ty.lanes() as usize) as u8;
        let x = self.ins(Inst::Extract(v, x));
        if s.is_gpr() && s.scalar_bits() < 64 {
            let op = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
            self.ins(Inst::Cast(op, Type::I64, x));
        }
    }

    fn flags_across_a_join(&mut self) {
        let ty = self.some_vector();
        let flags = if self.r.chance(50) { ty.mask() } else { Type::B1.vec(ty.lanes()) };
        if flags.bytes() < 8 && !self.c.tiny_vectors {
            return;
        }
        let tys = vec![flags; self.r.range(2, 12)];
        let join = self.block_with(&tys);
        let ones = if flags == ty.mask() { crate::sem::mask(flags.scalar_bits()) } else { 1 };
        let ways = [0; 2].map(|_| {
            tys.iter()
                .map(|_| {
                    let same = self.r.chance(50);
                    match self.r.below(5) {
                        0 | 1 => self.lanes_const(flags, |r| if same { ones } else { r.below(2) as u64 * ones }),
                        2 => self.lanes_const(flags, |_| 0),
                        _ => {
                            let m = self.lane_mask(ty.mask(), 0);
                            if flags == ty.mask() { m } else { self.raw(Inst::Cast(CastOp::Trunc, flags, m)) }
                        }
                    }
                })
                .collect::<Vec<_>>()
        });
        let c = self.val(Type::B1);
        self.b().br(c, join, &ways[0], join, &ways[1]);
        self.cur = join;
        let mut v = self.operand(ty);
        for m in self.f.blocks[join].params.clone() {
            let m = if flags == ty.mask() { m } else { self.raw(Inst::Cast(CastOp::Sext, ty.mask(), m)) };
            let w = self.operand(ty);
            v = if self.r.chance(50) { self.raw(Inst::Select(m, v, w)) } else { self.raw(Inst::Select(m, w, v)) };
        }
        self.vals.push((ty, v));
    }

    fn constant_flags(&mut self) {
        let ty = self.some_vector();
        let flags = Type::B1.vec(ty.lanes());
        let bytes = Type::I8.vec(ty.lanes());
        if bytes.bytes() < 8 && !self.c.tiny_vectors {
            return;
        }
        let x = self.operand(bytes);
        let some = self.raw(Inst::Cast(CastOp::Trunc, flags, x));
        let mut varies = false;
        let fixed = if self.r.chance(25) {
            let x = self.operand(bytes);
            self.raw(Inst::Cast(CastOp::Trunc, flags, x))
        } else if self.r.chance(60) {
            let k = self.r.below(4) as i64;
            varies = k > 1;
            let k = if varies { self.val(Type::B1) } else { self.iconst(Type::B1, k) };
            self.raw(Inst::Splat(flags, k))
        } else {
            self.lanes_const(flags, |r| r.below(2) as u64)
        };
        let (a, b) = if self.r.chance(50) { (some, fixed) } else { (fixed, some) };
        let v = match self.r.below(4) {
            k if k == 0 || varies && k < 3 => {
                let cc = self.r.pick(Cc::ALL);
                self.raw(Inst::Cmp(cc, a, b))
            }
            1 => self.raw(Inst::Select(some, fixed, some)),
            _ => {
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot]);
                self.raw(Inst::Bin(op, a, b))
            }
        };
        let v = if self.r.chance(80) { v } else { fixed };
        if self.r.chance(25) {
            self.ins(Inst::Un(UnOp::MoveMask, v));
        }
        let mask = ty.mask();
        let m = if self.f.ty(v) == mask { v } else { self.raw(Inst::Cast(CastOp::Sext, mask, v)) };
        let (p, q) = (self.operand(ty), self.operand(ty));
        self.ins(Inst::Select(m, p, q));
        if self.f.ty(v) == flags && self.r.chance(50) {
            let (p, q) = (self.operand(bytes), self.operand(bytes));
            self.ins(Inst::Select(v, p, q));
        }
    }

    fn nearly_equal(&mut self) {
        let size = self.r.pick(&[24u32, 40, 64, 72, 100, 129, 200, 320]);
        self.cost += self.mult * size as u64 / 2;
        let [a, b] = [0; 2].map(|_| {
            let slot = self.b().slot(size, 8);
            self.raw(Inst::SlotAddr(slot, 0))
        });
        let whole = self.iconst(Type::I64, size as i64);
        let fill = self.operand(Type::I8);
        self.eff(Inst::MemSet(a, fill, whole, 3));
        for _ in 0..self.r.below(3) {
            let (v, at) = (self.val(Type::I64), self.r.below(size as usize - 7) as i32);
            self.eff(Inst::Store(v, a, at, Mem::align(1)));
        }
        self.eff(Inst::MemCopy(b, a, whole, 3));
        if self.r.chance(75) {
            let at = if self.r.chance(50) {
                let k = self.r.below(size as usize) as i64;
                self.iconst(Type::I64, k)
            } else {
                let x = self.val(Type::I64);
                self.raw(Inst::Bin(BinOp::URem, x, whole))
            };
            let base = self.r.pick(&[a, b]);
            let p = self.raw(Inst::Addr { base, index: at, scale: 1, disp: 0 });
            let old = self.raw(Inst::Load(Type::I8, p, 0, Mem::align(1)));
            let bit = 1i64 << self.r.below(8);
            let bit = self.iconst(Type::I8, bit as i8 as i64);
            let new = self.raw(Inst::Bin(BinOp::Xor, old, bit));
            self.eff(Inst::Store(new, p, 0, Mem::align(1)));
        }
        let start = if self.r.chance(60) { 0 } else { self.r.below(20) as u32 };
        let most = size - start;
        let n = match self.r.below(4) {
            0 => self.iconst(Type::I64, most as i64),
            1 => {
                let k = self.r.below(most as usize + 1) as i64;
                self.iconst(Type::I64, k)
            }
            _ => {
                let (x, k) = (self.val(Type::I64), self.iconst(Type::I64, most as i64 + 1));
                self.raw(Inst::Bin(BinOp::URem, x, k))
            }
        };
        let [p, q] = [a, b].map(|base| self.raw(Inst::Addr { base, index: Value::NONE, scale: 1, disp: start as i32 }));
        if self.r.chance(50) {
            self.ins(Inst::MemEq(p, q, n));
            return;
        }
        let v = self.raw(Inst::MemCmp(p, q, n));
        let (cc, zero) = (self.r.pick(&[Cc::Slt, Cc::Sgt, Cc::Eq, Cc::Sle]), self.iconst(Type::I32, 0));
        self.ins(Inst::Cmp(cc, v, zero));
    }

    fn awkward_factor(&mut self) {
        let ty = self.int_ty();
        let bits = ty.scalar_bits();
        let k = self.r.pick(&[1i64, 3, 5, 9, 15, 25, 27, 45, 81, 7, 11]).wrapping_shl(self.r.below(bits as usize) as u32);
        let k = k.wrapping_add(self.r.pick(&[0, 0, 0, 1, -1]));
        let k = crate::sem::sx(if self.r.chance(30) { k.wrapping_neg() } else { k } as u64, bits);
        let x = self.operand(ty);
        let c = self.iconst(ty, k);
        if k == 0 || self.r.chance(50) {
            self.ins(Inst::Bin(BinOp::Mul, x, c));
            return;
        }
        let op = self.r.pick(&[BinOp::UDiv, BinOp::URem, BinOp::SDiv, BinOp::SRem]);
        if k == -1 && matches!(op, BinOp::SDiv | BinOp::SRem) {
            return;
        }
        self.ins(Inst::Bin(op, x, c));
    }
}
