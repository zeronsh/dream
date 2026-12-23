use super::*;

impl Gen<'_> {
    pub(super) fn some_vector(&mut self) -> Type {
        loop {
            let ty = self.vec_ty();
            if ty.scalar() != Type::B1 {
                return ty;
            }
        }
    }
    fn compared_lanes(&mut self, ty: Type) -> Value {
        let float = match ty.scalar_bytes() {
            4 => Some(Type::F32),
            8 => Some(Type::F64),
            _ => None,
        };
        if let Some(s) = float.filter(|_| self.c.floats && self.r.chance(35)) {
            let of = s.vec(ty.lanes());
            let (a, b, cc) = (self.operand(of), self.operand(of), self.r.pick(Fcc::ALL));
            return self.raw(Inst::Fcmp(cc, a, b));
        }
        let (a, b, cc) = (self.operand(ty), self.operand(ty), self.r.pick(Cc::ALL));
        self.raw(Inst::Cmp(cc, a, b))
    }
    fn counted_lanes(&mut self, ty: Type, most: u64) -> Value {
        let s = ty.scalar();
        let x = self.val(s);
        let most = self.iconst(s, most as i64);
        let n = self.raw(Inst::Bin(BinOp::UMin, x, most));
        self.lanes_before(ty, n)
    }
    fn lanes_before(&mut self, ty: Type, n: Value) -> Value {
        let n = self.raw(Inst::Splat(ty, n));
        let mut k = 0;
        let steps = self.lanes_const(ty, |_| {
            k += 1;
            k - 1
        });
        if self.r.chance(50) { self.raw(Inst::Cmp(Cc::Ult, steps, n)) } else { self.raw(Inst::Cmp(Cc::Ugt, n, steps)) }
    }
    pub(super) fn lane_mask(&mut self, ty: Type, depth: u32) -> Value {
        let (s, lanes, ones) = (ty.scalar(), ty.lanes(), crate::sem::mask(ty.scalar_bits()));
        let leaf = depth == 0;
        match self.r.weighted(&[40, 12, 6, 6, 6, if leaf { 0 } else { 40 }, if leaf { 0 } else { 10 }, if leaf { 0 } else { 10 }]) {
            0 => self.compared_lanes(ty),
            1 if self.r.chance(30) => {
                let (x, bits) = (self.val(s), self.r.pick(&[0x103, 0x107, 0x10f, 0x11f, 0x1ff, 0xff07, -0x100, -1]));
                let bits = self.iconst(s, bits);
                let n = self.raw(Inst::Bin(BinOp::And, x, bits));
                self.lanes_before(ty, n)
            }
            1 => {
                let most = self.r.below(lanes as usize + 1) as u64;
                self.counted_lanes(ty, most)
            }
            2 => self.lanes_const(ty, |r| if r.chance(50) { ones } else { 0 }),
            3 => {
                let x = self.operand(Type::I8.vec(lanes));
                let flags = self.raw(Inst::Cast(CastOp::Trunc, Type::B1.vec(lanes), x));
                self.raw(Inst::Cast(CastOp::Sext, ty, flags))
            }
            4 => {
                let c = self.val(Type::B1);
                let c = self.raw(Inst::Cast(CastOp::Sext, s, c));
                self.raw(Inst::Splat(ty, c))
            }
            5 => {
                let (a, b) = (self.lane_mask(ty, depth - 1), self.lane_mask(ty, depth - 1));
                let op = self.r.pick(&[BinOp::And, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::AndNot]);
                self.raw(Inst::Bin(op, a, b))
            }
            6 => {
                let a = self.lane_mask(ty, depth - 1);
                self.raw(Inst::Un(UnOp::Not, a))
            }
            _ => {
                let (a, b, c) = (self.lane_mask(ty, depth - 1), self.lane_mask(ty, depth - 1), self.lane_mask(ty, depth - 1));
                self.raw(Inst::Select(a, b, c))
            }
        }
    }
    fn masked_access(&mut self, ty: Type) {
        let (n, lanes) = (ty.scalar_bytes() as i64, ty.lanes() as i64);
        let store = self.r.chance(50);
        let Some(r) = self.region(store, n as u32) else { return };
        let mask = ty.mask();
        if self.r.chance(10) {
            let zero = self.iconst(mask.scalar(), 0);
            let zero = self.raw(Inst::BlackBox(zero));
            let none = self.raw(Inst::Splat(mask, zero));
            let m = self.lane_mask(mask, 1);
            let m = self.raw(Inst::Bin(BinOp::And, m, none));
            let far = if self.r.chance(50) {
                let low = self.iconst(Type::I64, 8);
                self.raw(Inst::Cast(CastOp::IntToPtr, Type::PTR, low))
            } else {
                r.ptr
            };
            return self.masked_at(ty, m, far, 1 << 20, Mem::align(1), store, r);
        }
        let room = (r.size as i64 / n - 1) as usize;
        let off = match self.r.below(4) {
            0 => -(self.r.range(0, lanes as usize - 1) as i64),
            1 => (room - self.r.below((lanes as usize).min(room + 1))) as i64,
            _ => self.r.range(0, room) as i64,
        } * n;
        let inside = |k: i64| off + k * n >= 0 && off + (k + 1) * n <= r.size as i64;
        let fits = (0..lanes).filter(|k| inside(*k)).count() as i64;
        let ones = crate::sem::mask(mask.scalar_bits());
        let m = if off >= 0 && self.r.chance(40) {
            self.counted_lanes(mask, fits as u64)
        } else {
            let m = self.lane_mask(mask, 2);
            if fits == lanes {
                m
            } else {
                let mut k = -1;
                let part = self.lanes_const(mask, |_| {
                    k += 1;
                    if inside(k) { ones } else { 0 }
                });
                match self.r.below(3) {
                    0 => {
                        let zero = self.lanes_const(mask, |_| 0);
                        self.raw(Inst::Select(part, m, zero))
                    }
                    1 => {
                        let out = self.raw(Inst::Un(UnOp::Not, part));
                        self.raw(Inst::Bin(BinOp::AndNot, m, out))
                    }
                    _ => self.raw(Inst::Bin(BinOp::And, part, m)),
                }
            }
        };
        let align = if self.r.chance(70) { (r.align as i64 | off | 64) & -(r.align as i64 | off | 64) } else { 1 };
        let mut mem = Mem::align(align as u32);
        if let Some(a) = self.classes.get(&r.group).filter(|_| self.r.chance(80)) {
            mem = mem.alias(*a);
        }
        if !store && r.constant && self.r.chance(40) {
            mem = mem.with(Mem::INVARIANT);
        }
        let (p, off) = if self.r.chance(30) { (self.raw(Inst::Addr { base: r.ptr, index: Value::NONE, scale: 1, disp: off as i32 }), 0) } else { (r.ptr, off as i32) };
        self.masked_at(ty, m, p, off, mem, store, r);
    }
    fn masked_at(&mut self, ty: Type, mask: Value, p: Value, off: i32, mem: Mem, store: bool, r: Region) {
        if store {
            let v = self.operand(ty);
            let v = self.canon(v);
            self.eff(Inst::MaskStore(v, mask, p, off, mem));
            self.wrote(r);
            return;
        }
        let v = self.ins(Inst::MaskLoad(ty, mask, p, off, mem));
        if self.r.chance(40) {
            let other = self.operand(ty);
            let (a, b) = if self.r.chance(80) { (v, other) } else { (other, v) };
            self.ins(Inst::Select(mask, a, b));
        }
    }
    fn stored_mask(&mut self) {
        let bytes = self.r.pick(&[16, 32, 64]).min(self.widest());
        let one = self.r.pick(&INT_TYS);
        let ty = one.vec(bytes / one.bytes());
        let mut m = self.lane_mask(ty, 1);
        if ty.lanes() > 2 && self.r.chance(75) {
            let n = ty.lanes() / 2;
            let first = self.r.pick(&[0, 0, n]);
            let half = self.f.consts.push((first as u8..(first + n) as u8).collect::<Vec<u8>>().into());
            m = self.raw(Inst::Shuffle(m, m, half));
        }
        let bits = self.raw(Inst::Un(UnOp::MoveMask, m));
        let size = self.f.ty(bits).bytes();
        let Some(r) = self.region(true, size) else { return };
        let (p, off, align, valid) = self.place(r, size, size);
        let mem = self.mem_attr(r, align, valid, false);
        self.eff(Inst::Store(bits, p, off, mem));
        self.wrote(r);
        let t = self.f.ty(m);
        let (a, b) = (self.operand(t), self.operand(t));
        self.ins(Inst::Select(m, a, b));
    }
    pub(super) fn masks(&mut self) {
        let ty = self.some_vector();
        if self.c.memory && self.r.chance(60) {
            return self.masked_access(ty);
        }
        if self.c.memory && self.r.chance(8) {
            return self.stored_mask();
        }
        let mask = ty.mask();
        let m = self.lane_mask(mask, 2);
        match self.r.below(9) {
            0 | 1 => {
                let (a, b) = (self.operand(ty), self.operand(ty));
                let a = if self.r.chance(60) && !ty.is_float() {
                    let (x, op) = (self.operand(ty), self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::UMax, BinOp::SMin, BinOp::Xor]));
                    self.raw(Inst::Bin(op, a, x))
                } else {
                    a
                };
                let (a, b) = if self.r.chance(70) { (a, b) } else { (b, a) };
                self.ins(Inst::Select(m, a, b));
            }
            2 => {
                let bits = self.raw(Inst::Un(UnOp::MoveMask, m));
                let op = self.r.pick(&[UnOp::Popcnt, UnOp::Ctz, UnOp::Clz, UnOp::Not]);
                self.ins(Inst::Un(op, bits));
            }
            3 | 4 => {
                let bits = self.raw(Inst::Un(UnOp::MoveMask, m));
                let t = self.f.ty(bits);
                let all = crate::sem::mask(ty.lanes()) as i64;
                let all = if t == Type::I32 { all as i32 as i64 } else { all };
                let k = self.r.pick(&[0, 0, all, all, 1]);
                let (k, cc) = (self.iconst(t, k), self.r.pick(&[Cc::Eq, Cc::Ne]));
                self.ins(Inst::Cmp(cc, bits, k));
            }
            5 => {
                let x = self.operand(mask);
                let op = self.r.pick(&[BinOp::And, BinOp::Sub, BinOp::Add, BinOp::Or, BinOp::AndNot, BinOp::Xor]);
                let (a, b) = if self.r.chance(50) { (x, m) } else { (m, x) };
                self.ins(Inst::Bin(op, a, b));
            }
            6 => {
                let op = self.r.pick(&[RedOp::Add, RedOp::Or, RedOp::And, RedOp::Xor]);
                self.ins(Inst::Reduce(op, m));
            }
            7 => {
                let to = self.r.pick(&INT_TYS).vec(mask.lanes());
                if to == mask || to.bytes() > self.widest() {
                    return;
                }
                let other = if to.bytes() > mask.bytes() { self.raw(Inst::Cast(CastOp::Sext, to, m)) } else { self.raw(Inst::Cast(CastOp::Trunc, to, m)) };
                let (a, b) = (self.operand(to), self.operand(to));
                self.ins(Inst::Select(other, a, b));
            }
            _ => {
                let l = self.r.below(mask.lanes() as usize) as u8;
                self.vals.push((mask, m));
                self.ins(Inst::Extract(m, l));
            }
        }
    }
}
