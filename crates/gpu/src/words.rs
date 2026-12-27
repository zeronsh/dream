use dream_ir::{BinOp, Block, Builder, CastOp, Cc, CkOp, Fcc, Inst, Type, UnOp, Value};
use dream_opt::fold;

#[derive(Clone, Copy, Debug)]
pub struct Part {
    pub ty: Type,
    pub lo: Value,
    pub hi: Value,
}

pub type Pair = (Value, Value);

pub struct Words<'a> {
    pub b: Builder<'a>,
}

impl Words<'_> {
    pub fn int(&mut self, v: i64) -> Value {
        self.b.iconst(Type::I32, v)
    }
    pub fn bin(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        use BinOp::*;
        let ty = self.b.f.ty(a);
        let (x, y) = (self.b.f.as_iconst(a), self.b.f.as_iconst(b));
        if ty.is_int() {
            if let (Some(x), Some(y)) = (x, y)
                && let Some(k) = fold::bin(op, ty, x as u64 & fold::mask(ty.scalar_bits()), y as u64 & fold::mask(ty.scalar_bits()))
            {
                return self.b.iconst(ty, k as i64);
            }
            let whole = if ty == Type::B1 { 1 } else { -1 };
            match (op, x, y) {
                (Add | Or | Xor, Some(0), _) => return b,
                (Add | Sub | Or | Xor | Shl | LShr | AShr | Rotl | Rotr | AndNot, _, Some(0)) | (Mul | UDiv, _, Some(1)) => return a,
                (And, _, Some(k)) if ty != Type::B1 && k == whole || ty == Type::B1 && k & 1 == 1 => return a,
                (And | Mul, _, Some(0)) => return b,
                (And | Mul, Some(0), _) => return a,
                _ => {}
            }
        }
        self.b.bin(op, a, b)
    }
    pub fn with(&mut self, op: BinOp, a: Value, k: i64) -> Value {
        let k = self.int(k);
        self.bin(op, a, k)
    }
    pub fn add(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::Add, a, b)
    }
    pub fn sub(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::Sub, a, b)
    }
    pub fn mul(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::Mul, a, b)
    }
    pub fn and(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::And, a, b)
    }
    pub fn or(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::Or, a, b)
    }
    pub fn xor(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::Xor, a, b)
    }
    pub fn cmp(&mut self, cc: Cc, a: Value, b: Value) -> Value {
        if let (Some(x), Some(y)) = (self.b.f.as_iconst(a), self.b.f.as_iconst(b)) {
            let ty = self.b.f.ty(a);
            return self.b.iconst(Type::B1, fold::cmp(cc, ty, x as u64 & fold::mask(ty.scalar_bits()), y as u64 & fold::mask(ty.scalar_bits())) as i64);
        }
        match (cc, self.b.f.as_iconst(b)) {
            (Cc::Ult, Some(0)) => return self.b.iconst(Type::B1, 0),
            (Cc::Uge, Some(0)) => return self.b.iconst(Type::B1, 1),
            _ => {}
        }
        self.b.cmp(cc, a, b)
    }
    pub fn is(&mut self, cc: Cc, a: Value, k: i64) -> Value {
        let k = self.int(k);
        self.cmp(cc, a, k)
    }
    pub fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        if let Some(k) = self.b.f.as_iconst(c) {
            return if k & 1 != 0 { a } else { b };
        }
        if a == b {
            return a;
        }
        self.b.ins(Inst::Select(c, a, b))
    }
    pub fn count(&mut self, bit: Value) -> Value {
        match self.b.f.as_iconst(bit) {
            Some(k) => self.int(k & 1),
            None => self.b.cast(CastOp::Zext, Type::I32, bit),
        }
    }
    pub fn high_product(&mut self, a: Value, b: Value) -> Value {
        self.bin(BinOp::UMulHi, a, b)
    }
    pub fn un(&mut self, op: UnOp, a: Value) -> Value {
        let ty = self.b.f.ty(a);
        if let Some(k) = self.b.f.as_iconst(a)
            && let Some(k) = fold::un(op, ty, k as u64 & fold::mask(ty.scalar_bits()))
        {
            return self.b.iconst(ty, k as i64);
        }
        self.b.un(op, a)
    }
    pub fn not(&mut self, bit: Value) -> Value {
        let one = self.b.iconst(Type::B1, 1);
        self.bin(BinOp::Xor, bit, one)
    }

    pub fn plain(&mut self, ty: Type, v: Value) -> Value {
        match ty.scalar_bits() {
            8 => self.with(BinOp::And, v, 0xff),
            16 => self.with(BinOp::And, v, 0xffff),
            _ => v,
        }
    }
    pub fn signed(&mut self, ty: Type, v: Value) -> Value {
        let above = 32 - ty.scalar_bits() as i64;
        if above <= 0 {
            return v;
        }
        let up = self.with(BinOp::Shl, v, above);
        self.with(BinOp::AShr, up, above)
    }
    fn cleaned(&mut self, ty: Type, v: Value, signed: bool) -> Value {
        if signed { self.signed(ty, v) } else { self.plain(ty, v) }
    }

    pub fn add64(&mut self, a: Pair, b: Pair) -> (Pair, Value) {
        let lo = self.add(a.0, b.0);
        let carry = self.cmp(Cc::Ult, lo, a.0);
        let c = self.count(carry);
        let hi = self.add(a.1, b.1);
        let hi = self.add(hi, c);
        ((lo, hi), carry)
    }
    pub fn sub64(&mut self, a: Pair, b: Pair) -> Pair {
        let lo = self.sub(a.0, b.0);
        let borrow = self.cmp(Cc::Ult, a.0, b.0);
        let c = self.count(borrow);
        let hi = self.sub(a.1, b.1);
        (lo, self.sub(hi, c))
    }
    pub fn neg64(&mut self, a: Pair) -> Pair {
        let zero = self.int(0);
        self.sub64((zero, zero), a)
    }
    pub fn mul64(&mut self, a: Pair, b: Pair) -> Pair {
        let lo = self.mul(a.0, b.0);
        let hi = self.high_product(a.0, b.0);
        let x = self.mul(a.0, b.1);
        let y = self.mul(a.1, b.0);
        let hi = self.add(hi, x);
        (lo, self.add(hi, y))
    }
    fn long_product(&mut self, a: Pair, b: Pair) -> (Pair, Pair) {
        let r0 = self.mul(a.0, b.0);
        let h0 = self.high_product(a.0, b.0);
        let l1 = self.mul(a.0, b.1);
        let h1 = self.high_product(a.0, b.1);
        let l2 = self.mul(a.1, b.0);
        let h2 = self.high_product(a.1, b.0);
        let l3 = self.mul(a.1, b.1);
        let h3 = self.high_product(a.1, b.1);
        let zero = self.int(0);
        let mut second = (h0, zero);
        for l in [l1, l2] {
            second = self.add64(second, (l, zero)).0;
        }
        let mut third = (second.1, zero);
        for h in [h1, h2, l3] {
            third = self.add64(third, (h, zero)).0;
        }
        let last = self.add(h3, third.1);
        ((r0, second.0), (third.0, last))
    }
    pub fn long_product_of(&mut self, signed: bool, a: Pair, b: Pair) -> (Pair, Pair) {
        let (low, mut high) = self.long_product(a, b);
        if signed {
            for (x, y) in [(a, b), (b, a)] {
                let mask = self.with(BinOp::AShr, x.1, 31);
                let taken = (self.and(y.0, mask), self.and(y.1, mask));
                high = self.sub64(high, taken);
            }
        }
        (low, high)
    }
    pub fn select64(&mut self, c: Value, a: Pair, b: Pair) -> Pair {
        (self.select(c, a.0, b.0), self.select(c, a.1, b.1))
    }
    pub fn cmp64(&mut self, cc: Cc, a: Pair, b: Pair) -> Value {
        match cc {
            Cc::Eq | Cc::Ne => {
                let (x, y) = (self.xor(a.0, b.0), self.xor(a.1, b.1));
                let both = self.or(x, y);
                self.is(cc, both, 0)
            }
            _ => {
                let strict = match cc {
                    Cc::Sle => Cc::Slt,
                    Cc::Sge => Cc::Sgt,
                    Cc::Ule => Cc::Ult,
                    Cc::Uge => Cc::Ugt,
                    cc => cc,
                };
                let above = self.cmp(strict, a.1, b.1);
                let same = self.cmp(Cc::Eq, a.1, b.1);
                let below = self.cmp(cc.unsigned(), a.0, b.0);
                let low = self.and(same, below);
                self.or(above, low)
            }
        }
    }
    pub fn shift64(&mut self, op: BinOp, a: Pair, by: Value) -> Pair {
        let five = self.with(BinOp::And, by, 31);
        let rest = self.with(BinOp::Xor, five, 31);
        let far = self.with(BinOp::And, by, 32);
        let far = self.is(Cc::Ne, far, 0);
        match op {
            BinOp::Shl => {
                let lo = self.bin(BinOp::Shl, a.0, five);
                let up = self.bin(BinOp::Shl, a.1, five);
                let over = self.with(BinOp::LShr, a.0, 1);
                let over = self.bin(BinOp::LShr, over, rest);
                let hi = self.or(up, over);
                let zero = self.int(0);
                (self.select(far, zero, lo), self.select(far, lo, hi))
            }
            BinOp::LShr | BinOp::AShr => {
                let hi = self.bin(op, a.1, five);
                let down = self.bin(BinOp::LShr, a.0, five);
                let over = self.with(BinOp::Shl, a.1, 1);
                let over = self.bin(BinOp::Shl, over, rest);
                let lo = self.or(down, over);
                let top = if op == BinOp::AShr { self.with(BinOp::AShr, a.1, 31) } else { self.int(0) };
                (self.select(far, hi, lo), self.select(far, top, hi))
            }
            BinOp::Rotl => {
                let (x, y) = (self.select(far, a.1, a.0), self.select(far, a.0, a.1));
                let turn = |s: &mut Self, up: Value, down: Value| {
                    let up = s.bin(BinOp::Shl, up, five);
                    let down = s.with(BinOp::LShr, down, 1);
                    let down = s.bin(BinOp::LShr, down, rest);
                    s.or(up, down)
                };
                (turn(self, x, y), turn(self, y, x))
            }
            _ => {
                let zero = self.int(0);
                let back = self.sub(zero, by);
                self.shift64(BinOp::Rotl, a, back)
            }
        }
    }

    fn jump(&mut self, b: Block, args: &[Value]) {
        self.b.jump(b, args);
    }
    pub fn join(&mut self, params: usize) -> (Block, Vec<Value>) {
        let b = self.b.block();
        let values = (0..params).map(|_| self.b.f.add_param(b, Type::I32)).collect();
        (b, values)
    }

    fn divide64(&mut self, a: Pair, b: Pair) -> (Pair, Pair) {
        let (end, ends) = self.join(4);
        let (short, long) = (self.b.block(), self.b.block());
        let zero = self.int(0);
        let highs = self.or(a.1, b.1);
        let small = self.is(Cc::Eq, highs, 0);
        self.b.br(small, short, &[], long, &[]);
        self.b.switch_to(short);
        let q = self.bin(BinOp::UDiv, a.0, b.0);
        let r = self.bin(BinOp::URem, a.0, b.0);
        self.jump(end, &[q, zero, r, zero]);
        self.b.switch_to(long);
        let (head, p) = self.join(5);
        let first = self.int(64);
        self.jump(head, &[a.0, a.1, zero, zero, first]);
        self.b.switch_to(head);
        let (x, r) = ((p[0], p[1]), (p[2], p[3]));
        let done = self.is(Cc::Eq, p[4], 0);
        let body = self.b.block();
        self.b.br(done, end, &[p[0], p[1], p[2], p[3]], body, &[]);
        self.b.switch_to(body);
        let left = self.with(BinOp::Sub, p[4], 1);
        let top = self.with(BinOp::LShr, x.1, 31);
        let (doubled, _) = self.add64(x, x);
        let out = self.with(BinOp::LShr, r.1, 31);
        let (twice, _) = self.add64(r, r);
        let r = (self.or(twice.0, top), twice.1);
        let fits = self.cmp64(Cc::Uge, r, b);
        let over = self.is(Cc::Ne, out, 0);
        let fits = self.or(fits, over);
        let less = self.sub64(r, b);
        let r = self.select64(fits, less, r);
        let bit = self.count(fits);
        let lo = self.or(doubled.0, bit);
        self.jump(head, &[lo, doubled.1, r.0, r.1, left]);
        self.b.switch_to(end);
        ((ends[0], ends[1]), (ends[2], ends[3]))
    }
    fn absolute64(&mut self, a: Pair) -> (Pair, Value) {
        let mask = self.with(BinOp::AShr, a.1, 31);
        let turned = (self.xor(a.0, mask), self.xor(a.1, mask));
        (self.sub64(turned, (mask, mask)), mask)
    }
    fn turned64(&mut self, a: Pair, mask: Value) -> Pair {
        let turned = (self.xor(a.0, mask), self.xor(a.1, mask));
        self.sub64(turned, (mask, mask))
    }

    pub fn binary(&mut self, op: BinOp, a: Part, b: Part) -> Part {
        use BinOp::*;
        let ty = a.ty;
        let part = |lo, hi| Part { ty, lo, hi };
        if op.is_float() {
            return part(self.float(op, a.lo, b.lo), Value::NONE);
        }
        let n = ty.scalar_bits();
        if n == 64 {
            let (x, y) = ((a.lo, a.hi), (b.lo, b.hi));
            let r = match op {
                Add => self.add64(x, y).0,
                Sub => self.sub64(x, y),
                Mul => self.mul64(x, y),
                And | Or | Xor | AndNot => (self.bin(op, x.0, y.0), self.bin(op, x.1, y.1)),
                Shl | LShr | AShr | Rotl | Rotr => self.shift64(op, x, y.0),
                UDiv => self.divide64(x, y).0,
                URem => self.divide64(x, y).1,
                SDiv | SRem => {
                    let ((p, m), (q, k)) = (self.absolute64(x), self.absolute64(y));
                    let (whole, rest) = self.divide64(p, q);
                    if op == SRem {
                        self.turned64(rest, m)
                    } else {
                        let sign = self.xor(m, k);
                        self.turned64(whole, sign)
                    }
                }
                SMin | SMax | UMin | UMax => {
                    let cc = match op {
                        SMin => Cc::Slt,
                        SMax => Cc::Sgt,
                        UMin => Cc::Ult,
                        _ => Cc::Ugt,
                    };
                    let c = self.cmp64(cc, x, y);
                    self.select64(c, x, y)
                }
                SMulHi | UMulHi => self.long_product_of(op == SMulHi, x, y).1,
                SAddSat | SSubSat | UAddSat | USubSat => {
                    let ck = match op {
                        SAddSat => CkOp::SAdd,
                        SSubSat => CkOp::SSub,
                        UAddSat => CkOp::UAdd,
                        _ => CkOp::USub,
                    };
                    let (r, bad) = self.checked(ck, a, b);
                    let most = match op {
                        UAddSat => (self.int(-1), self.int(-1)),
                        USubSat => (self.int(0), self.int(0)),
                        _ => {
                            let lo = self.with(AShr, x.1, 31);
                            let lo = self.with(Xor, lo, -1);
                            (lo, self.with(Xor, lo, i32::MIN as i64))
                        }
                    };
                    self.select64(bad, most, (r.lo, r.hi))
                }
                _ => unreachable!(),
            };
            return part(r.0, r.1);
        }
        let (x, y) = (a.lo, b.lo);
        if n == 1 {
            let r = match op {
                And | Or | Xor => self.bin(op, x, y),
                Add | Sub => self.bin(Xor, x, y),
                Mul | UMin | SMax => self.bin(And, x, y),
                UMax | SMin | SAddSat | UAddSat => self.bin(Or, x, y),
                AndNot | USubSat => {
                    let y = self.not(y);
                    self.bin(And, x, y)
                }
                SSubSat => {
                    let y = self.not(y);
                    self.bin(And, x, y)
                }
                UMulHi => self.b.iconst(Type::B1, 0),
                SMulHi => self.b.iconst(Type::B1, 0),
                Shl | LShr | AShr | Rotl | Rotr | UDiv | SDiv => x,
                URem | SRem => self.b.iconst(Type::B1, 0),
                _ => unreachable!(),
            };
            return part(r, Value::NONE);
        }
        let narrow = n < 32;
        let r = match op {
            Add | Sub | Mul | And | Or | Xor | AndNot => self.bin(op, x, y),
            UDiv | URem | UMin | UMax => {
                let (x, y) = (self.plain(ty, x), self.plain(ty, y));
                self.bin(op, x, y)
            }
            SDiv | SRem | SMin | SMax => {
                let (x, y) = (self.signed(ty, x), self.signed(ty, y));
                self.bin(op, x, y)
            }
            Shl | LShr | AShr | Rotl | Rotr if !narrow => self.bin(op, x, y),
            Shl | LShr | AShr => {
                let y = self.with(And, y, n as i64 - 1);
                let x = self.cleaned(ty, x, op == AShr);
                self.bin(op, x, y)
            }
            Rotl | Rotr => {
                let y = if op == Rotr {
                    let zero = self.int(0);
                    self.sub(zero, y)
                } else {
                    y
                };
                let up = self.with(And, y, n as i64 - 1);
                let zero = self.int(0);
                let down = self.sub(zero, up);
                let down = self.with(And, down, n as i64 - 1);
                let x = self.plain(ty, x);
                let (p, q) = (self.bin(Shl, x, up), self.bin(LShr, x, down));
                self.or(p, q)
            }
            SMulHi | UMulHi if narrow => {
                let signed = op == SMulHi;
                let (x, y) = (self.cleaned(ty, x, signed), self.cleaned(ty, y, signed));
                let whole = self.mul(x, y);
                self.with(if signed { AShr } else { LShr }, whole, n as i64)
            }
            SMulHi | UMulHi => self.bin(op, x, y),
            SAddSat | SSubSat if narrow => {
                let (x, y) = (self.signed(ty, x), self.signed(ty, y));
                let r = self.bin(if op == SAddSat { Add } else { Sub }, x, y);
                let r = self.with(SMin, r, (1 << (n - 1)) - 1);
                self.with(SMax, r, -(1 << (n - 1)))
            }
            UAddSat if narrow => {
                let (x, y) = (self.plain(ty, x), self.plain(ty, y));
                let r = self.add(x, y);
                self.with(UMin, r, (1 << n) - 1)
            }
            USubSat => {
                let (x, y) = (self.plain(ty, x), self.plain(ty, y));
                let least = self.bin(UMin, x, y);
                self.sub(x, least)
            }
            UAddSat => {
                let r = self.add(x, y);
                let over = self.cmp(Cc::Ult, r, x);
                let most = self.int(-1);
                self.select(over, most, r)
            }
            SAddSat | SSubSat => {
                let (r, bad) = self.checked(if op == SAddSat { CkOp::SAdd } else { CkOp::SSub }, a, b);
                let sign = self.with(AShr, x, 31);
                let most = self.with(Xor, sign, i32::MAX as i64);
                self.select(bad, most, r.lo)
            }
            _ => unreachable!(),
        };
        part(r, Value::NONE)
    }

    pub fn checked(&mut self, op: CkOp, a: Part, b: Part) -> (Part, Value) {
        let ty = a.ty;
        let signed = matches!(op, CkOp::SAdd | CkOp::SSub | CkOp::SMul);
        match ty.scalar_bits() {
            64 => self.checked64(op, a, b),
            32 => {
                let r = self.bin(op.wrapping(), a.lo, b.lo);
                let bad = match op {
                    CkOp::UAdd => self.cmp(Cc::Ult, r, a.lo),
                    CkOp::USub => self.cmp(Cc::Ult, a.lo, b.lo),
                    CkOp::UMul | CkOp::SMul if self.b.f.as_iconst(a.lo).or(self.b.f.as_iconst(b.lo)).is_some() => {
                        let (x, k) = if self.b.f.as_iconst(b.lo).is_some() { (a.lo, b.lo) } else { (b.lo, a.lo) };
                        let k = self.b.f.as_iconst(k).unwrap() as u32;
                        let (least, most) = fitting(k, op == CkOp::SMul);
                        let past = if least == 0 { x } else { self.with(BinOp::Sub, x, least as i64) };
                        self.is(Cc::Ugt, past, most.wrapping_sub(least) as i64)
                    }
                    CkOp::UMul => {
                        let hi = self.high_product(a.lo, b.lo);
                        self.is(Cc::Ne, hi, 0)
                    }
                    CkOp::SAdd | CkOp::SSub => {
                        let x = self.xor(a.lo, r);
                        let y = if op == CkOp::SAdd { self.xor(b.lo, r) } else { self.xor(a.lo, b.lo) };
                        let both = self.and(x, y);
                        self.is(Cc::Slt, both, 0)
                    }
                    CkOp::SMul => {
                        let hi = self.bin(BinOp::SMulHi, a.lo, b.lo);
                        let sign = self.with(BinOp::AShr, r, 31);
                        self.cmp(Cc::Ne, hi, sign)
                    }
                };
                (Part { ty, lo: r, hi: Value::NONE }, bad)
            }
            _ => {
                let (x, y) = (self.cleaned(ty, a.lo, signed), self.cleaned(ty, b.lo, signed));
                let r = self.bin(op.wrapping(), x, y);
                let bad = if matches!(op, CkOp::SAdd | CkOp::SSub) {
                    let own_sign = self.with(BinOp::Shl, r, 32 - ty.scalar_bits() as i64);
                    let signs = self.xor(r, own_sign);
                    self.is(Cc::Slt, signs, 0)
                } else {
                    let again = self.cleaned(ty, r, signed);
                    self.cmp(Cc::Ne, again, r)
                };
                (Part { ty, lo: r, hi: Value::NONE }, bad)
            }
        }
    }
    fn checked64(&mut self, op: CkOp, a: Part, b: Part) -> (Part, Value) {
        let (x, y) = ((a.lo, a.hi), (b.lo, b.hi));
        let (r, bad) = match op {
            CkOp::UAdd => {
                let r = self.add64(x, y).0;
                (r, self.cmp64(Cc::Ult, r, x))
            }
            CkOp::USub => (self.sub64(x, y), self.cmp64(Cc::Ult, x, y)),
            CkOp::SAdd | CkOp::SSub => {
                let r = if op == CkOp::SAdd { self.add64(x, y).0 } else { self.sub64(x, y) };
                let p = self.xor(x.1, r.1);
                let q = if op == CkOp::SAdd { self.xor(y.1, r.1) } else { self.xor(x.1, y.1) };
                let both = self.and(p, q);
                (r, self.is(Cc::Slt, both, 0))
            }
            CkOp::UMul | CkOp::SMul => {
                let signed = op == CkOp::SMul;
                let (low, high) = self.long_product_of(signed, x, y);
                let want = if signed { self.with(BinOp::AShr, low.1, 31) } else { self.int(0) };
                (low, self.cmp64(Cc::Ne, high, (want, want)))
            }
        };
        (Part { ty: a.ty, lo: r.0, hi: r.1 }, bad)
    }

    pub fn float(&mut self, op: BinOp, a: Value, b: Value) -> Value {
        match op {
            BinOp::FCopysign => {
                let (x, y) = (self.bits(a), self.bits(b));
                let size = self.with(BinOp::And, x, i32::MAX as i64);
                let sign = self.with(BinOp::And, y, i32::MIN as i64);
                let r = self.or(size, sign);
                self.b.cast(CastOp::Bitcast, Type::F32, r)
            }
            BinOp::FDiv if self.zero_bits(a).is_some() => {
                let own = self.zero_bits(a).unwrap();
                let bits = self.bits(b);
                let size = self.with(BinOp::And, bits, i32::MAX as i64);
                let below = self.with(BinOp::Sub, size, 1);
                let bad = self.is(Cc::Uge, below, 0x7f80_0000);
                let sign = self.with(BinOp::And, bits, i32::MIN as i64);
                let sign = self.with(BinOp::Xor, sign, own);
                let nan = self.int(0x7fc0_0000);
                let r = self.select(bad, nan, sign);
                self.b.cast(CastOp::Bitcast, Type::F32, r)
            }
            _ => self.bin(op, a, b),
        }
    }
    fn zero_bits(&self, x: Value) -> Option<i64> {
        match self.b.f.def_inst(x) {
            Some(Inst::Fconst(_, bits)) if bits as u32 & i32::MAX as u32 == 0 => Some(bits as u32 as i32 as i64),
            _ => None,
        }
    }
    pub fn bits(&mut self, x: Value) -> Value {
        self.b.cast(CastOp::Bitcast, Type::I32, x)
    }
    pub fn is_nan(&mut self, x: Value) -> Value {
        let bits = self.bits(x);
        let size = self.with(BinOp::And, bits, i32::MAX as i64);
        self.is(Cc::Ugt, size, 0x7f80_0000)
    }
    pub fn compare_floats(&mut self, cc: Fcc, a: Value, b: Value) -> Value {
        match cc {
            Fcc::Uno | Fcc::Ord => {
                let x = self.is_nan(a);
                let either = if a == b {
                    x
                } else {
                    let y = self.is_nan(b);
                    self.or(x, y)
                };
                if cc == Fcc::Ord { self.not(either) } else { either }
            }
            Fcc::Ne if a == b => self.is_nan(a),
            Fcc::Eq if a == b => {
                let nan = self.is_nan(a);
                self.not(nan)
            }
            _ => self.b.ins(Inst::Fcmp(cc, a, b)),
        }
    }

    pub fn unary(&mut self, op: UnOp, a: Part) -> Part {
        use UnOp::*;
        let ty = a.ty;
        let n = ty.scalar_bits() as i64;
        let part = |lo, hi| Part { ty, lo, hi };
        if n == 64 {
            let r = match op {
                Neg => self.neg64((a.lo, a.hi)),
                Not => (self.un(Not, a.lo), self.un(Not, a.hi)),
                Abs => self.absolute64((a.lo, a.hi)).0,
                Clz | Ctz => {
                    let (first, second) = if op == Clz { (a.hi, a.lo) } else { (a.lo, a.hi) };
                    let (x, y) = (self.un(op, first), self.un(op, second));
                    let y = self.with(BinOp::Add, y, 32);
                    let none = self.is(Cc::Eq, first, 0);
                    (self.select(none, y, x), self.int(0))
                }
                Popcnt => {
                    let (x, y) = (self.un(op, a.lo), self.un(op, a.hi));
                    (self.add(x, y), self.int(0))
                }
                Bswap | Bitrev => {
                    let turn = |s: &mut Self, v| s.unary(op, Part { ty: Type::I32, lo: v, hi: Value::NONE }).lo;
                    (turn(self, a.hi), turn(self, a.lo))
                }
                _ => unreachable!(),
            };
            return part(r.0, r.1);
        }
        if n == 1 {
            let r = match op {
                Not => self.not(a.lo),
                Clz | Ctz => self.not(a.lo),
                _ => a.lo,
            };
            return part(r, Value::NONE);
        }
        let x = a.lo;
        let r = match op {
            Neg | Not | FNeg | FAbs | FSqrt | FFloor | FCeil | FTrunc | FRound => self.un(op, x),
            Abs => {
                let x = self.signed(ty, x);
                self.un(op, x)
            }
            Popcnt => {
                let x = self.plain(ty, x);
                self.un(op, x)
            }
            Clz => {
                let x = self.plain(ty, x);
                let r = self.un(op, x);
                if n < 32 { self.with(BinOp::Sub, r, 32 - n) } else { r }
            }
            Ctz => {
                let x = if n < 32 { self.with(BinOp::Or, x, 1 << n) } else { x };
                self.un(op, x)
            }
            Bitrev => {
                let r = self.un(op, x);
                if n < 32 { self.with(BinOp::LShr, r, 32 - n) } else { r }
            }
            Bswap if n == 8 => x,
            Bswap if n == 16 => {
                let x = self.plain(ty, x);
                let (p, q) = (self.with(BinOp::Shl, x, 8), self.with(BinOp::LShr, x, 8));
                self.or(p, q)
            }
            Bswap => {
                let outer = self.with(BinOp::Rotl, x, 8);
                let outer = self.with(BinOp::And, outer, 0x00ff_00ff);
                let inner = self.with(BinOp::Rotl, x, 24);
                let inner = self.with(BinOp::And, inner, 0xff00_ff00u32 as i32 as i64);
                self.or(outer, inner)
            }
            MoveMask => unreachable!(),
        };
        part(r, Value::NONE)
    }

    pub fn compare(&mut self, cc: Cc, a: Part, b: Part) -> Value {
        match a.ty.scalar_bits() {
            64 => self.cmp64(cc, (a.lo, a.hi), (b.lo, b.hi)),
            1 => {
                let (x, y) = (self.count(a.lo), self.count(b.lo));
                let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
                if signed { self.cmp(cc.unsigned().swap(), x, y) } else { self.cmp(cc, x, y) }
            }
            _ => {
                let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
                let (x, y) = (self.cleaned(a.ty, a.lo, signed), self.cleaned(b.ty, b.lo, signed));
                self.cmp(cc, x, y)
            }
        }
    }
    pub fn select_part(&mut self, c: Value, a: Part, b: Part) -> Part {
        let hi = if a.hi.is_some() { self.select(c, a.hi, b.hi) } else { Value::NONE };
        Part { ty: a.ty, lo: self.select(c, a.lo, b.lo), hi }
    }

    pub fn convert(&mut self, op: CastOp, to: Type, a: Part) -> Part {
        let (from, n) = (a.ty, to.scalar_bits());
        let part = |lo, hi| Part { ty: to, lo, hi };
        match op {
            CastOp::Zext | CastOp::Sext => {
                let signed = op == CastOp::Sext;
                let lo = match from.scalar_bits() {
                    1 => self.b.cast(op, Type::I32, a.lo),
                    _ => self.cleaned(from, a.lo, signed),
                };
                let hi = match n {
                    64 if signed => self.with(BinOp::AShr, lo, 31),
                    64 => self.int(0),
                    _ => Value::NONE,
                };
                part(lo, hi)
            }
            CastOp::Trunc | CastOp::Exact if n == 1 => {
                let bit = self.with(BinOp::And, a.lo, 1);
                part(self.is(Cc::Ne, bit, 0), Value::NONE)
            }
            CastOp::Trunc | CastOp::Exact => part(a.lo, Value::NONE),
            CastOp::SiToFp | CastOp::UiToFp => {
                let signed = op == CastOp::SiToFp;
                let r = match from.scalar_bits() {
                    64 if self.b.f.as_iconst(a.hi) == Some(0) => self.b.cast(CastOp::UiToFp, Type::F32, a.lo),
                    64 if signed && self.only_sign(a) => self.b.cast(op, Type::F32, a.lo),
                    64 if signed => {
                        let (size, mask) = self.absolute64((a.lo, a.hi));
                        let r = self.float_of_64(size);
                        let bits = self.bits(r);
                        let sign = self.with(BinOp::And, mask, i32::MIN as i64);
                        let bits = self.or(bits, sign);
                        self.b.cast(CastOp::Bitcast, Type::F32, bits)
                    }
                    64 => self.float_of_64((a.lo, a.hi)),
                    1 => {
                        let x = self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I32, a.lo);
                        self.b.cast(op, Type::F32, x)
                    }
                    _ => {
                        let x = self.cleaned(from, a.lo, signed);
                        self.b.cast(op, Type::F32, x)
                    }
                };
                part(r, Value::NONE)
            }
            CastOp::FpToSi | CastOp::FpToUi => {
                let signed = op == CastOp::FpToSi;
                if n == 64 {
                    let r = self.word_pair_of(a.lo, signed);
                    return part(r.0, r.1);
                }
                let r = self.b.cast(op, Type::I32, a.lo);
                let r = match (n, signed) {
                    (32, _) => r,
                    (1, _) => r,
                    (_, true) => {
                        let r = self.with(BinOp::SMin, r, (1 << (n - 1)) - 1);
                        self.with(BinOp::SMax, r, -(1 << (n - 1)))
                    }
                    _ => self.with(BinOp::UMin, r, (1 << n) - 1),
                };
                if n == 1 {
                    let r = if signed { self.is(Cc::Slt, r, 0) } else { self.is(Cc::Ne, r, 0) };
                    return part(r, Value::NONE);
                }
                part(r, Value::NONE)
            }
            _ => unreachable!(),
        }
    }
    fn only_sign(&self, a: Part) -> bool {
        matches!(self.b.f.def_inst(a.hi), Some(Inst::Bin(BinOp::AShr, x, k)) if x == a.lo && self.b.f.as_iconst(k) == Some(31))
    }
    fn float_of_64(&mut self, a: Pair) -> Value {
        let up = self.un(UnOp::Clz, a.1);
        let short = self.is(Cc::Eq, a.1, 0);
        let shifted = self.shift64(BinOp::Shl, a, up);
        let rest = self.is(Cc::Ne, shifted.0, 0);
        let rest = self.count(rest);
        let top = self.or(shifted.1, rest);
        let word = self.select(short, a.0, top);
        let r = self.b.cast(CastOp::UiToFp, Type::F32, word);
        let most = self.int(127 + 32);
        let power = self.sub(most, up);
        let one = self.int(127);
        let power = self.select(short, one, power);
        let power = self.with(BinOp::Shl, power, 23);
        let power = self.b.cast(CastOp::Bitcast, Type::F32, power);
        self.bin(BinOp::FMul, r, power)
    }
    fn word_pair_of(&mut self, x: Value, signed: bool) -> Pair {
        let bits = self.bits(x);
        let exponent = self.with(BinOp::LShr, bits, 23);
        let exponent = self.with(BinOp::And, exponent, 255);
        let digits = self.with(BinOp::And, bits, 0x7f_ffff);
        let digits = self.with(BinOp::Or, digits, 0x80_0000);
        let zero = self.int(0);
        let up = self.with(BinOp::Sub, exponent, 150);
        let down = self.sub(zero, up);
        let left = self.shift64(BinOp::Shl, (digits, zero), up);
        let right = self.bin(BinOp::LShr, digits, down);
        let whole = self.is(Cc::Uge, exponent, 150);
        let r = self.select64(whole, left, (right, zero));
        let small = self.is(Cc::Ult, exponent, 127);
        let r = self.select64(small, (zero, zero), r);
        let sign = self.with(BinOp::AShr, bits, 31);
        let negative = self.is(Cc::Slt, bits, 0);
        let nan = self.is_nan(x);
        let ones = self.int(-1);
        let r = if signed {
            let over = self.is(Cc::Uge, exponent, 127 + 63);
            let r = self.turned64(r, sign);
            let flipped = self.with(BinOp::Xor, sign, -1);
            let high = self.with(BinOp::Xor, flipped, i32::MIN as i64);
            self.select64(over, (flipped, high), r)
        } else {
            let over = self.is(Cc::Uge, exponent, 127 + 64);
            let r = self.select64(over, (ones, ones), r);
            self.select64(negative, (zero, zero), r)
        };
        self.select64(nan, (zero, zero), r)
    }
}

fn fitting(k: u32, signed: bool) -> (u32, u32) {
    if !signed {
        return (0, u32::MAX.checked_div(k).unwrap_or(u32::MAX));
    }
    let k = k as i32 as i64;
    if k == 0 {
        return (i32::MIN as u32, i32::MAX as u32);
    }
    let (least, most) = if k > 0 { (i32::MIN as i64 / k, i32::MAX as i64 / k) } else { (-(i32::MAX as i64 / -k), (i32::MAX as i64 + 1) / -k) };
    (least as i32 as u32, most.min(i32::MAX as i64) as i32 as u32)
}

#[cfg(test)]
mod tests {
    use super::fitting;

    #[test]
    fn a_product_with_a_known_number_fits_where_the_range_says() {
        let near = |k: i64| (k - 3..=k + 3).map(|k| k as u32);
        let ks: Vec<u32> = [0, 12, 1 << 16, i32::MAX as i64, u32::MAX as i64, 0x5555_5555, 0xaaaa_aaaa].into_iter().flat_map(near).collect();
        for &k in &ks {
            let (low, high) = (fitting(k, false), fitting(k, true));
            let edges = [low.0, low.1, high.0, high.1].into_iter().flat_map(|k| near(k as i64));
            for x in edges.chain(ks.iter().copied()) {
                assert_eq!(x.wrapping_sub(low.0) <= low.1.wrapping_sub(low.0), x.checked_mul(k).is_some(), "{x} {k}");
                assert_eq!(x.wrapping_sub(high.0) <= high.1.wrapping_sub(high.0), (x as i32).checked_mul(k as i32).is_some(), "{} {}", x as i32, k as i32);
            }
        }
    }
}
