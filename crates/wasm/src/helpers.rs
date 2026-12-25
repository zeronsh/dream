use dream_ir::{BinOp, Block, Builder, CastOp, Cc, Fcc, Function, Inst, Mem, Param, RedOp, Sig, Type, UnOp, Value};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Helper {
    MemEq,
    MemCmp,
    MemMove,
    UMulHigh,
    SMulHigh,
    UMulOverflow,
    SMulOverflow,
    Bitrev32,
    Bitrev64,
    Fma32,
    Fma64,
}
impl Helper {
    pub const ALL: [Helper; 11] = {
        use Helper::*;
        [MemEq, MemCmp, MemMove, UMulHigh, SMulHigh, UMulOverflow, SMulOverflow, Bitrev32, Bitrev64, Fma32, Fma64]
    };
    pub fn name(self) -> &'static str {
        match self {
            Helper::MemEq => "rt.mem_eq",
            Helper::MemCmp => "rt.mem_cmp",
            Helper::MemMove => "rt.mem_move",
            Helper::UMulHigh => "rt.umul_high",
            Helper::SMulHigh => "rt.smul_high",
            Helper::UMulOverflow => "rt.umul_overflow",
            Helper::SMulOverflow => "rt.smul_overflow",
            Helper::Bitrev32 => "rt.bitrev32",
            Helper::Bitrev64 => "rt.bitrev64",
            Helper::Fma32 => "rt.fma32",
            Helper::Fma64 => "rt.fma64",
        }
    }
    pub fn sig(self) -> Sig {
        use Type as T;
        let (params, rets): (&[Type], &[Type]) = match self {
            Helper::MemEq => (&[T::PTR, T::PTR, T::I32], &[T::B1]),
            Helper::MemCmp => (&[T::PTR, T::PTR, T::I32], &[T::I32]),
            Helper::MemMove => (&[T::PTR, T::PTR, T::I32], &[]),
            Helper::UMulHigh | Helper::SMulHigh => (&[T::I64, T::I64], &[T::I64]),
            Helper::UMulOverflow | Helper::SMulOverflow => (&[T::I64, T::I64], &[T::I64, T::B1]),
            Helper::Bitrev32 => (&[T::I32], &[T::I32]),
            Helper::Bitrev64 => (&[T::I64], &[T::I64]),
            Helper::Fma32 => (&[T::F32, T::F32, T::F32], &[T::F32]),
            Helper::Fma64 => (&[T::F64, T::F64, T::F64], &[T::F64]),
        };
        Sig { params: params.iter().map(|ty| Param::new(*ty)).collect(), rets: rets.to_vec(), ..Sig::default() }
    }
    pub fn body(self) -> Function {
        let mut f = Function { sig: self.sig(), ..Function::default() };
        let mut x = Write { b: Builder::start(&mut f) };
        match self {
            Helper::MemEq => x.mem_eq(),
            Helper::MemCmp => x.mem_cmp(),
            Helper::MemMove => x.mem_move(),
            Helper::UMulHigh => {
                let (a, b) = (x.b.param(0), x.b.param(1));
                let high = x.high(a, b);
                x.b.ret(&[high]);
            }
            Helper::SMulHigh => {
                let high = x.signed_high();
                x.b.ret(&[high]);
            }
            Helper::UMulOverflow | Helper::SMulOverflow => x.overflow(self == Helper::SMulOverflow),
            Helper::Bitrev32 => x.reverse(Type::I32),
            Helper::Bitrev64 => x.reverse(Type::I64),
            Helper::Fma32 => x.fma32(),
            Helper::Fma64 => x.fma64(),
        }
        f
    }
}

pub const LARGEST_HELPED_MOVE: i64 = 32;
const LEAST_NORMAL_SINGLE: i64 = 0x3ff - 126;

struct Write<'a> {
    b: Builder<'a>,
}

impl Write<'_> {
    fn like(&mut self, v: Value, c: i64) -> Value {
        let ty = self.b.f.ty(v);
        self.b.iconst(ty, c)
    }
    fn by(&mut self, op: BinOp, a: Value, c: i64) -> Value {
        let c = self.like(a, c);
        self.b.bin(op, a, c)
    }
    fn add(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::Add, a, b)
    }
    fn sub(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::Sub, a, b)
    }
    fn mul(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::Mul, a, b)
    }
    fn or(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::Or, a, b)
    }
    fn shl(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::Shl, a, b)
    }
    fn shr(&mut self, a: Value, b: Value) -> Value {
        self.b.bin(BinOp::LShr, a, b)
    }
    fn is(&mut self, cc: Cc, a: Value, c: i64) -> Value {
        let c = self.like(a, c);
        self.b.cmp(cc, a, c)
    }
    fn select(&mut self, c: Value, a: Value, b: Value) -> Value {
        self.b.ins(Inst::Select(c, a, b))
    }
    fn wide(&mut self, a: Value) -> Value {
        self.b.cast(CastOp::Zext, Type::I64, a)
    }
    fn some(&mut self, a: Value) -> Value {
        let c = self.is(Cc::Ne, a, 0);
        self.wide(c)
    }
    fn at(&mut self, p: Value, i: Value) -> Value {
        self.b.addr(p, i, 1, 0)
    }
    fn read(&mut self, ty: Type, p: Value) -> Value {
        self.b.ins(Inst::Load(ty, p, 0, Mem::align(1)))
    }
    fn blocks<const N: usize>(&mut self) -> [Block; N] {
        std::array::from_fn(|_| self.b.block())
    }
    fn go(&mut self, b: Block) {
        self.b.switch_to(b);
    }
    fn params<const N: usize>(&mut self, b: Block, tys: [Type; N]) -> [Value; N] {
        tys.map(|ty| self.b.f.add_param(b, ty))
    }

    fn mem_eq(&mut self) {
        let [p, q, n] = [0, 1, 2].map(|k| self.b.param(k));
        let [long, short, turn, body, next, last, differ, middle, small, four, less, some, none] = self.blocks();
        let vector = Type::I8.vec(16);
        let c = self.is(Cc::Uge, n, 16);
        self.b.br(c, long, &[], short, &[]);

        self.go(long);
        let end = self.by(BinOp::Sub, n, 16);
        let zero = self.like(n, 0);
        self.b.jump(turn, &[zero]);
        let [i] = self.params(turn, [Type::I32]);
        self.go(turn);
        let c = self.b.cmp(Cc::Ult, i, end);
        self.b.br(c, body, &[], last, &[]);
        self.go(body);
        let same = self.same(vector, p, q, i);
        self.b.br(same, next, &[], differ, &[]);
        self.go(next);
        let i = self.by(BinOp::Add, i, 16);
        self.b.jump(turn, &[i]);
        self.go(last);
        let same = self.same(vector, p, q, end);
        self.b.ret(&[same]);
        self.go(differ);
        let no = self.b.iconst(Type::B1, 0);
        self.b.ret(&[no]);

        self.go(short);
        let c = self.is(Cc::Uge, n, 8);
        self.b.br(c, middle, &[], small, &[]);
        self.go(middle);
        self.two_ends(Type::I64, p, q, n, 8);
        self.go(small);
        let c = self.is(Cc::Uge, n, 4);
        self.b.br(c, four, &[], less, &[]);
        self.go(four);
        self.two_ends(Type::I32, p, q, n, 4);
        self.go(less);
        let c = self.is(Cc::Ne, n, 0);
        self.b.br(c, some, &[], none, &[]);
        self.go(some);
        let half = self.by(BinOp::LShr, n, 1);
        let end = self.by(BinOp::Sub, n, 1);
        let zero = self.like(n, 0);
        let parts = [zero, half, end].map(|i| {
            let [x, y] = [p, q].map(|p| {
                let at = self.at(p, i);
                let v = self.read(Type::I8, at);
                self.b.cast(CastOp::Zext, Type::I32, v)
            });
            self.b.bin(BinOp::Xor, x, y)
        });
        let all = self.or(parts[0], parts[1]);
        let all = self.or(all, parts[2]);
        let same = self.is(Cc::Eq, all, 0);
        self.b.ret(&[same]);
        self.go(none);
        let yes = self.b.iconst(Type::B1, 1);
        self.b.ret(&[yes]);
    }
    fn same(&mut self, ty: Type, p: Value, q: Value, i: Value) -> Value {
        let [x, y] = [p, q].map(|p| {
            let at = self.at(p, i);
            self.read(ty, at)
        });
        let eq = self.b.cmp(Cc::Eq, x, y);
        let lanes = self.b.cast(CastOp::Bitcast, Type::I64.vec(2), eq);
        let all = self.b.ins(Inst::Reduce(RedOp::And, lanes));
        self.is(Cc::Eq, all, -1)
    }
    fn two_ends(&mut self, ty: Type, p: Value, q: Value, n: Value, size: i64) {
        let end = self.by(BinOp::Sub, n, size);
        let zero = self.like(n, 0);
        let parts = [zero, end].map(|i| {
            let [x, y] = [p, q].map(|p| {
                let at = self.at(p, i);
                self.read(ty, at)
            });
            self.b.bin(BinOp::Xor, x, y)
        });
        let all = self.or(parts[0], parts[1]);
        let same = self.is(Cc::Eq, all, 0);
        self.b.ret(&[same]);
    }

    fn mem_move(&mut self) {
        let [d, s, n] = [0, 1, 2].map(|k| self.b.param(k));
        let [short, middle, long, all, small, four, less, some, none] = self.blocks();
        let vector = Type::I8.vec(16);
        let c = self.is(Cc::Ult, n, 16);
        self.b.br(c, short, &[], long, &[]);
        self.go(long);
        let c = self.is(Cc::Ule, n, LARGEST_HELPED_MOVE);
        let ends = self.b.block();
        self.b.br(c, ends, &[], all, &[]);
        self.go(ends);
        self.move_ends(vector, d, s, n, 16);
        self.go(all);
        self.b.emit(Inst::MemMove(d, s, n, 0));
        self.b.ret(&[]);

        self.go(short);
        let c = self.is(Cc::Uge, n, 8);
        self.b.br(c, middle, &[], small, &[]);
        self.go(middle);
        self.move_ends(Type::I64, d, s, n, 8);
        self.go(small);
        let c = self.is(Cc::Uge, n, 4);
        self.b.br(c, four, &[], less, &[]);
        self.go(four);
        self.move_ends(Type::I32, d, s, n, 4);
        self.go(less);
        let c = self.is(Cc::Ne, n, 0);
        self.b.br(c, some, &[], none, &[]);
        self.go(some);
        let half = self.by(BinOp::LShr, n, 1);
        let end = self.by(BinOp::Sub, n, 1);
        let zero = self.like(n, 0);
        self.move_parts(Type::I8, d, s, [zero, half, end]);
        self.go(none);
        self.b.ret(&[]);
    }
    fn move_ends(&mut self, ty: Type, d: Value, s: Value, n: Value, size: i64) {
        let end = self.by(BinOp::Sub, n, size);
        let zero = self.like(n, 0);
        self.move_parts(ty, d, s, [zero, end]);
    }
    fn move_parts<const N: usize>(&mut self, ty: Type, d: Value, s: Value, at: [Value; N]) {
        let read = at.map(|i| {
            let from = self.at(s, i);
            self.read(ty, from)
        });
        for (i, x) in at.into_iter().zip(read) {
            let to = self.at(d, i);
            self.b.emit(Inst::Store(x, to, 0, Mem::align(1)));
        }
        self.b.ret(&[]);
    }

    fn mem_cmp(&mut self) {
        let [p, q, n] = [0, 1, 2].map(|k| self.b.param(k));
        let [turn, body, next, differ, bytes, byte, unequal, on, same] = self.blocks();
        let zero = self.like(n, 0);
        self.b.jump(turn, &[zero]);
        let [i] = self.params(turn, [Type::I32]);
        self.go(turn);
        let left = self.sub(n, i);
        let c = self.is(Cc::Uge, left, 8);
        self.b.br(c, body, &[], bytes, &[i]);
        self.go(body);
        let [x, y] = [p, q].map(|p| {
            let at = self.at(p, i);
            self.read(Type::I64, at)
        });
        let c = self.b.cmp(Cc::Eq, x, y);
        self.b.br(c, next, &[], differ, &[]);
        self.go(next);
        let after = self.by(BinOp::Add, i, 8);
        self.b.jump(turn, &[after]);
        self.go(differ);
        let [x, y] = [x, y].map(|x| self.b.un(UnOp::Bswap, x));
        self.order(x, y);

        let [i] = self.params(bytes, [Type::I32]);
        self.go(bytes);
        let c = self.b.cmp(Cc::Ult, i, n);
        self.b.br(c, byte, &[], same, &[]);
        self.go(byte);
        let [x, y] = [p, q].map(|p| {
            let at = self.at(p, i);
            let v = self.read(Type::I8, at);
            self.b.cast(CastOp::Zext, Type::I32, v)
        });
        let c = self.b.cmp(Cc::Eq, x, y);
        self.b.br(c, on, &[], unequal, &[]);
        self.go(on);
        let after = self.by(BinOp::Add, i, 1);
        self.b.jump(bytes, &[after]);
        self.go(unequal);
        self.order(x, y);
        self.go(same);
        let zero = self.like(n, 0);
        self.b.ret(&[zero]);
    }
    fn order(&mut self, x: Value, y: Value) {
        let c = self.b.cmp(Cc::Ult, x, y);
        let (less, more) = (self.b.iconst(Type::I32, -1), self.b.iconst(Type::I32, 1));
        let r = self.select(c, less, more);
        self.b.ret(&[r]);
    }

    fn high(&mut self, a: Value, b: Value) -> Value {
        const LOW: i64 = 0xffff_ffff;
        let [a0, b0] = [a, b].map(|v| self.by(BinOp::And, v, LOW));
        let [a1, b1] = [a, b].map(|v| self.by(BinOp::LShr, v, 32));
        let low = self.mul(a0, b0);
        let carry = self.by(BinOp::LShr, low, 32);
        let middle = self.mul(a1, b0);
        let middle = self.add(middle, carry);
        let other = self.mul(a0, b1);
        let part = self.by(BinOp::And, middle, LOW);
        let other = self.add(other, part);
        let high = self.mul(a1, b1);
        let up = self.by(BinOp::LShr, middle, 32);
        let high = self.add(high, up);
        let up = self.by(BinOp::LShr, other, 32);
        self.add(high, up)
    }
    fn signed_high(&mut self) -> Value {
        let (a, b) = (self.b.param(0), self.b.param(1));
        let high = self.high(a, b);
        let sign = self.by(BinOp::AShr, a, 63);
        let part = self.b.bin(BinOp::And, sign, b);
        let high = self.sub(high, part);
        let sign = self.by(BinOp::AShr, b, 63);
        let part = self.b.bin(BinOp::And, sign, a);
        self.sub(high, part)
    }
    fn overflow(&mut self, signed: bool) {
        let (a, b) = (self.b.param(0), self.b.param(1));
        let [small, large] = self.blocks();
        let product = self.mul(a, b);
        let fits = if signed {
            let [x, y] = [a, b].map(|v| {
                let low = self.b.cast(CastOp::Trunc, Type::I32, v);
                let again = self.b.cast(CastOp::Sext, Type::I64, low);
                self.b.bin(BinOp::Xor, again, v)
            });
            self.or(x, y)
        } else {
            let both = self.or(a, b);
            self.by(BinOp::LShr, both, 32)
        };
        let c = self.is(Cc::Eq, fits, 0);
        self.b.br(c, small, &[], large, &[]);
        self.go(small);
        let no = self.b.iconst(Type::B1, 0);
        self.b.ret(&[product, no]);
        self.go(large);
        let flag = if signed {
            let high = self.signed_high();
            let sign = self.by(BinOp::AShr, product, 63);
            self.b.cmp(Cc::Ne, high, sign)
        } else {
            let high = self.high(a, b);
            self.is(Cc::Ne, high, 0)
        };
        self.b.ret(&[product, flag]);
    }
    fn reverse(&mut self, ty: Type) {
        let mut x = self.b.param(0);
        for (by, mask) in [(1, 0x5555_5555_5555_5555i64), (2, 0x3333_3333_3333_3333), (4, 0x0f0f_0f0f_0f0f_0f0f)] {
            let mask = self.b.iconst(ty, mask);
            let high = self.by(BinOp::LShr, x, by);
            let high = self.b.bin(BinOp::And, high, mask);
            let low = self.b.bin(BinOp::And, x, mask);
            let low = self.by(BinOp::Shl, low, by);
            x = self.or(high, low);
        }
        let r = self.b.un(UnOp::Bswap, x);
        self.b.ret(&[r]);
    }

    fn fma32(&mut self) {
        let [x, y, z] = [0, 1, 2].map(|k| {
            let v = self.b.param(k);
            self.b.cast(CastOp::FpExt, Type::F64, v)
        });
        let product = self.b.bin(BinOp::FMul, x, y);
        let sum = self.b.bin(BinOp::FAdd, product, z);
        let bits = self.b.cast(CastOp::Bitcast, Type::I64, sum);
        let [plain, unsure, inexact, adjust] = self.blocks();
        let exponent = self.by(BinOp::LShr, bits, 52);
        let exponent = self.by(BinOp::And, exponent, 0x7ff);
        let low = self.by(BinOp::And, bits, 0x1fff_ffff);
        let is_tie = self.is(Cc::Eq, low, 0x1000_0000);
        let is_subnormal = self.is(Cc::Ult, exponent, LEAST_NORMAL_SINGLE);
        let c = self.or(is_tie, is_subnormal);
        self.b.br(c, unsure, &[], plain, &[]);
        self.go(plain);
        let r = self.b.cast(CastOp::FpTrunc, Type::F32, sum);
        self.b.ret(&[r]);
        self.go(unsure);
        let c = self.is(Cc::Eq, exponent, 0x7ff);
        self.b.br(c, plain, &[], inexact, &[]);
        self.go(inexact);
        let rest = self.b.bin(BinOp::FSub, sum, product);
        let one = self.b.ins(Inst::Fcmp(Fcc::Eq, rest, z));
        let rest = self.b.bin(BinOp::FSub, sum, z);
        let other = self.b.ins(Inst::Fcmp(Fcc::Eq, rest, product));
        let exact = self.b.bin(BinOp::And, one, other);
        self.b.br(exact, plain, &[], adjust, &[]);
        self.go(adjust);
        let negative = self.is(Cc::Slt, bits, 0);
        let larger = self.b.ins(Inst::Fcmp(Fcc::Gt, z, product));
        let c = self.b.cmp(Cc::Eq, negative, larger);
        let [a, b] = [(product, z), (z, product)].map(|(p, q)| {
            let r = self.b.bin(BinOp::FSub, p, sum);
            self.b.bin(BinOp::FAdd, r, q)
        });
        let error = self.select(c, a, b);
        let zero = self.b.f64(0.0);
        let below = self.b.ins(Inst::Fcmp(Fcc::Lt, error, zero));
        let c = self.b.cmp(Cc::Eq, negative, below);
        let (up, down) = (self.by(BinOp::Add, bits, 1), self.by(BinOp::Sub, bits, 1));
        let next = self.select(c, up, down);
        let last = self.by(BinOp::And, bits, 1);
        let is_odd = self.is(Cc::Ne, last, 0);
        let bits = self.select(is_odd, bits, next);
        let r = self.b.cast(CastOp::Bitcast, Type::F64, bits);
        let r = self.b.cast(CastOp::FpTrunc, Type::F32, r);
        self.b.ret(&[r]);
    }

    fn parts(&mut self, x: Value) -> [Value; 3] {
        let bits = self.b.cast(CastOp::Bitcast, Type::I64, x);
        let exponent = |s: &mut Self, bits: Value| {
            let e = s.by(BinOp::LShr, bits, 52);
            let e = s.b.cast(CastOp::Trunc, Type::I32, e);
            s.by(BinOp::And, e, 0x7ff)
        };
        let e = exponent(self, bits);
        let large = self.b.f64(9223372036854775808.0);
        let scaled = self.b.bin(BinOp::FMul, x, large);
        let scaled = self.b.cast(CastOp::Bitcast, Type::I64, scaled);
        let e2 = exponent(self, scaled);
        let is_zero = self.is(Cc::Eq, e2, 0);
        let less = self.by(BinOp::Sub, e2, 63);
        let none = self.like(e2, 0x800);
        let e2 = self.select(is_zero, none, less);
        let tiny = self.is(Cc::Eq, e, 0);
        let m = self.select(tiny, scaled, bits);
        let e = self.select(tiny, e2, e);
        let m = self.by(BinOp::And, m, (1 << 52) - 1);
        let m = self.by(BinOp::Or, m, 1 << 52);
        let m = self.by(BinOp::Shl, m, 1);
        let e = self.by(BinOp::Sub, e, 0x3ff + 52 + 1);
        let sign = self.by(BinOp::LShr, bits, 63);
        [m, e, sign]
    }
    fn sticky_shr(&mut self, x: Value, by: Value) -> Value {
        let kept = self.shr(x, by);
        let zero = self.like(by, 0);
        let back = self.sub(zero, by);
        let lost = self.shl(x, back);
        let lost = self.some(lost);
        self.or(kept, lost)
    }
    fn two_sum(&mut self, a: Value, b: Value) -> [Value; 2] {
        let s = self.b.bin(BinOp::FAdd, a, b);
        let t = self.b.bin(BinOp::FSub, s, a);
        let u = self.b.bin(BinOp::FSub, s, t);
        let from_a = self.b.bin(BinOp::FSub, a, u);
        let from_b = self.b.bin(BinOp::FSub, b, t);
        [s, self.b.bin(BinOp::FAdd, from_a, from_b)]
    }
    fn halves(&mut self, a: Value) -> [Value; 2] {
        let bits = self.b.cast(CastOp::Bitcast, Type::I64, a);
        let near = self.by(BinOp::Add, bits, 1 << 26);
        let high = self.by(BinOp::And, near, -1 << 27);
        let high = self.b.cast(CastOp::Bitcast, Type::F64, high);
        [high, self.b.bin(BinOp::FSub, a, high)]
    }
    fn fma64_of_common_sizes(&mut self, x: Value, y: Value, z: Value) {
        const LEAST_PRODUCT: i64 = 1023 - 900;
        const SIZES: i64 = 1800;
        let [common, sure, rare] = self.blocks();
        let product = self.b.bin(BinOp::FMul, x, y);
        let exponent = |s: &mut Self, v: Value| {
            let bits = s.b.cast(CastOp::Bitcast, Type::I64, v);
            let e = s.by(BinOp::LShr, bits, 52);
            s.by(BinOp::And, e, 0x7ff)
        };
        let e = exponent(self, product);
        let e = self.by(BinOp::Sub, e, LEAST_PRODUCT);
        let first = self.is(Cc::Ult, e, SIZES);
        let e = exponent(self, z);
        let second = self.is(Cc::Ult, e, LEAST_PRODUCT + SIZES);
        let both = self.b.bin(BinOp::And, first, second);
        self.b.br(both, common, &[], rare, &[]);
        self.go(common);
        let [xh, xl] = self.halves(x);
        let [yh, yl] = self.halves(y);
        let whole = self.b.bin(BinOp::FMul, xh, yh);
        let mut rest = self.b.bin(BinOp::FSub, whole, product);
        for (a, b) in [(xh, yl), (xl, yh), (xl, yl)] {
            let part = self.b.bin(BinOp::FMul, a, b);
            rest = self.b.bin(BinOp::FAdd, rest, part);
        }
        let [t, t_lo] = self.two_sum(z, rest);
        let [v, v_lo] = self.two_sum(product, t);
        let [low, lost] = self.two_sum(t_lo, v_lo);
        let bits = self.b.cast(CastOp::Bitcast, Type::I64, low);
        let sign = self.b.cast(CastOp::Bitcast, Type::I64, lost);
        let sign = self.b.bin(BinOp::Xor, sign, bits);
        let sign = self.by(BinOp::AShr, sign, 63);
        let by = self.by(BinOp::Or, sign, 1);
        let nudged = self.add(bits, by);
        let zero = self.b.f64(0.0);
        let is_exact = self.b.ins(Inst::Fcmp(Fcc::Eq, lost, zero));
        let last = self.by(BinOp::And, bits, 1);
        let is_odd = self.is(Cc::Ne, last, 0);
        let stays = self.b.bin(BinOp::Or, is_exact, is_odd);
        let odd = self.select(stays, bits, nudged);
        let odd = self.b.cast(CastOp::Bitcast, Type::F64, odd);
        let r = self.b.bin(BinOp::FAdd, v, odd);
        let c = self.b.ins(Inst::Fcmp(Fcc::Eq, r, r));
        self.b.br(c, sure, &[], rare, &[]);
        self.go(sure);
        self.b.ret(&[r]);
        self.go(rare);
    }
    fn fma64(&mut self) {
        const NOT_A_NUMBER: i64 = 0x7ff - 0x3ff - 52 - 1;
        use Type as T;
        let [x, y, z] = [0, 1, 2].map(|k| self.b.param(k));
        self.fma64_of_common_sizes(x, y, z);
        let [plain, finite, third, itself, alone, whole] = self.blocks();
        let [xm, xe, xs] = self.parts(x);
        let [ym, ye, ys] = self.parts(y);
        let [zm, ze, zs] = self.parts(z);
        let c = self.is(Cc::Sge, xe, NOT_A_NUMBER);
        let d = self.is(Cc::Sge, ye, NOT_A_NUMBER);
        let c = self.or(c, d);
        self.b.br(c, plain, &[], finite, &[]);
        self.go(plain);
        let r = self.b.bin(BinOp::FMul, x, y);
        let r = self.b.bin(BinOp::FAdd, r, z);
        self.b.ret(&[r]);
        self.go(finite);
        let c = self.is(Cc::Sge, ze, NOT_A_NUMBER);
        self.b.br(c, third, &[], whole, &[]);
        self.go(third);
        let c = self.is(Cc::Sgt, ze, NOT_A_NUMBER);
        self.b.br(c, alone, &[], itself, &[]);
        self.go(itself);
        self.b.ret(&[z]);
        self.go(alone);
        let r = self.b.bin(BinOp::FMul, x, y);
        self.b.ret(&[r]);

        self.go(whole);
        let rlo = self.mul(xm, ym);
        let rhi = self.high(xm, ym);
        let e = self.add(xe, ye);
        let d = self.sub(ze, e);
        let [up, below, near, far, far_near, far_far, down, down_far, aligned] = self.blocks();
        let zero = self.b.i64(0);
        let one = self.b.i64(1);
        let c = self.is(Cc::Sgt, d, 0);
        self.b.br(c, up, &[], below, &[]);
        self.go(up);
        let c = self.is(Cc::Slt, d, 64);
        self.b.br(c, near, &[], far, &[]);
        self.go(near);
        let by = self.wide(d);
        let zlo = self.shl(zm, by);
        let back = self.b.bin(BinOp::Sub, zero, by);
        let zhi = self.shr(zm, back);
        self.b.jump(aligned, &[rlo, rhi, zlo, zhi, e]);
        self.go(far);
        let e2 = self.by(BinOp::Sub, ze, 64);
        let d2 = self.by(BinOp::Sub, d, 64);
        let c = self.is(Cc::Slt, d2, 64);
        self.b.br(c, far_near, &[], far_far, &[]);
        self.go(far_near);
        let by = self.wide(d2);
        let back = self.b.bin(BinOp::Sub, zero, by);
        let moved = self.sticky_shr(rlo, by);
        let from = self.shl(rhi, back);
        let low = self.or(moved, from);
        let high = self.shr(rhi, by);
        let c = self.is(Cc::Eq, d2, 0);
        let (low, high) = (self.select(c, rlo, low), self.select(c, rhi, high));
        self.b.jump(aligned, &[low, high, zero, zm, e2]);
        self.go(far_far);
        self.b.jump(aligned, &[one, zero, zero, zm, e2]);
        self.go(below);
        let c = self.is(Cc::Sgt, d, -64);
        self.b.br(c, down, &[], down_far, &[]);
        self.go(down);
        let none = self.like(d, 0);
        let k = self.sub(none, d);
        let by = self.wide(k);
        let low = self.sticky_shr(zm, by);
        let c = self.is(Cc::Eq, d, 0);
        let low = self.select(c, zm, low);
        self.b.jump(aligned, &[rlo, rhi, low, zero, e]);
        self.go(down_far);
        self.b.jump(aligned, &[rlo, rhi, one, zero, e]);

        let [rlo, rhi, zlo, zhi, e] = self.params(aligned, [T::I64, T::I64, T::I64, T::I64, T::I32]);
        self.go(aligned);
        let [same, other, added] = self.blocks();
        let sign = self.b.bin(BinOp::Xor, xs, ys);
        let c = self.b.cmp(Cc::Eq, sign, zs);
        self.b.br(c, same, &[], other, &[]);
        self.go(same);
        let low = self.add(rlo, zlo);
        let carry = self.b.cmp(Cc::Ult, low, zlo);
        let carry = self.wide(carry);
        let high = self.add(rhi, zhi);
        let high = self.add(high, carry);
        self.b.jump(added, &[low, high, sign]);
        self.go(other);
        let low = self.sub(rlo, zlo);
        let borrow = self.b.cmp(Cc::Ult, rlo, zlo);
        let borrow = self.wide(borrow);
        let high = self.sub(rhi, zhi);
        let high = self.sub(high, borrow);
        let turned = self.by(BinOp::AShr, high, 63);
        let flipped = self.b.bin(BinOp::Xor, low, turned);
        let low2 = self.sub(flipped, turned);
        let flipped = self.b.bin(BinOp::Xor, high, turned);
        let carry = self.is(Cc::Eq, low, 0);
        let carry = self.wide(carry);
        let carry = self.b.bin(BinOp::And, carry, turned);
        let high2 = self.add(flipped, carry);
        let sign2 = self.sub(sign, turned);
        let sign2 = self.by(BinOp::And, sign2, 1);
        self.b.jump(added, &[low2, high2, sign2]);

        let [rlo, rhi, sign] = self.params(added, [T::I64, T::I64, T::I64]);
        self.go(added);
        let [both, single, one_word, ready] = self.blocks();
        let c = self.is(Cc::Ne, rhi, 0);
        self.b.br(c, both, &[], single, &[]);
        self.go(both);
        let d = self.b.un(UnOp::Clz, rhi);
        let d = self.by(BinOp::Sub, d, 1);
        let high = self.shl(rhi, d);
        let zero = self.b.i64(0);
        let back = self.sub(zero, d);
        let middle = self.shr(rlo, back);
        let none = self.is(Cc::Eq, d, 0);
        let middle = self.select(none, zero, middle);
        let lost = self.shl(rlo, d);
        let lost = self.some(lost);
        let r = self.or(high, middle);
        let r = self.or(r, lost);
        let d = self.b.cast(CastOp::Trunc, T::I32, d);
        let e2 = self.by(BinOp::Add, e, 64);
        let e2 = self.sub(e2, d);
        self.b.jump(ready, &[r, e2]);
        self.go(single);
        let c = self.is(Cc::Ne, rlo, 0);
        self.b.br(c, one_word, &[], plain, &[]);
        self.go(one_word);
        let d = self.b.un(UnOp::Clz, rlo);
        let d = self.by(BinOp::Sub, d, 1);
        let full = self.is(Cc::Slt, d, 0);
        let half = self.by(BinOp::LShr, rlo, 1);
        let odd = self.by(BinOp::And, rlo, 1);
        let half = self.or(half, odd);
        let up = self.shl(rlo, d);
        let r = self.select(full, half, up);
        let d = self.b.cast(CastOp::Trunc, T::I32, d);
        let e2 = self.sub(e, d);
        self.b.jump(ready, &[r, e2]);

        let [m, e] = self.params(ready, [T::I64, T::I32]);
        self.go(ready);
        let [tiny, border, inexact, smaller, done] = self.blocks();
        let r = self.signed(m, sign);
        let c = self.is(Cc::Slt, e, -1022 - 62);
        self.b.br(c, tiny, &[], done, &[r]);
        self.go(tiny);
        let c = self.is(Cc::Eq, e, -1022 - 63);
        self.b.br(c, border, &[], smaller, &[]);
        self.go(border);
        let rest = self.by(BinOp::Shl, m, 53);
        let c = self.is(Cc::Ne, rest, 0);
        let top = self.b.f64(9223372036854775808.0);
        let down = self.b.un(UnOp::FNeg, top);
        let negative = self.is(Cc::Ne, sign, 0);
        let limit = self.select(negative, down, top);
        let exact = self.b.ins(Inst::Fcmp(Fcc::Ne, r, limit));
        let c = self.b.bin(BinOp::And, c, exact);
        self.b.br(c, inexact, &[], done, &[r]);
        self.go(inexact);
        let half = self.by(BinOp::LShr, m, 1);
        let odd = self.by(BinOp::And, m, 1);
        let half = self.or(half, odd);
        let half = self.by(BinOp::Or, half, 1 << 62);
        let r2 = self.signed(half, sign);
        let r2 = self.b.bin(BinOp::FAdd, r2, r2);
        let r2 = self.b.bin(BinOp::FSub, r2, limit);
        self.b.jump(done, &[r2]);
        self.go(smaller);
        let high = self.by(BinOp::LShr, m, 10);
        let lost = self.by(BinOp::Shl, m, 54);
        let lost = self.some(lost);
        let m2 = self.or(high, lost);
        let m2 = self.by(BinOp::Shl, m2, 10);
        let r2 = self.signed(m2, sign);
        self.b.jump(done, &[r2]);

        let [r] = self.params(done, [T::F64]);
        self.go(done);
        let r = self.scaled(r, e);
        self.b.ret(&[r]);
    }
    fn signed(&mut self, m: Value, sign: Value) -> Value {
        let r = self.b.cast(CastOp::SiToFp, Type::F64, m);
        let negative = self.is(Cc::Ne, sign, 0);
        let other = self.b.un(UnOp::FNeg, r);
        self.select(negative, other, r)
    }
    fn scaled(&mut self, mut r: Value, mut e: Value) -> Value {
        for _ in 0..2 {
            let (large, small) = (self.is(Cc::Sgt, e, 1023), self.is(Cc::Slt, e, -1022));
            let (up, down, one) = (self.b.f64(f64::from_bits(2046 << 52)), self.b.f64(f64::from_bits((1023 - 969) << 52)), self.b.f64(1.0));
            let factor = self.select(small, down, one);
            let factor = self.select(large, up, factor);
            r = self.b.bin(BinOp::FMul, r, factor);
            let (less, more) = (self.by(BinOp::Sub, e, 1023), self.by(BinOp::Add, e, 969));
            let next = self.select(small, more, e);
            e = self.select(large, less, next);
        }
        for (op, limit) in [(BinOp::SMin, 1023), (BinOp::SMax, -1022)] {
            e = self.by(op, e, limit);
        }
        let e = self.by(BinOp::Add, e, 1023);
        let e = self.wide(e);
        let bits = self.by(BinOp::Shl, e, 52);
        let factor = self.b.cast(CastOp::Bitcast, Type::F64, bits);
        self.b.bin(BinOp::FMul, r, factor)
    }
}
