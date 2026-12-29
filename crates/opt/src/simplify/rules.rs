use super::Simplifier;
use crate::control;
use crate::facts::Fact;
use crate::fold::{self, mask, sext};
use dream_ir::*;

type Placed = Option<(Value, u8)>;
const SHUFFLES: u32 = 6;
const JOINED: u32 = 3;

struct Turned {
    of: Value,
    down: bool,
    other_sign: bool,
}
impl Turned {
    fn compares(&self, cc: Cc) -> Cc {
        let cc = if self.down { cc.swap() } else { cc };
        if self.other_sign { cc.other_sign() } else { cc }
    }
}

impl Simplifier<'_> {
    pub fn rules(&mut self, op: Inst, ty: Type) -> Option<Value> {
        match op {
            Inst::Bin(o, a, b) if o.is_float() => self.float_bin(o, a, b, ty),
            Inst::Bin(o, a, b) => self.int_bin(o, a, b, ty),
            Inst::Un(o, a) => self.unary(o, a, ty),
            Inst::Cast(o, to, a) => self.casts(o, to, a),
            Inst::Cmp(cc, a, b) => self.compare(cc, a, b, ty),
            Inst::Fcmp(cc, a, b) => self.float_compare(cc, a, b, ty),
            Inst::Select(c, a, b) => self.selects(c, a, b, ty),
            Inst::Fma(a, b, c) => {
                let (x, y, z) = (self.kf(a)?, self.kf(b)?, self.kf(c)?);
                let r = fold::fma(ty, x, y, z)?;
                Some(self.konst(ty, r))
            }
            Inst::Addr { base, index, scale, disp } => self.addr(base, index, scale, disp),
            Inst::Splat(ty, a) => {
                let bits = self.k(a).or_else(|| self.kf(a))?;
                Some(self.konst(ty, bits))
            }
            Inst::Extract(a, l) => self.extract(a, l),
            Inst::Insert(a, x, l) => match self.def(x) {
                Inst::Extract(s, m) if s == a && m == l => Some(a),
                Inst::Cast(CastOp::Bitcast, _, one) => {
                    let Inst::Cast(CastOp::Bitcast, _, all) = self.def(a) else { return None };
                    let whole = self.f.ty(all);
                    if !whole.is_vector() || whole.scalar() != self.f.ty(one) {
                        return None;
                    }
                    let new = self.build(Inst::Insert(all, one, l), whole, None);
                    Some(self.cast(CastOp::Bitcast, ty, new))
                }
                _ => None,
            },
            Inst::Shuffle(a, b, c) => self.shuffle(a, b, c, ty),
            Inst::ShuffleBytes(a, by) => {
                if let Some(at) = self.within_a_block(by) {
                    return Some(self.build(Inst::ShuffleBytes(a, at), ty, None));
                }
                let from = self.byte_places(by)?;
                if from.iter().all(|x| x.is_none()) {
                    return Some(self.vconst(ty, vec![0; ty.bytes() as usize].into()));
                }
                let all: Option<Box<[u8]>> = from.into_iter().collect();
                Some(self.shuffled(a, a, all?, ty))
            }
            Inst::Reduce(o, a) => self.reduce(o, a, ty),
            Inst::Digest(o @ (DigestOp::AesKeyed | DigestOp::AesKeyedLast | DigestOp::AesUnkeyed | DigestOp::AesUnkeyedLast), x, k) => self.keyed(o, x, k),
            Inst::Digest(o @ (DigestOp::ExtractBits | DigestOp::DepositBits), x, m) => self.chosen_bits(o, x, m, ty),
            _ => None,
        }
    }

    fn keyed(&mut self, o: DigestOp, x: Value, k: Value) -> Option<Value> {
        let nothing = |v: Value| self.vector_constant(v).is_some_and(|(_, c)| self.f.consts[c].iter().all(|b| *b == 0));
        let mixed = if nothing(k) { x } else if nothing(x) { k } else { return None };
        let Inst::Bin(BinOp::Xor, a, b) = self.def(mixed) else { return None };
        Some(self.build(Inst::Digest(o, a, b), Type::I8.vec(16), None))
    }
    fn chosen_bits(&mut self, o: DigestOp, x: Value, m: Value, ty: Type) -> Option<Value> {
        let extracts = o == DigestOp::ExtractBits;
        let m = self.k(m)?;
        if let Some(x) = self.k(x) {
            return Some(self.konst(ty, if extracts { fold::extract_bits(x, m) } else { fold::deposit_bits(x, m) }));
        }
        let (low, len) = (m.trailing_zeros(), m.count_ones());
        if m == 0 || m >> low != mask(len) {
            return (m == 0).then(|| self.konst(ty, 0));
        }
        let (by, kept) = (self.konst(ty, low as u64), self.konst(ty, if extracts { mask(len) } else { m }));
        let moved = self.bin(if extracts { BinOp::LShr } else { BinOp::Shl }, x, by);
        Some(self.bin(BinOp::And, moved, kept))
    }

    fn known(&self, v: Value) -> Option<Fact> {
        Fact::tracks(self.f.ty(v)).then(|| self.fact(v))
    }

    fn vector_constant(&self, v: Value) -> Option<(Type, ConstId)> {
        match self.def(v) {
            Inst::Vconst(ty, c) => Some((ty, c)),
            _ => None,
        }
    }

    fn fold_bin(&mut self, o: BinOp, a: Value, b: Value, ty: Type) -> Option<Value> {
        if ty.is_vector() {
            let ((_, x), (_, y)) = (self.vector_constant(a)?, self.vector_constant(b)?);
            let (x, y) = (fold::lanes(ty, &self.f.consts[x]), fold::lanes(ty, &self.f.consts[y]));
            let r: Option<Vec<u64>> = x.iter().zip(&y).map(|(x, y)| fold::bin(o, ty, *x, *y)).collect();
            return Some(self.vconst(ty, fold::pack(ty, &r?)));
        }
        let get = |s: &Self, v| s.k(v).or_else(|| s.kf(v));
        let r = fold::bin(o, ty, get(self, a)?, get(self, b)?)?;
        Some(self.konst(ty, r))
    }

    fn float_bin(&mut self, o: BinOp, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        if let Some(v) = self.fold_bin(o, a, b, ty) {
            return Some(v);
        }
        match (o, self.def(a), self.def(b)) {
            (FAdd, _, Inst::Un(UnOp::FNeg, y)) => return Some(self.bin(FSub, a, y)),
            (FSub, _, Inst::Un(UnOp::FNeg, y)) => return Some(self.bin(FAdd, a, y)),
            (FAdd, Inst::Un(UnOp::FNeg, x), _) => return Some(self.bin(FSub, b, x)),
            (FAdd, Inst::Bin(FSub, zero, x), _) if self.kf(zero) == Some(0) && self.kf(b).is_some_and(|k| k << (64 - ty.scalar_bits() + 1) != 0) => return Some(self.bin(FSub, b, x)),
            _ => {}
        }
        let k = self.kf(b)?;
        let w = ty.scalar_bits();
        let one = if w == 32 { 1f32.to_bits() as u64 } else { 1f64.to_bits() };
        let two = if w == 32 { 2f32.to_bits() as u64 } else { 2f64.to_bits() };
        let sign = 1u64 << (w - 1);
        match o {
            FMul | FDiv if k == one => Some(a),
            FMul if k == two => Some(self.bin(FAdd, a, a)),
            FAdd if k == sign => Some(a),
            FSub if k == 0 => Some(a),
            FDiv => {
                let r = if w == 32 { (1.0 / f32::from_bits(k as u32)).to_bits() as u64 } else { (1.0 / f64::from_bits(k)).to_bits() };
                let (frac, exp) = if w == 32 { (k & 0x7f_ffff, k >> 23 & 0xff) } else { (k & ((1 << 52) - 1), k >> 52 & 0x7ff) };
                let bias = if w == 32 { 127 } else { 1023 };
                if frac != 0 || exp == 0 || exp >= 2 * bias {
                    return None;
                }
                let r = self.konst(ty, r);
                Some(self.bin(FMul, a, r))
            }
            FCopysign if k & sign == 0 => Some(self.un(UnOp::FAbs, a)),
            _ => None,
        }
    }

    fn int_bin(&mut self, o: BinOp, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        if let Some(v) = self.fold_bin(o, a, b, ty) {
            return Some(v);
        }
        let w = ty.scalar_bits();
        let m = mask(w);
        let kb = self.k(b);
        if o.associative() {
            if let Some(v) = self.associate(o, a, b, kb, ty) {
                return Some(v);
            }
        }
        match o {
            Add => self.add(a, b, kb, ty),
            Sub => self.sub(a, b, kb, ty),
            Mul => self.mul(a, b, kb, ty),
            And => self.and(a, b, kb, ty),
            Or => self.or(a, b, kb, ty),
            Xor => self.xor(a, b, kb, ty),
            AndNot => {
                if a == b {
                    return Some(self.konst(ty, 0));
                }
                if let Some(k) = kb {
                    return Some(self.bin_k(And, a, !k & m));
                }
                if self.k(a) == Some(0) {
                    return Some(a);
                }
                if let Inst::Un(UnOp::Not, x) = self.def(b) {
                    return Some(self.bin(And, a, x));
                }
                if w == 1 {
                    let n = self.un(UnOp::Not, b);
                    return Some(self.bin(And, a, n));
                }
                self.before_extension(AndNot, a, b, ty)
            }
            Shl | LShr | AShr | Rotl | Rotr => self.shift(o, a, b, kb, ty),
            UDiv | SDiv | URem | SRem => self.divide(o, a, b, kb, ty),
            SMin | SMax | UMin | UMax => {
                if a == b {
                    return Some(a);
                }
                if matches!(o, UMin | UMax) && (self.exact(a).is_some() || self.exact(b).is_some()) {
                    let (a, b) = (self.whole(a), self.whole(b));
                    let v = self.bin(o, a, b);
                    return Some(self.cast(CastOp::Exact, ty, v));
                }
                if let (Some(fa), Some(fb)) = (self.known(a), self.known(b))
                    && let Some(less) = Fact::compare(if matches!(o, SMin | SMax) { Cc::Sle } else { Cc::Ule }, &fa, &fb)
                {
                    let min = matches!(o, SMin | UMin);
                    return Some(if less == min { a } else { b });
                }
                self.converted_between(o, a, b, ty)
            }
            SAddSat | SSubSat | UAddSat | USubSat => {
                if kb == Some(0) {
                    return Some(a);
                }
                let (ck, plain) = match o {
                    SAddSat => (CkOp::SAdd, Add),
                    SSubSat => (CkOp::SSub, Sub),
                    UAddSat => (CkOp::UAdd, Add),
                    _ => (CkOp::USub, Sub),
                };
                let (fa, fb) = (self.known(a)?, self.known(b)?);
                match Fact::overflows(ck, ty, &fa, &fb) {
                    Some(false) => Some(self.bin(plain, a, b)),
                    Some(true) if o == UAddSat => Some(self.konst(ty, m)),
                    Some(true) if o == USubSat => Some(self.konst(ty, 0)),
                    _ => None,
                }
            }
            SMulHi | UMulHi if kb == Some(0) => Some(b),
            UMulHi if kb == Some(1) => Some(self.konst(ty, 0)),
            UMulHi if kb.is_some_and(u64::is_power_of_two) => Some(self.bin_k(LShr, a, (w - kb.unwrap().trailing_zeros()) as u64)),
            _ => None,
        }
    }

    fn associate(&mut self, o: BinOp, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        if let Some(k) = kb {
            if let Inst::Bin(p, x, c) = self.def(a) {
                if p == o {
                    if let Some(k2) = self.k(c) {
                        let k = fold::bin(o, ty, k, k2)?;
                        return Some(self.bin_k(o, x, k));
                    }
                }
            }
            return None;
        }
        for (x, y) in [(a, b), (b, a)] {
            if let Inst::Bin(p, z, c) = self.def(x) {
                if p == o && self.k(c).is_some() && self.single(x) {
                    let inner = self.bin(o, z, y);
                    return Some(self.bin(o, inner, c));
                }
            }
        }
        None
    }

    fn place_further(&mut self, a: Value, k: u64) -> Option<Value> {
        let Inst::Cast(CastOp::PtrToInt, _, p) = self.def(a) else { return None };
        if !self.single(a) || self.f.ty(a) != Type::I64 || self.f.ty(p) != Type::PTR || !self.points_inside(p, k as i64) {
            return None;
        }
        let further = |d: i32| i32::try_from((d as i64).checked_add(k as i64)?).ok();
        let place = match self.def(p) {
            Inst::GlobalAddr(g, d) => Inst::GlobalAddr(g, further(d)?),
            Inst::SlotAddr(s, d) => Inst::SlotAddr(s, further(d)?),
            _ => return None,
        };
        let p = self.build(place, Type::PTR, None);
        Some(self.cast(CastOp::PtrToInt, Type::I64, p))
    }
    fn add(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        if ty.scalar_bits() == 1 {
            return Some(self.bin(Xor, a, b));
        }
        if let Some(k) = kb {
            if k == 0 {
                return Some(a);
            }
            if let Inst::Bin(Sub, c, x) = self.def(a) {
                if let Some(c) = self.k(c) {
                    let c = self.konst(ty, c.wrapping_add(k));
                    return Some(self.bin(Sub, c, x));
                }
            }
            if let Inst::Un(UnOp::Not, x) = self.def(a) {
                let c = self.konst(ty, k.wrapping_sub(1));
                return Some(self.bin(Sub, c, x));
            }
            return self.place_further(a, k);
        }
        if a == b {
            return Some(self.bin_k(Shl, a, 1));
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.def(x) {
                Inst::Un(UnOp::Neg, n) => return Some(self.bin(Sub, y, n)),
                Inst::Un(UnOp::Not, n) if n == y => return Some(self.konst(ty, mask(64))),
                Inst::Bin(Sub, p, q) if q == y => return Some(p),
                Inst::Bin(And, p, q) if self.late && self.single(x) && !ty.is_vector() => {
                    let picked = |s: &Self, v: Value| match s.def(v) {
                        Inst::Cast(CastOp::Sext, _, c) if s.f.ty(c) == Type::B1 => Some(c),
                        _ => None,
                    };
                    if let Some((c, by)) = picked(self, q).map(|c| (c, p)).or_else(|| picked(self, p).map(|c| (c, q))) {
                        let more = self.bin(Add, y, by);
                        return Some(self.select(c, more, y));
                    }
                }
                Inst::Bin(Sub, c, q) if self.k(c).is_some() && self.single(x) => {
                    let inner = self.bin(Sub, y, q);
                    return Some(self.bin(Add, inner, c));
                }
                _ => {}
            }
        }
        self.combine_multiples(Add, a, b)
    }

    fn multiple(&self, v: Value) -> (Value, u64) {
        match self.def(v) {
            Inst::Bin(BinOp::Mul, x, c) if self.single(v) => self.k(c).map_or((v, 1), |c| (x, c)),
            Inst::Bin(BinOp::Shl, x, c) if self.single(v) => {
                let w = self.f.ty(v).scalar_bits() as u64;
                self.k(c).map_or((v, 1), |c| (x, 1 << (c & (w - 1))))
            }
            _ => (v, 1),
        }
    }
    fn combine_multiples(&mut self, o: BinOp, a: Value, b: Value) -> Option<Value> {
        let ((x, ca), (y, cb)) = (self.multiple(a), self.multiple(b));
        if x == y {
            let c = if o == BinOp::Add { ca.wrapping_add(cb) } else { ca.wrapping_sub(cb) };
            return Some(self.bin_k(BinOp::Mul, x, c));
        }
        if ca == cb && ca != 1 {
            let both = self.bin(o, x, y);
            return Some(self.bin_k(BinOp::Mul, both, ca));
        }
        if let (Inst::Bin(BinOp::Mul, p, q), Inst::Bin(BinOp::Mul, r, s)) = (self.def(a), self.def(b)) {
            if self.single(a) && self.single(b) && self.k(q).is_none() && self.k(s).is_none() {
                for (p, q, r, s) in [(p, q, r, s), (p, q, s, r), (q, p, r, s), (q, p, s, r)] {
                    if p == r {
                        let sum = self.bin(o, q, s);
                        return Some(self.bin(BinOp::Mul, p, sum));
                    }
                }
            }
        }
        None
    }

    fn sub(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        if ty.scalar_bits() == 1 {
            return Some(self.bin(Xor, a, b));
        }
        if a == b {
            return Some(self.konst(ty, 0));
        }
        if let Some(k) = kb {
            return Some(self.bin_k(Add, a, k.wrapping_neg()));
        }
        match self.k(a) {
            Some(0) => return Some(self.un(UnOp::Neg, b)),
            Some(k) if k == mask(ty.scalar_bits()) => return Some(self.un(UnOp::Not, b)),
            Some(k) => {
                match self.def(b) {
                    Inst::Bin(Add, x, c) => {
                        if let Some(c) = self.k(c) {
                            let c = self.konst(ty, k.wrapping_sub(c));
                            return Some(self.bin(Sub, c, x));
                        }
                    }
                    Inst::Bin(Sub, c, x) => {
                        if let Some(c) = self.k(c) {
                            return Some(self.bin_k(Add, x, k.wrapping_sub(c)));
                        }
                    }
                    Inst::Un(UnOp::Neg, x) => return Some(self.bin(Add, x, a)),
                    _ => {}
                }
                return None;
            }
            None => {}
        }
        match self.def(b) {
            Inst::Un(UnOp::Neg, x) => return Some(self.bin(Add, a, x)),
            Inst::Bin(Sub, x, y) if x == a => return Some(y),
            Inst::Bin(Mul, q, d) if !self.late => {
                for (q, d) in [(q, d), (d, q)] {
                    match self.def(q) {
                        Inst::Bin(UDiv, x, y) if (x, y) == (a, d) => return Some(self.bin(URem, a, d)),
                        Inst::Bin(SDiv, x, y) if (x, y) == (a, d) => return Some(self.bin(SRem, a, d)),
                        _ => {}
                    }
                }
            }
            Inst::Bin(Shl, q, n) if matches!(self.def(q), Inst::Bin(LShr, x, m) if (x, m) == (a, n)) && self.k(n).is_some() => {
                let n = self.k(n)? & (ty.scalar_bits() as u64 - 1);
                return Some(self.bin_k(And, a, mask(n as u32)));
            }
            Inst::Bin(And, x, c) if x == a && self.k(c).is_some() => {
                let c = !self.k(c)?;
                return Some(self.bin_k(And, a, c));
            }
            Inst::Bin(Sub, x, y) if self.single(b) => {
                let s = self.bin(Add, a, y);
                return Some(self.bin(Sub, s, x));
            }
            Inst::Bin(Add, x, y) => {
                if x == a || y == a {
                    return Some(self.un(UnOp::Neg, if x == a { y } else { x }));
                }
                if let Some(c) = self.k(y) {
                    if self.single(b) || matches!(self.def(a), Inst::Bin(Add, p, _) if p == x) {
                        let s = self.bin(Sub, a, x);
                        return Some(self.bin_k(Add, s, c.wrapping_neg()));
                    }
                }
            }
            _ => {}
        }
        match self.def(a) {
            Inst::Bin(Add, x, y) => {
                if x == b || y == b {
                    return Some(if x == b { y } else { x });
                }
                if self.k(y).is_some() && (self.single(a) || matches!(self.def(b), Inst::Bin(Add, p, _) if p == x)) {
                    let s = self.bin(Sub, x, b);
                    return Some(self.bin(Add, s, y));
                }
                if let Inst::Bin(Add, p, q) = self.def(b) {
                    for (x, y, p, q) in [(x, y, p, q), (x, y, q, p), (y, x, p, q), (y, x, q, p)] {
                        if x == p {
                            return Some(self.bin(Sub, y, q));
                        }
                    }
                }
            }
            Inst::Bin(Sub, x, y) if x == b => return Some(self.un(UnOp::Neg, y)),
            _ => {}
        }
        self.combine_multiples(Sub, a, b)
    }

    fn mul(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let w = ty.scalar_bits();
        if w == 1 {
            return Some(self.bin(And, a, b));
        }
        if let Some(k) = kb {
            if k == 0 {
                return Some(b);
            }
            if k == 1 {
                return Some(a);
            }
            if k == mask(w) {
                return Some(self.un(UnOp::Neg, a));
            }
            if k.is_power_of_two() {
                return Some(self.bin_k(Shl, a, k.trailing_zeros() as u64));
            }
            match self.def(a) {
                Inst::Un(UnOp::Neg, x) => return Some(self.bin_k(Mul, x, k.wrapping_neg())),
                Inst::Bin(Shl, x, c) => {
                    if let Some(c) = self.k(c) {
                        return Some(self.bin_k(Mul, x, k << (c & (w as u64 - 1))));
                    }
                }
                Inst::Bin(Add, x, c) if self.single(a) => {
                    if let Some(c) = self.k(c) {
                        let p = self.bin(Mul, x, b);
                        return Some(self.bin_k(Add, p, c.wrapping_mul(k)));
                    }
                }
                _ => {}
            }
            return None;
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.def(x) {
                Inst::Cast(CastOp::Zext, _, c) if self.f.ty(c) == Type::B1 => {
                    let zero = self.konst(ty, 0);
                    return Some(self.select(c, y, zero));
                }
                Inst::Bin(Shl, one, n) if self.k(one) == Some(1) => return Some(self.bin(Shl, y, n)),
                Inst::Un(UnOp::Neg, p) => {
                    if let Inst::Un(UnOp::Neg, q) = self.def(y) {
                        return Some(self.bin(Mul, p, q));
                    }
                }
                _ => {}
            }
        }
        None
    }

    fn and(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let w = ty.scalar_bits();
        let m = mask(w);
        if a == b {
            return Some(a);
        }
        if let Some(k) = kb {
            if k == 0 {
                return Some(b);
            }
            if k == m {
                return Some(a);
            }
            if let Some(f) = self.known(a) {
                if f.possible() & m & !k == 0 {
                    return Some(a);
                }
            }
            match self.def(a) {
                Inst::Bin(Or, x, c) | Inst::Bin(Xor, x, c) => {
                    if self.k(c).is_some_and(|c| c & k == 0) {
                        return Some(self.bin(And, x, b));
                    }
                }
                Inst::Cast(CastOp::Zext, _, x) if k & mask(self.f.ty(x).scalar_bits()) == mask(self.f.ty(x).scalar_bits()) => return Some(a),
                Inst::Cast(CastOp::Zext, t, x) if self.f.ty(x) != Type::B1 && self.single(a) => {
                    let y = self.bin_k(And, x, k);
                    return Some(self.cast(CastOp::Zext, t, y));
                }
                Inst::Cast(CastOp::Sext, _, x) if self.f.ty(x) != Type::B1 && k & !mask(self.f.ty(x).scalar_bits()) == 0 => {
                    let z = self.cast(CastOp::Zext, ty, x);
                    return Some(self.bin(And, z, b));
                }
                Inst::Bin(AShr, x, c) => {
                    let n = self.k(c)? & (w as u64 - 1);
                    if k & !(m >> n) == 0 {
                        let s = self.bin(LShr, x, c);
                        return Some(self.bin(And, s, b));
                    }
                }
                _ => {}
            }
            return None;
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.def(x) {
                Inst::Un(UnOp::Not, n) => {
                    if n == y {
                        return Some(self.konst(ty, 0));
                    }
                    if w > 1 {
                        return Some(self.bin(AndNot, y, n));
                    }
                }
                Inst::Bin(Or, p, q) if p == y || q == y => return Some(y),
                Inst::Bin(And, p, q) if p == y || q == y => return Some(x),
                _ => {}
            }
        }
        if ty == Type::B1 {
            return self.join_compares(a, b, true);
        }
        self.before_extension(And, a, b, ty).or_else(|| self.lanes_against_one(a, b, true))
    }

    fn before_extension(&mut self, o: BinOp, a: Value, b: Value, ty: Type) -> Option<Value> {
        if let (Inst::Shuffle(x, p, m), Inst::Shuffle(y, q, k)) = (self.def(a), self.def(b)) {
            let one_each = x == p && y == q && self.f.ty(x) == self.f.ty(y) && self.f.ty(x).scalar() != Type::B1 && self.single(a) && self.single(b);
            if !one_each || self.f.consts[m] != self.f.consts[k] {
                return None;
            }
            let both = self.bin(o, x, y);
            return Some(self.build(Inst::Shuffle(both, both, m), ty, None));
        }
        let (Inst::Cast(CastOp::Sext, _, x), Inst::Cast(CastOp::Sext, _, y)) = (self.def(a), self.def(b)) else { return None };
        let alike = ty.is_vector() && self.f.ty(x) == self.f.ty(y) && self.f.ty(x).scalar() != Type::B1;
        if !alike || !self.single(a) && !self.single(b) {
            return None;
        }
        let both = self.bin(o, x, y);
        Some(self.cast(CastOp::Sext, ty, both))
    }

    fn join_compares(&mut self, a: Value, b: Value, and: bool) -> Option<Value> {
        let (Inst::Cmp(c1, x1, y1), Inst::Cmp(c2, x2, y2)) = (self.def(a), self.def(b)) else { return None };
        if self.f.ty(x1) != self.f.ty(x2) || self.f.ty(x1).is_vector() {
            return None;
        }
        if x1 == x2 && y1 == y2 || x1 == y2 && y1 == x2 {
            let c2 = if x1 == x2 { c2 } else { c2.swap() };
            let bits = |c: Cc| match c {
                Cc::Eq => Some((2, 3)),
                Cc::Ne => Some((5, 3)),
                Cc::Slt => Some((1, 1)),
                Cc::Sle => Some((3, 1)),
                Cc::Sgt => Some((4, 1)),
                Cc::Sge => Some((6, 1)),
                Cc::Ult => Some((1, 2)),
                Cc::Ule => Some((3, 2)),
                Cc::Ugt => Some((4, 2)),
                Cc::Uge => Some((6, 2)),
            };
            let ((p, s1), (q, s2)) = (bits(c1)?, bits(c2)?);
            let sign = s1 & s2;
            if sign == 0 {
                return None;
            }
            let r = if and { p & q } else { p | q };
            let signed = sign & 1 != 0;
            let cc = match r {
                0 => return Some(self.konst(Type::B1, 0)),
                7 => return Some(self.konst(Type::B1, 1)),
                2 => Cc::Eq,
                5 => Cc::Ne,
                1 => if signed { Cc::Slt } else { Cc::Ult },
                3 => if signed { Cc::Sle } else { Cc::Ule },
                4 => if signed { Cc::Sgt } else { Cc::Ugt },
                _ => if signed { Cc::Sge } else { Cc::Uge },
            };
            return Some(self.cmp(cc, x1, y1));
        }
        let ty = self.f.ty(x1);
        if !Fact::tracks(ty) || ty.is_ptr() {
            return None;
        }
        for ((c1, x1, y1), (c2, x2, y2)) in [((c1, x1, y1), (c2, x2, y2)), ((c2, x2, y2), (c1, x1, y1))] {
            let (c1, c2) = if and { (c1, c2) } else { (c1.negate(), c2.negate()) };
            let nonnegative = c1 == Cc::Sgt && self.k(y1) == Some(mask(ty.scalar_bits())) || c1 == Cc::Sge && self.k(y1) == Some(0);
            if !nonnegative {
                continue;
            }
            let (c2, hi) = match c2 {
                Cc::Slt | Cc::Sle if x2 == x1 => (c2, y2),
                Cc::Sgt | Cc::Sge if y2 == x1 => (c2.swap(), x2),
                _ => continue,
            };
            if self.fact(hi).nonnegative() {
                let cc = if c2 == Cc::Slt { Cc::Ult } else { Cc::Ule };
                let r = self.cmp(if and { cc } else { cc.negate() }, x1, hi);
                return Some(r);
            }
        }
        if x1 == x2 {
            let (k1, k2) = (self.k(y1)?, self.k(y2)?);
            let (r1, r2) = (interval(if and { c1 } else { c1.negate() }, k1, ty)?, interval(if and { c2 } else { c2.negate() }, k2, ty)?);
            let (start, len) = intersect(r1, r2, mask(ty.scalar_bits()))?;
            let base = self.bin_k(BinOp::Add, x1, start.wrapping_neg());
            let k = self.konst(ty, len);
            return Some(self.cmp(if and { Cc::Ule } else { Cc::Ugt }, base, k));
        }
        None
    }

    fn or(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let w = ty.scalar_bits();
        let m = mask(w);
        if a == b {
            return Some(a);
        }
        if let Some(k) = kb {
            if k == 0 {
                return Some(a);
            }
            if k == m {
                return Some(b);
            }
            if let Some(f) = self.known(a) {
                if f.ones & k == k {
                    return Some(a);
                }
            }
            if let Inst::Bin(And, x, c) = self.def(a) {
                if self.k(c).is_some_and(|c| (c | k) == m) {
                    return Some(self.bin(Or, x, b));
                }
            }
            return None;
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.def(x) {
                Inst::Un(UnOp::Not, n) if n == y => return Some(self.konst(ty, m)),
                Inst::Bin(And, p, q) if p == y || q == y => return Some(y),
                Inst::Bin(Or, p, q) if p == y || q == y => return Some(x),
                Inst::Bin(Shl, p, n) => {
                    if let Inst::Bin(LShr, q, r) = self.def(y) {
                        if p == q {
                            if let Some(v) = self.rotate(p, n, r, w) {
                                return Some(v);
                            }
                        }
                    }
                }
                Inst::Bin(And, p, q) => {
                    if let Inst::Bin(AndNot, r, s) = self.def(y) {
                        if let (Some(t), true) = (if q == s { Some(p) } else if p == s { Some(q) } else { None }, self.single(x) && self.single(y)) {
                            let d = self.bin(Xor, t, r);
                            let k = self.bin(And, d, s);
                            return Some(self.bin(Xor, k, r));
                        }
                    }
                }
                _ => {}
            }
        }
        if ty == Type::B1 {
            return self.join_compares(a, b, false);
        }
        if ty.is_vector()
            && let Some(r) = self.joined_shuffles(a, b, ty).or_else(|| self.tests_at_once(a, b)).or_else(|| self.lanes_against_one(a, b, false))
        {
            return Some(r);
        }
        self.byte_permutation(a, b, ty).or_else(|| self.majority(Or, a, b)).or_else(|| self.common_and(Or, a, b))
    }

    fn lanes_against_one(&mut self, a: Value, b: Value, and: bool) -> Option<Value> {
        use BinOp::*;
        let (Inst::Cmp(c, x, k), Inst::Cmp(d, y, l)) = (self.def(a), self.def(b)) else { return None };
        let ty = self.f.ty(x);
        if !ty.is_vector() || !ty.is_int() || !(8..=32).contains(&ty.scalar_bits()) || self.f.ty(y) != ty || !self.single(a) || !self.single(b) {
            return None;
        }
        let sides = [(c, x, k), (c.swap(), k, x)].into_iter().flat_map(|p| [(d, y, l), (d.swap(), l, y)].map(|q| (p, q)));
        let ((cc, x, one), (_, y, _)) = sides.into_iter().find(|(p, q)| p.0 == q.0 && p.2 == q.2)?;
        let nearest = match (cc, and) {
            (Cc::Slt | Cc::Sle, false) | (Cc::Sgt | Cc::Sge, true) => SMin,
            (Cc::Sgt | Cc::Sge, false) | (Cc::Slt | Cc::Sle, true) => SMax,
            (Cc::Ult | Cc::Ule, false) | (Cc::Ugt | Cc::Uge, true) => UMin,
            (Cc::Ugt | Cc::Uge, false) | (Cc::Ult | Cc::Ule, true) => UMax,
            (Cc::Eq | Cc::Ne, _) => return None,
        };
        let both = self.bin(nearest, x, y);
        Some(self.cmp(cc, both, one))
    }
    fn tests_at_once(&mut self, a: Value, b: Value) -> Option<Value> {
        let ((x, over_x), (y, over_y)) = (self.lanes_that_differ_from_zero(a)?, self.lanes_that_differ_from_zero(b)?);
        if self.f.ty(x) != self.f.ty(y) {
            return None;
        }
        let part = |s: &Self, v: Value| match s.def(v) {
            Inst::Bin(BinOp::And, v, c) if s.vector_constant(c).is_some() => (v, Some(c)),
            _ => (v, None),
        };
        let ((x, y), shared) = match (part(self, x), part(self, y)) {
            ((x, Some(c)), (y, Some(d))) if c == d => ((x, y), Some(c)),
            _ => ((x, y), None),
        };
        let within = |s: &mut Self, v: Value, over: Option<Value>| over.map_or(v, |m| s.bin(BinOp::And, v, m));
        let (x, y) = (within(self, x, over_x), within(self, y, over_y));
        let either = self.bin(BinOp::Or, x, y);
        let tested = shared.map_or(either, |c| self.bin(BinOp::And, either, c));
        let ty = self.f.ty(tested);
        let zero = self.vconst(ty, vec![0; ty.bytes() as usize].into());
        Some(self.cmp(Cc::Ne, tested, zero))
    }
    fn lanes_that_differ_from_zero(&self, v: Value) -> Option<(Value, Option<Value>)> {
        let tested = |v: Value| match self.def(v) {
            Inst::Cmp(Cc::Ne, x, z) if self.single(v) && self.f.ty(x) == self.f.ty(v) && self.whole_mask(z) == Some(false) => Some(x),
            _ => None,
        };
        if let Some(x) = tested(v) {
            return Some((x, None));
        }
        let Inst::Bin(BinOp::And, p, q) = self.def(v) else { return None };
        if !self.single(v) {
            return None;
        }
        let one = |p: Value, q: Value| self.lanes_are_whole(q, 4).then(|| tested(p)).flatten().map(|x| (x, Some(q)));
        one(p, q).or_else(|| one(q, p))
    }
    fn lanes_are_whole(&self, v: Value, depth: u32) -> bool {
        let whole = |v: Value| depth > 0 && self.lanes_are_whole(v, depth - 1);
        match self.def(v) {
            Inst::Cmp(..) | Inst::Fcmp(..) => true,
            Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, a, b) => whole(a) && whole(b),
            Inst::Un(UnOp::Not, a) => whole(a),
            Inst::Cast(CastOp::Sext, _, a) => self.f.ty(a).scalar() == Type::B1 || whole(a),
            Inst::Shuffle(a, b, _) => whole(a) && whole(b),
            _ => self.whole_mask(v).is_some(),
        }
    }

    fn rotate(&mut self, x: Value, left: Value, right: Value, w: u32) -> Option<Value> {
        let w = w as u64;
        if let (Some(l), Some(r)) = (self.k(left), self.k(right)) {
            return ((l + r) & (w - 1) == 0 && l & (w - 1) != 0).then(|| self.bin(BinOp::Rotl, x, left));
        }
        let complement = |s: &Self, n: Value, of: Value| match s.def(n) {
            Inst::Un(UnOp::Neg, y) => y == of,
            Inst::Bin(BinOp::Sub, c, y) => y == of && s.k(c).is_some_and(|c| c & (w - 1) == 0),
            _ => false,
        };
        if complement(self, right, left) {
            return Some(self.bin(BinOp::Rotl, x, left));
        }
        if complement(self, left, right) {
            return Some(self.bin(BinOp::Rotr, x, right));
        }
        None
    }

    fn byte_permutation(&mut self, a: Value, b: Value, ty: Type) -> Option<Value> {
        let w = ty.scalar_bits();
        if ty.is_vector() || w < 16 {
            return None;
        }
        let mut bytes = [None; 8];
        let mut budget = 40;
        for v in [a, b] {
            self.trace_bytes(v, 0, 0, w / 8, &mut bytes, &mut budget)?;
        }
        let n = (w / 8) as usize;
        let (src, _) = bytes[0]?;
        for (k, b) in bytes[..n].iter().enumerate() {
            if *b != Some((src, (n - 1 - k) as u32)) {
                return None;
            }
        }
        let st = self.f.ty(src);
        if st.scalar_bits() < w {
            return None;
        }
        let x = if st == ty { src } else { self.cast(CastOp::Trunc, ty, src) };
        Some(self.un(UnOp::Bswap, x))
    }

    fn part_of(&self, v: Value, from: u32, to: Type, budget: u32) -> Option<Value> {
        let ty = self.f.ty(v);
        if budget == 0 || ty.is_vector() || !ty.is_int() || to == Type::B1 {
            return None;
        }
        if from == 0 && ty == to {
            return Some(v);
        }
        let (w, n) = (ty.scalar_bits(), to.scalar_bits());
        if from + n > w {
            return None;
        }
        let wanted = mask(n) << from;
        let by = |c: Value| self.k(c).map(|c| c as u32 & (w - 1));
        match self.def(v) {
            Inst::Bin(BinOp::Or, x, y) => {
                let rest = |z: Value| !self.is_constant(z) && Fact::tracks(ty) && self.fact(z).possible() & wanted == 0;
                let x = if rest(y) { x } else { Some(y).filter(|_| rest(x))? };
                self.part_of(x, from, to, budget - 1)
            }
            Inst::Bin(BinOp::And, x, c) if self.k(c).is_some_and(|c| c & wanted == wanted) => self.part_of(x, from, to, budget - 1),
            Inst::Bin(BinOp::Shl, x, c) => self.part_of(x, from.checked_sub(by(c)?)?, to, budget - 1),
            Inst::Bin(BinOp::LShr, x, c) => self.part_of(x, from + by(c)?, to, budget - 1),
            Inst::Cast(CastOp::Zext | CastOp::Trunc, _, x) => self.part_of(x, from, to, budget - 1),
            _ => None,
        }
    }

    fn trace_bytes(&self, v: Value, from: u32, to: u32, len: u32, out: &mut [Option<(Value, u32)>; 8], budget: &mut u32) -> Option<()> {
        *budget = budget.checked_sub(1)?;
        let ty = self.f.ty(v);
        if ty.is_vector() || !ty.is_int() || ty == Type::B1 {
            return None;
        }
        let size = ty.scalar_bytes();
        let len = len.min(size.saturating_sub(from));
        if len == 0 {
            return Some(());
        }
        let bits = |c: u64| c.is_multiple_of(8).then_some((c / 8) as u32);
        match self.def(v) {
            Inst::Bin(BinOp::Or, a, b) => {
                self.trace_bytes(a, from, to, len, out, budget)?;
                self.trace_bytes(b, from, to, len, out, budget)
            }
            Inst::Bin(BinOp::Shl, x, c) if self.k(c).is_some() => {
                let s = bits(self.k(c)? & (size * 8 - 1) as u64)?;
                let skip = s.saturating_sub(from).min(len);
                self.trace_bytes(x, (from + skip).checked_sub(s).unwrap_or(0), to + skip, len - skip, out, budget)
            }
            Inst::Bin(BinOp::LShr, x, c) if self.k(c).is_some() => {
                let s = bits(self.k(c)? & (size * 8 - 1) as u64)?;
                self.trace_bytes(x, from + s, to, len, out, budget)
            }
            Inst::Bin(BinOp::And, x, c) if self.k(c).is_some() => {
                let m = self.k(c)?;
                for k in 0..len {
                    match m >> ((from + k) * 8) & 0xff {
                        0 => {}
                        0xff => self.trace_bytes(x, from + k, to + k, 1, out, budget)?,
                        _ => return None,
                    }
                }
                Some(())
            }
            Inst::Cast(CastOp::Zext, _, x) if self.f.ty(x) != Type::B1 => self.trace_bytes(x, from, to, len, out, budget),
            Inst::Cast(CastOp::Trunc, _, x) => self.trace_bytes(x, from, to, len, out, budget),
            _ => {
                for k in 0..len {
                    let slot = &mut out[(to + k) as usize];
                    if slot.is_some() {
                        return None;
                    }
                    *slot = Some((v, from + k));
                }
                Some(())
            }
        }
    }

    fn xor(&mut self, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let m = mask(ty.scalar_bits());
        if a == b {
            return Some(self.konst(ty, 0));
        }
        if let Some(k) = kb {
            if k == 0 {
                return Some(a);
            }
            if k == m {
                return Some(self.un(UnOp::Not, a));
            }
            if let Inst::Un(UnOp::Not, x) = self.def(a) {
                return Some(self.bin_k(Xor, x, !k & m));
            }
            return None;
        }
        for (x, y) in [(a, b), (b, a)] {
            match self.def(x) {
                Inst::Bin(Xor, p, q) if p == y || q == y => return Some(if p == y { q } else { p }),
                Inst::Un(UnOp::Not, n) => {
                    let r = self.bin(Xor, n, y);
                    return Some(self.un(UnOp::Not, r));
                }
                _ => {}
            }
        }
        if let (Inst::Bin(And, p, q), Inst::Bin(Or, r, s)) | (Inst::Bin(Or, r, s), Inst::Bin(And, p, q)) = (self.def(a), self.def(b)) {
            if (p, q) == (r, s) || (p, q) == (s, r) {
                return Some(self.bin(Xor, p, q));
            }
        }
        self.majority(Xor, a, b).or_else(|| self.common_and(Xor, a, b))
    }

    fn common_and(&mut self, o: BinOp, a: Value, b: Value) -> Option<Value> {
        let (Inst::Bin(BinOp::And, p, q), Inst::Bin(BinOp::And, r, s)) = (self.def(a), self.def(b)) else { return None };
        if self.is_constant(q) || self.is_constant(s) || !self.single(a) || !self.single(b) {
            return None;
        }
        let (shared, x, y) = [(p, q, r, s), (p, q, s, r), (q, p, r, s), (q, p, s, r)].into_iter().find(|t| t.0 == t.2).map(|t| (t.0, t.1, t.3))?;
        let inner = self.bin(o, x, y);
        Some(self.bin(BinOp::And, shared, inner))
    }

    fn byte_places(&self, by: Value) -> Option<Vec<Option<u8>>> {
        let (_, c) = self.vector_constant(by)?;
        Some(self.f.consts[c].iter().enumerate().map(|(k, b)| (b & 128 == 0).then_some(k as u8 & !15 | b & 15)).collect())
    }
    fn shuffled(&mut self, a: Value, b: Value, places: Box<[u8]>, ty: Type) -> Value {
        let c = match self.const_ids.get(&places) {
            Some(&c) => c,
            None => self.f.consts.push(places),
        };
        self.build(Inst::Shuffle(a, b, c), ty, None)
    }
    fn joined_shuffles(&mut self, a: Value, b: Value, ty: Type) -> Option<Value> {
        let shuffles = |v: Value| matches!(self.def(v), Inst::ShuffleBytes(..) | Inst::Bin(BinOp::Or, ..));
        if !shuffles(a) || !shuffles(b) {
            return None;
        }
        self.joined_from(a, b, ty, true).or_else(|| self.joined_from(a, b, ty, false))
    }
    fn joined_from(&mut self, a: Value, b: Value, ty: Type, looks_through: bool) -> Option<Value> {
        let bytes = self.placed(a, b, JOINED, looks_through)?;
        let mut from: Vec<Value> = vec![];
        let mut places = Vec::with_capacity(bytes.len());
        for b in &bytes {
            let (v, at) = (*b)?;
            let k = from.iter().position(|x| *x == v).unwrap_or(from.len());
            if k == from.len() {
                from.push(v);
            }
            if k > 1 {
                return None;
            }
            places.push(at + k as u8 * ty.lanes() as u8);
        }
        Some(self.shuffled(from[0], *from.last()?, places.into(), ty))
    }
    fn placed(&self, a: Value, b: Value, depth: u32, looks_through: bool) -> Option<Vec<Placed>> {
        let (a, b) = (self.places_of(a, depth, looks_through)?, self.places_of(b, depth, looks_through)?);
        a.into_iter()
            .zip(b)
            .map(|x| match x {
                (Some(_), Some(_)) => None,
                (x, y) => Some(x.or(y)),
            })
            .collect()
    }
    fn places_of(&self, v: Value, depth: u32, looks_through: bool) -> Option<Vec<Placed>> {
        match self.def(v) {
            Inst::Bin(BinOp::Or, a, b) if depth > 0 => self.placed(a, b, depth - 1, looks_through),
            Inst::ShuffleBytes(t, by) => Some(self.byte_places(by)?.into_iter().map(|x| x.map(|k| if looks_through { self.origin(t, k) } else { (t, k) })).collect()),
            _ => None,
        }
    }
    fn origin(&self, v: Value, byte: u8) -> (Value, u8) {
        let ty = self.f.ty(v);
        if let Inst::Shuffle(a, b, c) = self.def(v)
            && self.f.ty(a) == ty
        {
            let from = self.f.consts[c][byte as usize];
            return if (from as u32) < ty.lanes() { (a, from) } else { (b, from - ty.lanes() as u8) };
        }
        (v, byte)
    }
    fn within_a_block(&self, by: Value) -> Option<Value> {
        let Inst::Bin(BinOp::UAddSat, x, past) = self.def(by) else { return None };
        let every = |v: Value, holds: &dyn Fn(u8) -> bool| self.vector_constant(v).is_some_and(|(_, c)| self.f.consts[c].iter().all(|b| holds(*b)));
        let small = match self.def(x) {
            Inst::Bin(BinOp::And | BinOp::UMin, p, q) => every(p, &|b| b < 16) || every(q, &|b| b < 16),
            Inst::Bin(BinOp::LShr, _, n) => every(n, &|b| (4..8).contains(&b)),
            _ => false,
        };
        (small && every(past, &|b| b == 0x70)).then_some(x)
    }

    fn majority(&mut self, o: BinOp, a: Value, b: Value) -> Option<Value> {
        let (Inst::Bin(BinOp::And, p, q), Inst::Bin(BinOp::And, r, s)) = (self.def(a), self.def(b)) else { return None };
        if !self.single(a) || !self.single(b) {
            return None;
        }
        let mut votes = [(p, q, r, s), (q, p, r, s), (r, s, p, q), (s, r, p, q)].into_iter().find_map(|(alone, mixed, r, s)| {
            let Inst::Bin(inner, t, u) = self.def(mixed) else { return None };
            let fits = inner == BinOp::Xor || inner == BinOp::Or && o == BinOp::Or;
            (fits && ((t, u) == (r, s) || (t, u) == (s, r)) && self.single(mixed)).then_some([alone, r, s])
        })?;
        votes.sort();
        let [first, middle, last] = votes;
        let (x, y) = (self.bin(BinOp::Xor, first, middle), self.bin(BinOp::Xor, middle, last));
        let differ = self.bin(BinOp::And, x, y);
        Some(self.bin(BinOp::Xor, middle, differ))
    }

    fn shift(&mut self, o: BinOp, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let w = ty.scalar_bits();
        let m = mask(w);
        let low = w as u64 - 1;
        if w == 1 || self.k(a) == Some(0) {
            return Some(a);
        }
        if self.k(a) == Some(m) && matches!(o, AShr | Rotl | Rotr) {
            return Some(a);
        }
        let Some(k) = kb else {
            return match self.def(b) {
                Inst::Bin(And, n, c) if self.k(c).is_some_and(|c| c & low == low) => Some(self.bin(o, a, n)),
                Inst::Bin(Add, n, c) if self.k(c).is_some_and(|c| c & low == 0) => Some(self.bin(o, a, n)),
                Inst::Bin(Sub, c, n) if self.k(c).is_some_and(|c| c & low == 0) && self.k(c) != Some(0) => {
                    let n = self.un(UnOp::Neg, n);
                    Some(self.bin(o, a, n))
                }
                Inst::Un(UnOp::Neg, n) if matches!(o, Rotl | Rotr) => Some(self.bin(if o == Rotl { Rotr } else { Rotl }, a, n)),
                _ => None,
            };
        };
        let n = k & low;
        if n == 0 {
            return Some(a);
        }
        if n != k {
            return Some(self.bin_k(o, a, n));
        }
        if o == Rotr {
            return Some(self.bin_k(Rotl, a, w as u64 - n));
        }
        if o == AShr && self.known(a).is_some_and(|f| f.nonnegative()) {
            return Some(self.bin(LShr, a, b));
        }
        let inner = self.def(a);
        if let Inst::Bin(And, x, c) = inner
            && let Some(c) = self.k(c)
            && ty.is_vector()
            && matches!(o, Shl | LShr)
            && self.f.holds_whole_lanes(x, 7)
        {
            return Some(self.bin_k(And, x, if o == Shl { c << n & m } else { c >> n }));
        }
        if let (LShr | AShr, Inst::Bin(Add, x, c)) = (o, inner) {
            if let Some(lost) = self.k(c).map(|c| c & mask(n as u32)).filter(|c| *c != 0) {
                if self.known(x).is_some_and(|f| 64 - lost.leading_zeros() <= f.trailing_zeros()) {
                    let kept = self.k(c)? - lost;
                    let x = self.bin_k(Add, x, kept);
                    return Some(self.bin(o, x, b));
                }
            }
        }
        if let Inst::Bin(p, x, c) = inner {
            if let Some(c) = self.k(c) {
                let c = c & low;
                match (p, o) {
                    (Shl, Shl) | (LShr, LShr) => return Some(if n + c > low { self.konst(ty, 0) } else { self.bin_k(o, x, n + c) }),
                    (AShr, AShr) => return Some(self.bin_k(AShr, x, (n + c).min(low))),
                    (AShr, LShr) if n == low => return Some(self.bin_k(LShr, x, low)),
                    (Rotl, Rotl) => return Some(self.bin_k(Rotl, x, (n + c) & low)),
                    (LShr, Shl) | (AShr, Shl) if n == c => return Some(self.bin_k(And, x, m << n & m)),
                    (Shl, LShr) if n == c => return Some(self.bin_k(And, x, m >> n)),
                    (Shl, AShr) if n == c && !ty.is_vector() => {
                        let f = self.known(x)?;
                        let lim = (m >> 1) as i64 >> n;
                        if f.smin >= -lim - 1 && f.smax <= lim {
                            return Some(x);
                        }
                        let to = match w as u64 - n {
                            8 => Type::I8,
                            16 => Type::I16,
                            32 => Type::I32,
                            _ => return None,
                        };
                        let t = self.cast(CastOp::Trunc, to, x);
                        return Some(self.cast(CastOp::Sext, ty, t));
                    }
                    (Shl, LShr) if self.single(a) => {
                        let s = if c > n { self.bin_k(Shl, x, c - n) } else { self.bin_k(LShr, x, n - c) };
                        return Some(self.bin_k(And, s, m >> n & (m << c & m) >> n));
                    }
                    (LShr, Shl) if self.single(a) => {
                        let s = if c > n { self.bin_k(LShr, x, c - n) } else { self.bin_k(Shl, x, n - c) };
                        return Some(self.bin_k(And, s, (m >> c) << n & m));
                    }
                    _ => {}
                }
                if matches!((p, o), (And | Or | Xor, Shl | LShr) | (Add, Shl)) && self.single(a) {
                    let s = self.bin(o, x, b);
                    let c = self.k_raw(a)?;
                    let c = fold::bin(o, ty, c, n)?;
                    return Some(self.bin_k(p, s, c));
                }
            }
        }
        None
    }
    fn k_raw(&self, v: Value) -> Option<u64> {
        match self.def(v) {
            Inst::Bin(_, _, c) => self.k(c),
            _ => None,
        }
    }

    fn divide(&mut self, o: BinOp, a: Value, b: Value, kb: Option<u64>, ty: Type) -> Option<Value> {
        use BinOp::*;
        let w = ty.scalar_bits();
        if w == 1 || ty.is_vector() {
            return None;
        }
        let (fa, fb) = (self.known(a)?, self.known(b)?);
        let signed = matches!(o, SDiv | SRem);
        let rem = matches!(o, URem | SRem);
        if signed && fa.nonnegative() && fb.nonnegative() {
            return Some(self.bin(if rem { URem } else { UDiv }, a, b));
        }
        if !signed && Fact::compare(Cc::Ult, &fa, &fb) == Some(true) {
            return Some(if rem { a } else { self.konst(ty, 0) });
        }
        if a == b {
            return Some(self.konst(ty, !rem as u64));
        }
        let Some(d) = kb else {
            if !signed {
                if let Inst::Bin(Shl, one, n) = self.def(b) {
                    if self.k(one) == Some(1) {
                        if !rem {
                            return Some(self.bin(LShr, a, n));
                        }
                        let m = self.bin_k(Add, b, mask(64));
                        return Some(self.bin(And, a, m));
                    }
                }
            }
            if self.late && w == 64 && !signed && fa.umax <= u32::MAX as u64 && fb.umax <= u32::MAX as u64 && fb.umin > 0 {
                let (x, y) = (self.cast(CastOp::Trunc, Type::I32, a), self.cast(CastOp::Trunc, Type::I32, b));
                let r = self.bin(o, x, y);
                return Some(self.cast(CastOp::Zext, ty, r));
            }
            return None;
        };
        if d == 0 {
            return None;
        }
        if d == 1 {
            return Some(if rem { self.konst(ty, 0) } else { a });
        }
        if !signed {
            if d.is_power_of_two() {
                return Some(if rem { self.bin_k(And, a, d - 1) } else { self.bin_k(LShr, a, d.trailing_zeros() as u64) });
            }
            if let (UDiv, Inst::Bin(UDiv, x, c)) = (o, self.def(a)) {
                if let Some(p) = self.k(c).and_then(|c| c.checked_mul(d)) {
                    return Some(if p > mask(w) { self.konst(ty, 0) } else { self.bin_k(UDiv, x, p) });
                }
            }
            if !self.late {
                return None;
            }
            let q = if d > fa.umax / 2 {
                let c = self.cmp(Cc::Uge, a, b);
                self.cast(CastOp::Zext, ty, c)
            } else {
                self.unsigned_quotient(a, d, &fa, ty)
            };
            return Some(if rem { self.remainder(a, q, d) } else { q });
        }
        let sd = sext(d, w);
        if sd == -1 {
            return Some(if rem { self.konst(ty, 0) } else { self.un(UnOp::Neg, a) });
        }
        let abs = sd.unsigned_abs() & mask(w);
        if rem && sd < 0 && abs != d {
            return Some(self.bin_k(SRem, a, abs));
        }
        if sd < 0 && abs == d {
            let c = self.cmp(Cc::Eq, a, b);
            let q = self.cast(CastOp::Zext, ty, c);
            return Some(if rem { self.remainder(a, q, d) } else { q });
        }
        if !self.late {
            return None;
        }
        let q = if abs.is_power_of_two() {
            let k = abs.trailing_zeros() as u64;
            let s = self.bin_k(AShr, a, w as u64 - 1);
            let bias = self.bin_k(LShr, s, w as u64 - k);
            let t = self.bin(Add, a, bias);
            if rem {
                let high = self.bin_k(And, t, !(abs - 1) & mask(w));
                return Some(self.bin(Sub, a, high));
            }
            self.bin_k(AShr, t, k)
        } else {
            self.signed_quotient(a, abs, ty)
        };
        let q = if sd < 0 { self.un(UnOp::Neg, q) } else { q };
        Some(if rem { self.remainder(a, q, d) } else { q })
    }

    fn remainder(&mut self, a: Value, q: Value, d: u64) -> Value {
        let p = self.bin_k(BinOp::Mul, q, d);
        self.bin(BinOp::Sub, a, p)
    }

    fn unsigned_quotient(&mut self, a: Value, d: u64, fact: &Fact, ty: Type) -> Value {
        use BinOp::*;
        let w = ty.scalar_bits();
        let n = 64 - fact.umax.leading_zeros();
        let l = 64 - (d - 1).leading_zeros();
        let (mut s, mut lo, mut hi) = (l, (1u128 << (n + l)) / d as u128, ((1u128 << (n + l)) + (1u128 << l)) / d as u128);
        while s > 0 && lo / 2 < hi / 2 {
            lo /= 2;
            hi /= 2;
            s -= 1;
        }
        let (m, bits) = (hi, n + s);
        if self.f.counts_in_words() && n <= 32 && 128 - m.leading_zeros() + n > 64 {
            let x = if w < 64 { self.cast(CastOp::Zext, Type::I64, a) } else { a };
            let shift = n + 63 - d.leading_zeros();
            let below = ((1u128 << shift) / d as u128) as u64;
            let p = self.bin_k(Mul, x, below);
            let next = self.bin_k(Add, p, below);
            let q = self.bin_k(LShr, next, shift as u64);
            return if w < 64 { self.cast(CastOp::Trunc, ty, q) } else { q };
        }
        if w < 64 {
            let x = self.cast(CastOp::Zext, Type::I64, a);
            let q = if 128 - m.leading_zeros() + n <= 64 {
                let p = self.bin_k(Mul, x, m as u64);
                self.bin_k(LShr, p, bits as u64)
            } else {
                self.bin_k(UMulHi, x, (m << (64 - bits)) as u64)
            };
            return self.cast(CastOp::Trunc, ty, q);
        }
        if m >> 64 == 0 {
            if 128 - m.leading_zeros() + n <= 64 {
                let p = self.bin_k(Mul, a, m as u64);
                return self.bin_k(LShr, p, bits as u64);
            }
            if bits >= 64 {
                let h = self.bin_k(UMulHi, a, m as u64);
                return self.bin_k(LShr, h, bits as u64 - 64);
            }
            if m << (64 - bits) >> 64 == 0 {
                return self.bin_k(UMulHi, a, (m << (64 - bits)) as u64);
            }
        }
        if d.is_multiple_of(2) {
            let z = d.trailing_zeros();
            let x = self.bin_k(LShr, a, z as u64);
            let shifted = self.fact(x);
            return self.unsigned_quotient(x, d >> z, &shifted, ty);
        }
        let h = self.bin_k(UMulHi, a, m as u64);
        let r = self.bin(Sub, a, h);
        let r = self.bin_k(LShr, r, 1);
        let r = self.bin(Add, r, h);
        self.bin_k(LShr, r, bits as u64 - 65)
    }

    fn signed_quotient(&mut self, a: Value, d: u64, ty: Type) -> Value {
        use BinOp::*;
        let w = ty.scalar_bits();
        let l = (64 - (d - 1).leading_zeros()).max(1);
        let m = ((1u128 << (w - 1 + l)) / d as u128) + 1;
        let post = l - 1;
        if w <= 32 {
            let x = self.cast(CastOp::Sext, Type::I64, a);
            let p = self.bin_k(Mul, x, m as u64);
            let h = self.bin_k(AShr, p, (w + post) as u64);
            let sign = self.bin_k(LShr, x, 63);
            let q = self.bin(Add, h, sign);
            return self.cast(CastOp::Trunc, ty, q);
        }
        let h = self.bin_k(SMulHi, a, m as u64);
        let h = if m >> 63 != 0 { self.bin(Add, h, a) } else { h };
        let h = self.bin_k(AShr, h, post as u64);
        let sign = self.bin_k(LShr, a, 63);
        self.bin(Add, h, sign)
    }

    fn unary(&mut self, o: UnOp, a: Value, ty: Type) -> Option<Value> {
        use UnOp::*;
        if o == MoveMask {
            if let Inst::Cmp(Cc::Slt, x, z) = self.def(a)
                && self.k(z) == Some(0)
            {
                return Some(self.build(Inst::Un(MoveMask, x), ty, None));
            }
            if let Inst::Cast(CastOp::Bitcast, to, x) = self.def(a)
                && self.f.ty(x).lanes() == to.lanes()
            {
                return Some(self.build(Inst::Un(MoveMask, x), ty, None));
            }
            let (t, c) = self.vector_constant(a)?;
            let bits = t.scalar_bits();
            let r = fold::lanes(t, &self.f.consts[c]).iter().enumerate().fold(0, |r, (k, l)| r | (l >> (bits - 1) & 1) << k);
            return Some(self.konst(ty, r));
        }
        if let Some((_, c)) = self.vector_constant(a) {
            let r: Option<Vec<u64>> = fold::lanes(ty, &self.f.consts[c]).iter().map(|x| fold::un(o, ty, *x)).collect();
            return Some(self.vconst(ty, fold::pack(ty, &r?)));
        }
        if let Some(r) = self.k(a).or_else(|| self.kf(a)).and_then(|x| fold::un(o, ty, x)) {
            return Some(self.konst(ty, r));
        }
        let inner = self.def(a);
        match (o, inner) {
            (Neg | Not | Bswap | Bitrev | FNeg, Inst::Un(p, x)) if p == o => Some(x),
            (Abs | FAbs, Inst::Un(p, _)) if p == o => Some(a),
            (Neg, _) if ty.scalar_bits() == 1 => Some(a),
            (Neg, Inst::Bin(BinOp::Sub, x, y)) => Some(self.bin(BinOp::Sub, y, x)),
            (Neg, Inst::Un(Not, x)) => Some(self.bin_k(BinOp::Add, x, 1)),
            (Neg, Inst::Bin(BinOp::Add, x, c)) if self.k(c).is_some() => {
                let c = self.k(c)?.wrapping_neg();
                let c = self.konst(ty, c);
                Some(self.bin(BinOp::Sub, c, x))
            }
            (Neg, Inst::Bin(BinOp::Mul, x, c)) if self.k(c).is_some() => {
                let c = self.k(c)?.wrapping_neg();
                Some(self.bin_k(BinOp::Mul, x, c))
            }
            (Neg, Inst::Cast(CastOp::Zext, _, x)) if self.f.ty(x) == Type::B1 => Some(self.cast(CastOp::Sext, ty, x)),
            (Neg, Inst::Cast(CastOp::Sext, _, x)) if self.f.ty(x) == Type::B1 => Some(self.cast(CastOp::Zext, ty, x)),
            (Not, Inst::Un(Neg, x)) => Some(self.bin_k(BinOp::Add, x, mask(64))),
            (Not, Inst::Cmp(cc, x, y)) => Some(self.cmp(cc.negate(), x, y)),
            (Not, Inst::Fcmp(cc, x, y)) => {
                let cc = match cc {
                    Fcc::Eq => Fcc::Ne,
                    Fcc::Ne => Fcc::Eq,
                    Fcc::Ord => Fcc::Uno,
                    Fcc::Uno => Fcc::Ord,
                    _ => return None,
                };
                Some(self.fcmp(cc, x, y))
            }
            (Not, Inst::Bin(BinOp::Add, x, c)) if self.k(c).is_some() => {
                let c = !self.k(c)?;
                let c = self.konst(ty, c);
                Some(self.bin(BinOp::Sub, c, x))
            }
            (Not, Inst::Bin(o, x, y)) if ty == Type::B1 && matches!(o, BinOp::And | BinOp::Or) && self.single(a) && self.negates_freely(x) && self.negates_freely(y) => {
                let (x, y) = (self.un(Not, x), self.un(Not, y));
                Some(self.bin(if o == BinOp::And { BinOp::Or } else { BinOp::And }, x, y))
            }
            (Abs, Inst::Un(Neg, x)) => Some(self.un(Abs, x)),
            (Abs, Inst::Cast(CastOp::Sext, _, x)) if self.f.ty(x).scalar_bits() >= 8 => {
                let x = self.un(Abs, x);
                Some(self.cast(CastOp::Zext, ty, x))
            }
            (Abs, _) if self.known(a).is_some_and(|f| f.nonnegative()) => Some(a),
            (Popcnt, Inst::Cast(CastOp::Zext, _, x)) if self.f.ty(x).scalar_bits() >= 8 => {
                let c = self.un(Popcnt, x);
                Some(self.cast(CastOp::Zext, ty, c))
            }
            (FAbs, Inst::Un(FNeg, x)) => Some(self.un(FAbs, x)),
            _ => None,
        }
    }
    fn negates_freely(&self, v: Value) -> bool {
        matches!(self.def(v), Inst::Cmp(..) | Inst::Un(UnOp::Not, _) | Inst::Fcmp(Fcc::Eq | Fcc::Ne | Fcc::Ord | Fcc::Uno, ..))
    }

    pub fn fcmp(&mut self, cc: Fcc, a: Value, b: Value) -> Value {
        let op = Inst::Fcmp(cc, a, b);
        let ty = self.f.result_types(&op).unwrap().as_slice()[0];
        self.build(op, ty, None)
    }

    fn casts(&mut self, o: CastOp, to: Type, a: Value) -> Option<Value> {
        use CastOp::*;
        let from = self.f.ty(a);
        if o == Bitcast {
            if from == to {
                return Some(a);
            }
            if let Inst::Cast(Bitcast, _, x) = self.def(a) {
                return Some(self.cast(Bitcast, to, x));
            }
            if let Inst::Extract(v, l) = self.def(a) && let Inst::Cast(Bitcast, _, x) = self.def(v) && self.f.ty(x).is_vector() && self.f.ty(x).scalar() == to {
                return Some(self.build(Inst::Extract(x, l), to, None));
            }
            if let Some((_, c)) = self.vector_constant(a) {
                let bytes = self.f.consts[c].clone();
                return Some(self.konst_bytes(to, &bytes));
            }
            if to.is_vector() {
                let bits = self.k(a).or_else(|| self.kf(a))?;
                let bytes = fold::pack(from, &[bits]);
                return Some(self.konst_bytes(to, &bytes));
            }
        }
        if let Some((_, c)) = self.vector_constant(a) {
            let r: Option<Vec<u64>> = fold::lanes(from, &self.f.consts[c]).iter().map(|x| fold::cast(o, from, to, *x)).collect();
            return Some(self.vconst(to, fold::pack(to, &r?)));
        }
        if let Some(r) = self.k(a).or_else(|| self.kf(a)).and_then(|x| fold::cast(o, from, to, x)) {
            return Some(self.konst(to, r));
        }
        let inner = self.def(a);
        match o {
            Exact => match inner {
                Inst::Cast(Zext, _, x) if self.f.ty(x) == to => Some(x),
                Inst::Cast(Zext, _, x) => Some(self.cast(Zext, to, x)),
                _ => None,
            },
            Zext => match inner {
                Inst::Cast(Exact, _, x) => Some(x),
                Inst::Bin(p @ (BinOp::LShr | BinOp::And), x, c) if self.k(c).is_some() && self.exact(x).is_some() => {
                    let (x, c) = (self.exact(x)?, self.k(c)?);
                    Some(self.bin_k(p, x, if p == BinOp::LShr { c & 31 } else { c }))
                }
                Inst::Cast(Zext, _, x) => Some(self.cast(Zext, to, x)),
                Inst::Cast(Trunc, _, x) => {
                    let xt = self.f.ty(x);
                    let low = mask(from.scalar_bits());
                    if xt.scalar_bits() < to.scalar_bits() {
                        let y = self.bin_k(BinOp::And, x, low);
                        return Some(self.cast(Zext, to, y));
                    }
                    let y = if xt == to { x } else { self.cast(Trunc, to, x) };
                    Some(self.bin_k(BinOp::And, y, low))
                }
                Inst::Bin(p @ (BinOp::Add | BinOp::Sub | BinOp::Mul), x, c) if Fact::tracks(from) && self.k(c).is_some() => {
                    let ck = match p {
                        BinOp::Add => CkOp::UAdd,
                        BinOp::Sub => CkOp::USub,
                        _ => CkOp::UMul,
                    };
                    self.distribute(o, to, p, ck, x, c)
                }
                Inst::Bin(BinOp::And, x, c) if from != Type::B1 && self.k(c).is_some() && self.single(a) && matches!(self.def(x), Inst::Cast(Trunc, _, _)) => {
                    let (y, c) = (self.cast(Zext, to, x), self.k(c)?);
                    Some(self.bin_k(BinOp::And, y, c))
                }
                _ => None,
            },
            Sext => {
                if from.scalar_bits() > 1 && self.known(a).is_some_and(|f| f.nonnegative()) {
                    return Some(self.cast(Zext, to, a));
                }
                match inner {
                    Inst::Cast(Sext, _, x) => Some(self.cast(Sext, to, x)),
                    Inst::Cast(Trunc, _, x) if self.f.ty(x) == to && Fact::tracks(to) => {
                        let (f, t) = (self.fact(x), Fact::top(from));
                        (from != Type::B1 && f.smin >= t.smin && f.smax <= t.smax).then_some(x)
                    }
                    Inst::Bin(p @ (BinOp::Add | BinOp::Mul), x, c) if Fact::tracks(from) && from != Type::B1 && self.k(c).is_some() => {
                        self.distribute(o, to, p, if p == BinOp::Add { CkOp::SAdd } else { CkOp::SMul }, x, c)
                    }
                    _ => None,
                }
            }
            Trunc if let Some(part) = self.part_of(a, 0, to, 8) => Some(part),
            Trunc => match inner {
                Inst::Cast(Exact, _, x) => Some(self.cast(Trunc, to, x)),
                Inst::Cast(p @ (Zext | Sext), _, x) => {
                    let (xb, tb) = (self.f.ty(x).scalar_bits(), to.scalar_bits());
                    Some(match xb.cmp(&tb) {
                        std::cmp::Ordering::Equal => x,
                        std::cmp::Ordering::Less => self.cast(p, to, x),
                        std::cmp::Ordering::Greater => self.cast(Trunc, to, x),
                    })
                }
                Inst::Cast(Trunc, _, x) => Some(self.cast(Trunc, to, x)),
                Inst::Bin(p, x, y) if matches!(p, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor) && to != Type::B1 && self.single(a) => {
                    let ext = |s: &Self, v| match s.def(v) {
                        Inst::Cast(Zext | Sext, _, x) => s.f.ty(x).scalar_bits() <= to.scalar_bits(),
                        _ => s.k(v).is_some(),
                    };
                    if !ext(self, x) || !ext(self, y) {
                        return None;
                    }
                    let (x, y) = (self.cast(Trunc, to, x), self.cast(Trunc, to, y));
                    Some(self.bin(p, x, y))
                }
                Inst::Bin(BinOp::Shl, x, n) if to.scalar_bits() >= 16 && self.single(a) && self.k(n).is_some_and(|n| n & (from.scalar_bits() as u64 - 1) < to.scalar_bits() as u64) => {
                    let (x, n) = (self.cast(Trunc, to, x), self.k(n)? & (from.scalar_bits() as u64 - 1));
                    Some(self.bin_k(BinOp::Shl, x, n))
                }
                Inst::Bin(BinOp::And, x, c) if self.k(c).is_some_and(|c| c & mask(to.scalar_bits()) == mask(to.scalar_bits())) => Some(self.cast(Trunc, to, x)),
                Inst::Bin(BinOp::Or, x, c) if self.k(c).is_some_and(|c| c & mask(to.scalar_bits()) == 0) => Some(self.cast(Trunc, to, x)),
                Inst::Select(c, x, y) if self.k(x).is_some() && self.k(y).is_some() && self.f.ty(c) == Type::B1 => {
                    let (x, y) = (self.cast(Trunc, to, x), self.cast(Trunc, to, y));
                    Some(self.select(c, x, y))
                }
                _ => None,
            },
            PtrToInt => match inner {
                Inst::Cast(IntToPtr, _, x) if from == Type::PTR => Some(x),
                Inst::Cast(IntToPtr, _, x) => {
                    let address = self.konst(Type::I64, mask(from.scalar_bits()));
                    Some(self.bin(BinOp::And, x, address))
                }
                Inst::Addr { base, index: Value::NONE, disp, .. } if from == Type::PTR => {
                    let x = match (self.k(base), self.def(base)) {
                        (Some(k), _) => self.konst(Type::I64, k),
                        (None, Inst::Cast(IntToPtr, _, x)) if self.single(a) => x,
                        _ => return None,
                    };
                    let k = self.konst(Type::I64, disp as i64 as u64);
                    Some(self.bin(BinOp::Add, x, k))
                }
                _ => None,
            },
            IntToPtr => match inner {
                Inst::Cast(PtrToInt, _, x) if self.points_inside(x, 0) => Some(x),
                Inst::Bin(BinOp::Add, x, y) => {
                    let k = i32::try_from(self.k(y)? as i64).ok()?;
                    let base = match self.def(x) {
                        Inst::Cast(PtrToInt, _, p) if self.points_inside(p, k as i64) => p,
                        Inst::Cast(PtrToInt, ..) => return None,
                        _ => self.cast(IntToPtr, to, x),
                    };
                    Some(self.build(Inst::Addr { base, index: Value::NONE, scale: 1, disp: k }, to, None))
                }
                _ => None,
            },
            SiToFp | UiToFp => {
                let f = self.known(a)?;
                if o == UiToFp && from != Type::B1 && (f.nonnegative() || from.scalar_bits() < 64) {
                    let x = match from.scalar_bits() {
                        64 => a,
                        32 => self.cast(Zext, Type::I64, a),
                        _ => self.cast(Zext, Type::I32, a),
                    };
                    return Some(self.cast(SiToFp, to, x));
                }
                match inner {
                    Inst::Cast(Sext, _, x) if o == SiToFp && self.f.ty(x) == Type::I32 => Some(self.cast(SiToFp, to, x)),
                    _ => None,
                }
            }
            FpTrunc => match inner {
                Inst::Cast(FpExt, _, x) => Some(x),
                _ => None,
            },
            FpToUi if to.scalar_bits() >= 32 && floats::span(&self.f, a).holds(true, to.scalar_bits()) && floats::span(&self.f, a).lo > -1.0 => Some(self.cast(FpToSi, to, a)),
            FpToSi | FpToUi => {
                let x = self.with_a_limit_for_nan(o == FpToSi, to, a)?;
                Some(self.cast(o, to, x))
            }
            FpExt | Bitcast => None,
        }
    }

    fn with_a_limit_for_nan(&mut self, signed: bool, to: Type, whole: Value) -> Option<Value> {
        use BinOp::*;
        const MOST_STEPS: usize = 8;
        let is_zero_from = |s: &Self, at: Value, k: Value| {
            let limit = floats::Span::exact(floats::of_bits(s.f.ty(k), s.kf(k).unwrap()));
            floats::within(&s.f, whole, floats::DEPTH, &|v, _| (v == at).then_some(limit)).whole(signed, to.scalar_bits()) == Some((0, 0))
        };
        let mut above: Vec<(Inst, Value)> = vec![];
        let mut at = whole;
        while above.len() < MOST_STEPS {
            let op = self.def(at);
            let next = match op {
                Inst::Bin(FMin | FMax, k, x) if self.kf(k).is_some() => {
                    if is_zero_from(self, at, k) && floats::span(&self.f, x).nan {
                        let Inst::Bin(o, ..) = op else { unreachable!() };
                        let mut now = self.bin(o, x, k);
                        for (op, from) in above.into_iter().rev() {
                            let next = |v: Value| if v == from { now } else { v };
                            now = match op {
                                Inst::Bin(o, x, y) => self.bin(o, next(x), next(y)),
                                Inst::Un(o, _) => self.un(o, now),
                                _ => unreachable!(),
                            };
                        }
                        return Some(now);
                    }
                    x
                }
                Inst::Bin(FAdd | FSub | FMul, x, k) if self.kf(k).is_some() => x,
                Inst::Bin(FAdd | FSub | FMul, k, x) if self.kf(k).is_some() => x,
                Inst::Un(UnOp::FNeg | UnOp::FAbs | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, x) => x,
                _ => return None,
            };
            above.push((op, next));
            at = next;
        }
        None
    }

    fn distribute(&mut self, o: CastOp, to: Type, p: BinOp, ck: CkOp, x: Value, c: Value) -> Option<Value> {
        let from = self.f.ty(x);
        if Fact::overflows(ck, from, &self.fact(x), &self.fact(c)) != Some(false) {
            return None;
        }
        let (x, c) = (self.cast(o, to, x), self.cast(o, to, c));
        Some(self.bin(p, x, c))
    }

    fn compare(&mut self, cc: Cc, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        let t = self.f.ty(a);
        let w = t.scalar_bits();
        let m = mask(w);
        if a == b {
            let r = matches!(cc, Cc::Eq | Cc::Sle | Cc::Sge | Cc::Ule | Cc::Uge);
            return Some(self.konst(ty, if r { mask(64) } else { 0 }));
        }
        if t.is_vector() {
            if cc == Cc::Slt && t == ty && self.f.holds_whole_lanes(a, 6) && self.vector_constant(b).is_some_and(|(_, c)| self.f.consts[c].iter().all(|x| *x == 0)) {
                return Some(a);
            }
            let ((_, x), (_, y)) = (self.vector_constant(a)?, self.vector_constant(b)?);
            let (x, y) = (fold::lanes(t, &self.f.consts[x]), fold::lanes(t, &self.f.consts[y]));
            let r: Vec<u64> = x.iter().zip(&y).map(|(x, y)| if fold::cmp(cc, t, *x, *y) { mask(ty.scalar_bits()) } else { 0 }).collect();
            return Some(self.vconst(ty, fold::pack(ty, &r)));
        }
        if t == Type::B1 {
            return match cc {
                Cc::Ne => Some(self.bin(Xor, a, b)),
                Cc::Eq => {
                    let x = self.bin(Xor, a, b);
                    Some(self.un(UnOp::Not, x))
                }
                _ => None,
            };
        }
        if !matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge) && (self.exact(a).is_some() || self.exact(b).is_some()) {
            let (a, b) = (self.whole(a), self.whole(b));
            return Some(self.cmp(cc, a, b));
        }
        let (fa, fb) = (self.fact(a), self.fact(b));
        if let Some(r) = Fact::compare(cc, &fa, &fb).or_else(|| self.known_relation(cc, a, b)) {
            return Some(self.konst(ty, r as u64));
        }
        if fa.nonnegative() && fb.nonnegative() {
            let u = match cc {
                Cc::Slt => Cc::Ult,
                Cc::Sle => Cc::Ule,
                Cc::Sgt => Cc::Ugt,
                Cc::Sge => Cc::Uge,
                _ => cc,
            };
            if u != cc {
                return Some(self.cmp(u, a, b));
            }
        }
        let equality = matches!(cc, Cc::Eq | Cc::Ne);
        if let Some(k) = self.k(b) {
            let s = sext(k, w);
            match cc {
                Cc::Sle if s < Fact::top(t).smax => return Some(self.cmp_k(Cc::Slt, a, k.wrapping_add(1))),
                Cc::Sge if s > Fact::top(t).smin => return Some(self.cmp_k(Cc::Sgt, a, k.wrapping_sub(1))),
                Cc::Ule if k < m => return Some(self.cmp_k(Cc::Ult, a, k + 1)),
                Cc::Uge if k > 0 => return Some(self.cmp_k(Cc::Ugt, a, k - 1)),
                Cc::Ult if k == fa.umin.wrapping_add(1) => return Some(self.cmp_k(Cc::Eq, a, fa.umin)),
                Cc::Ugt if k == fa.umin => return Some(self.cmp_k(Cc::Ne, a, k)),
                _ => {}
            }
            if !equality && let Some(turn) = self.turned(a) {
                let k = k ^ if turn.down { m } else { 0 } ^ if turn.other_sign { 1 << (w - 1) } else { 0 };
                return Some(self.cmp_k(turn.compares(cc), turn.of, k));
            }
            return self.compare_constant(cc, a, k, equality, t);
        }
        if !equality
            && let (Some(x), Some(y)) = (self.turned(a), self.turned(b))
            && (x.down, x.other_sign) == (y.down, y.other_sign)
        {
            return Some(self.cmp(x.compares(cc), x.of, y.of));
        }
        if let Some(is) = control::ordered_by_parts(self.f, cc, a, b) {
            return Some(self.konst(ty, is as u64));
        }
        match (self.def(a), self.def(b)) {
            (Inst::Cast(CastOp::Zext, _, x), Inst::Cast(CastOp::Zext, _, y)) if self.f.ty(x) == self.f.ty(y) => {
                let cc = match cc {
                    Cc::Slt => Cc::Ult,
                    Cc::Sle => Cc::Ule,
                    c => c,
                };
                Some(self.cmp(cc, x, y))
            }
            (Inst::Cast(CastOp::Sext, _, x), Inst::Cast(CastOp::Sext, _, y)) if self.f.ty(x) == self.f.ty(y) && self.f.ty(x) != Type::B1 => Some(self.cmp(cc, x, y)),
            (Inst::Bin(o @ (Add | Xor), x, p), Inst::Bin(o2, y, q)) if equality && o == o2 => {
                for (x, p, y, q) in [(x, p, y, q), (x, p, q, y), (p, x, y, q), (p, x, q, y)] {
                    if p == q {
                        return Some(self.cmp(cc, x, y));
                    }
                }
                None
            }
            (Inst::Bin(Add, x, y), _) if equality && (x == b || y == b) => Some(self.cmp_k(cc, if x == b { y } else { x }, 0)),
            (_, Inst::Bin(Add, x, y)) if equality && (x == a || y == a) => Some(self.cmp_k(cc, if x == a { y } else { x }, 0)),
            (Inst::Addr { base: x, index: Value::NONE, disp: d, .. }, _) if equality && x == b => Some(self.konst(ty, ((d == 0) == (cc == Cc::Eq)) as u64)),
            (_, Inst::Addr { base: x, index: Value::NONE, disp: d, .. }) if equality && x == a => Some(self.konst(ty, ((d == 0) == (cc == Cc::Eq)) as u64)),
            _ => None,
        }
    }
    fn turned(&self, v: Value) -> Option<Turned> {
        let w = self.f.ty(v).scalar_bits();
        match self.def(v) {
            Inst::Un(UnOp::Not, of) => Some(Turned { of, down: true, other_sign: false }),
            Inst::Bin(BinOp::Xor, of, c) => {
                let c = self.k(c)?;
                let down = c == mask(w - 1);
                (down || c == 1 << (w - 1)).then_some(Turned { of, down, other_sign: true })
            }
            _ => None,
        }
    }
    fn exact(&self, v: Value) -> Option<Value> {
        match self.def(v) {
            Inst::Cast(CastOp::Exact, _, x) => Some(x),
            _ => None,
        }
    }
    fn whole(&mut self, v: Value) -> Value {
        self.exact(v).unwrap_or_else(|| self.cast(CastOp::Zext, Type::I64, v))
    }
    fn cmp_k(&mut self, cc: Cc, a: Value, k: u64) -> Value {
        let k = self.konst(self.f.ty(a), k);
        self.cmp(cc, a, k)
    }
    fn compare_constant(&mut self, cc: Cc, a: Value, k: u64, equality: bool, t: Type) -> Option<Value> {
        use BinOp::*;
        let w = t.scalar_bits();
        let m = mask(w);
        let truth = |s: &mut Self, r: bool| Some(s.konst(Type::B1, r as u64));
        match self.def(a) {
            Inst::Un(UnOp::MoveMask, lanes) if equality => {
                let Inst::Cmp(each, x, y) = self.def(lanes) else { return None };
                let ty = self.f.ty(x);
                let all = match each {
                    Cc::Ne => 0,
                    Cc::Eq => mask(ty.lanes()),
                    _ => return None,
                };
                if k != all || !matches!(ty.bytes(), 4 | 8) || ty.scalar() == Type::B1 {
                    return None;
                }
                let whole = Type::int_of_bytes(ty.bytes());
                let (x, y) = (self.cast(CastOp::Bitcast, whole, x), self.cast(CastOp::Bitcast, whole, y));
                Some(self.cmp(cc, x, y))
            }
            Inst::Reduce(o @ (RedOp::Or | RedOp::And), x) if t != Type::B1 && self.single(a) => {
                let negative = match cc {
                    Cc::Slt if k == 0 => true,
                    Cc::Sgt if k == m => false,
                    Cc::Eq | Cc::Ne if (k == 0 || k == m) && self.f.holds_whole_lanes(x, 4) => (cc == Cc::Eq) == (k == m),
                    _ => return None,
                };
                let bits = if self.f.ty(x).lanes() > 32 { Type::I64 } else { Type::I32 };
                let full = if o == RedOp::Or { 0 } else { mask(self.f.ty(x).lanes()) };
                let set = self.build(Inst::Un(UnOp::MoveMask, x), bits, None);
                Some(self.cmp_k(if negative == (o == RedOp::And) { Cc::Eq } else { Cc::Ne }, set, full))
            }
            Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, x) => {
                let xt = self.f.ty(x);
                let xw = xt.scalar_bits();
                if xt == Type::B1 {
                    let set = if o == CastOp::Zext { 1 } else { m };
                    let (when1, when0) = (fold::cmp(cc, t, set, k), fold::cmp(cc, t, 0, k));
                    return match (when1, when0) {
                        (true, false) => Some(x),
                        (false, true) => Some(self.un(UnOp::Not, x)),
                        (r, _) => truth(self, r),
                    };
                }
                let back = if o == CastOp::Zext { k & mask(xw) } else { sext(k & mask(xw), xw) as u64 & m };
                if back != k {
                    return None;
                }
                let signed = matches!(cc, Cc::Slt | Cc::Sgt);
                if equality || signed == (o == CastOp::Sext) {
                    return Some(self.cmp_k(cc, x, k & mask(xw)));
                }
                None
            }
            Inst::Bin(Add, x, c) if self.k(c).is_some() => {
                let c = self.k(c)?;
                if equality {
                    if !self.single(a) {
                        return None;
                    }
                    return Some(self.cmp_k(cc, x, k.wrapping_sub(c) & m));
                }
                let (fx, fc) = (self.fact(x), Fact::constant(t, c));
                let (sc, sk) = (sext(c, w), sext(k, w));
                if matches!(cc, Cc::Slt | Cc::Sgt) && Fact::overflows(CkOp::SAdd, t, &fx, &fc) == Some(false) {
                    let n = sk as i128 - sc as i128;
                    let top = Fact::top(t);
                    if n >= top.smin as i128 && n <= top.smax as i128 {
                        return Some(self.cmp_k(cc, x, n as u64 & m));
                    }
                }
                if matches!(cc, Cc::Ult | Cc::Ugt) && Fact::overflows(CkOp::UAdd, t, &fx, &fc) == Some(false) && k >= c {
                    return Some(self.cmp_k(cc, x, k - c));
                }
                None
            }
            Inst::Bin(Sub, x, y) if equality => {
                if k == 0 {
                    return Some(self.cmp(cc, x, y));
                }
                let c = self.k(x)?;
                Some(self.cmp_k(cc, y, c.wrapping_sub(k) & m))
            }
            Inst::Bin(Xor, x, y) if equality => {
                if k == 0 {
                    return Some(self.cmp(cc, x, y));
                }
                let c = self.k(y)?;
                Some(self.cmp_k(cc, x, c ^ k))
            }
            Inst::Bin(And, _, c) if equality && k != 0 && k.is_power_of_two() && self.k(c) == Some(k) => Some(self.cmp_k(cc.negate(), a, 0)),
            Inst::Bin(And, x, c) if equality && k == 0 && self.k(c) == Some(1) => {
                let bit = self.cast(CastOp::Trunc, Type::B1, x);
                Some(if cc == Cc::Ne { bit } else { self.un(UnOp::Not, bit) })
            }
            Inst::Bin(Shl, x, n) if equality && self.k(n).is_some() && self.single(a) => {
                let n = self.k(n)? & (w as u64 - 1);
                if k & mask(n as u32) != 0 {
                    return truth(self, cc == Cc::Ne);
                }
                let y = self.bin_k(And, x, m >> n);
                Some(self.cmp_k(cc, y, k >> n))
            }
            Inst::Bin(Shl, x, n) if self.k(n).is_some() => {
                let (n, f, all) = (self.k(n)? & (w as u64 - 1), self.known(x)?, Fact::top(t));
                let (holds, k) = match cc {
                    Cc::Slt | Cc::Sgt => (f.smin >= all.smin >> n && f.smax <= all.smax >> n, sext(k, w) as i128),
                    _ => (f.umax <= m >> n, k as i128),
                };
                if !holds || cc == Cc::Ult && k == 0 || equality && k as u64 & mask(n as u32) != 0 {
                    return None;
                }
                let k = if matches!(cc, Cc::Slt | Cc::Ult) { ((k - 1) >> n) + 1 } else { k >> n };
                Some(self.cmp_k(cc, x, k as u64 & m))
            }
            Inst::Bin(LShr, x, n) if self.k(n).is_some() && self.single(a) => {
                let n = self.k(n)? & (w as u64 - 1);
                if k > m >> n {
                    return None;
                }
                match cc {
                    Cc::Eq | Cc::Ne if k == 0 => Some(self.cmp_k(if cc == Cc::Eq { Cc::Ult } else { Cc::Ugt }, x, if cc == Cc::Eq { 1 << n } else { mask(n as u32) })),
                    Cc::Ult => Some(self.cmp_k(cc, x, k << n)),
                    Cc::Ugt => Some(self.cmp_k(cc, x, k << n | mask(n as u32))),
                    _ => None,
                }
            }
            Inst::Bin(o @ (URem | SRem), x, d) if equality && k == 0 && self.single(a) => {
                let d = self.k(d)?;
                let abs = if o == SRem { sext(d, w).unsigned_abs() & m } else { d };
                if abs.is_power_of_two() {
                    let low = self.bin_k(And, x, abs - 1);
                    return Some(self.cmp_k(cc, low, 0));
                }
                if abs == 0 || o == SRem || !self.divided_once(x, d) {
                    return None;
                }
                let z = abs.trailing_zeros();
                let odd = abs >> z;
                let inverse = (0..6).fold(odd, |i, _| i.wrapping_mul(2u64.wrapping_sub(odd.wrapping_mul(i)))) & m;
                let p = self.bin_k(Mul, x, inverse);
                let p = if z > 0 { self.bin_k(Rotl, p, (w - z) as u64) } else { p };
                Some(self.cmp_k(if cc == Cc::Eq { Cc::Ule } else { Cc::Ugt }, p, m / abs))
            }
            Inst::Un(UnOp::Neg, x) if equality => Some(self.cmp_k(cc, x, k.wrapping_neg() & m)),
            Inst::Un(UnOp::Not, x) if equality => Some(self.cmp_k(cc, x, !k & m)),
            Inst::Un(UnOp::Popcnt, x) if k == 0 && equality => Some(self.cmp_k(cc, x, 0)),
            Inst::Un(UnOp::Bswap, x) if equality => {
                let k = fold::un(UnOp::Bswap, t, k)?;
                Some(self.cmp_k(cc, x, k))
            }
            Inst::Bin(Or, x, y) if equality && k == 0 && self.f.ty(x).is_int() => {
                if let (Inst::Cast(CastOp::Zext, _, p), Inst::Cast(CastOp::Zext, _, q)) = (self.def(x), self.def(y)) {
                    if self.f.ty(p) == Type::B1 && self.f.ty(q) == Type::B1 {
                        let r = self.bin(Or, p, q);
                        return Some(if cc == Cc::Ne { r } else { self.un(UnOp::Not, r) });
                    }
                }
                None
            }
            Inst::Select(c, x, y) if self.f.ty(c) == Type::B1 => {
                let (x, y) = match (self.k(x), self.k(y)) {
                    (Some(x), Some(y)) => (x, y),
                    (None, None) => return None,
                    _ if !self.single(a) => return None,
                    _ => {
                        let (x, y) = (self.cmp_k(cc, x, k), self.cmp_k(cc, y, k));
                        return Some(self.select(c, x, y));
                    }
                };
                match (fold::cmp(cc, t, x, k), fold::cmp(cc, t, y, k)) {
                    (true, false) => Some(c),
                    (false, true) => Some(self.un(UnOp::Not, c)),
                    (r, _) => truth(self, r),
                }
            }
            Inst::Cast(CastOp::PtrToInt, _, x) if equality && k == 0 => Some(self.cmp_k(cc, x, 0)),
            Inst::Cast(CastOp::IntToPtr, Type::PTR, x) if k != 0 => Some(self.cmp_k(cc, x, k)),
            _ => None,
        }
    }

    fn float_compare(&mut self, cc: Fcc, a: Value, b: Value, ty: Type) -> Option<Value> {
        let t = self.f.ty(a);
        if matches!(cc, Fcc::Gt | Fcc::Ge) {
            return Some(self.fcmp(if cc == Fcc::Gt { Fcc::Lt } else { Fcc::Le }, b, a));
        }
        if a == b && !t.is_vector() {
            match cc {
                Fcc::Eq | Fcc::Le => return Some(self.fcmp(Fcc::Ord, a, a)),
                Fcc::Ne => return Some(self.fcmp(Fcc::Uno, a, a)),
                Fcc::Lt => return Some(self.konst(ty, 0)),
                _ => {}
            }
        }
        if t.is_vector() {
            return None;
        }
        if cc == Fcc::Lt {
            for (chosen, other, is_first) in [(a, b, true), (b, a, false)] {
                if let Inst::Select(c, x, y) = self.def(chosen)
                    && y == other
                    && self.asks_less(c, if is_first { (x, other) } else { (other, x) })
                {
                    return Some(c);
                }
            }
        }
        let (x, y) = (self.kf(a)?, self.kf(b)?);
        Some(self.konst(ty, fold::fcmp(cc, t, x, y) as u64))
    }

    fn asks_less(&self, c: Value, pair: (Value, Value)) -> bool {
        match self.def(c) {
            Inst::Fcmp(Fcc::Lt, x, y) => (x, y) == pair,
            Inst::Bin(BinOp::And, x, y) => [x, y].iter().any(|v| self.asks_less(*v, pair)),
            _ => false,
        }
    }

    fn selects(&mut self, c: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        if a == b {
            return Some(a);
        }
        if let Inst::Un(UnOp::Not, x) = self.def(c) {
            return Some(self.select(x, b, a));
        }
        if self.f.ty(c) != Type::B1 {
            return match self.k(c) {
                Some(0) => Some(b),
                Some(k) if k == mask(self.f.ty(c).scalar_bits()) => Some(a),
                Some(_) => None,
                None => self.nearer_lanes(c, a, b, ty).or_else(|| self.changed_where(c, a, b, ty)).or_else(|| self.other_limit(c, a, b)),
            };
        }
        if let Some(t) = self.truth(c) {
            return Some(if t { a } else { b });
        }
        if let Inst::Select(d, x, _) = self.def(a) {
            if d == c {
                return Some(self.select(c, x, b));
            }
        }
        if let Inst::Select(d, _, y) = self.def(b) {
            if d == c {
                return Some(self.select(c, a, y));
            }
        }
        if let Some(v) = self.chosen_twice(c, a, b) {
            return Some(v);
        }
        let (ka, kb) = (self.k(a), self.k(b));
        if let Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, k) = self.def(c) {
            let (when_equal, otherwise) = if cc == Cc::Eq { (ka, b) } else { (kb, a) };
            let is_x = otherwise == x || matches!(self.def(otherwise), Inst::Cast(CastOp::PtrToInt | CastOp::IntToPtr, _, y) if y == x) || matches!(self.def(x), Inst::Cast(CastOp::PtrToInt | CastOp::IntToPtr, Type::I64 | Type::PTR, y) if y == otherwise);
            if is_x && when_equal.is_some() && when_equal == self.k(k) {
                return Some(otherwise);
            }
        }
        if ty == Type::B1 {
            return match (ka, kb) {
                (Some(1), _) => Some(self.bin(Or, c, b)),
                (_, Some(0)) => Some(self.bin(And, c, a)),
                (Some(0), _) => {
                    let n = self.un(UnOp::Not, c);
                    Some(self.bin(And, n, b))
                }
                (_, Some(1)) => {
                    let n = self.un(UnOp::Not, c);
                    Some(self.bin(Or, n, a))
                }
                _ if a == c => Some(self.bin(Or, c, b)),
                _ if b == c => Some(self.bin(And, c, a)),
                _ => None,
            };
        }
        if self.exact(a).is_some() && (kb.is_some() || self.exact(b).is_some()) || self.exact(b).is_some() && ka.is_some() {
            let (a, b) = (self.whole(a), self.whole(b));
            let v = self.select(c, a, b);
            return Some(self.cast(CastOp::Exact, ty, v));
        }
        if ty.is_int() && !ty.is_vector() {
            let m = mask(ty.scalar_bits());
            if let (Some(x), Some(y)) = (ka, kb) {
                let (d, neg) = (x.wrapping_sub(y) & m, y.wrapping_sub(x) & m);
                let cheap = |d: u64, base: u64| d.is_power_of_two() && (base == 0 || d <= 8) || d == m;
                if cheap(d, y) || cheap(neg, x) {
                    let (c, base, d) = if cheap(d, y) { (c, y, d) } else { (self.un(UnOp::Not, c), x, neg) };
                    let e = if d == m { self.cast(CastOp::Sext, ty, c) } else { self.cast(CastOp::Zext, ty, c) };
                    let e = if d == m { e } else { self.bin_k(Shl, e, d.trailing_zeros() as u64) };
                    return Some(self.bin_k(Add, e, base));
                }
            }
        }
        match self.def(c) {
            Inst::Cmp(cc, x, y) if self.f.ty(x) == ty && !ty.is_ptr() => self.select_compare(cc, x, y, a, b, ty),
            Inst::Cmp(cc, x, y) if ty.is_int() && !ty.is_vector() => {
                if let Some(v) = self.limited_first(cc, x, y, a, b, ty) {
                    return Some(v);
                }
                let widened = |v: Value| matches!(self.def(v), Inst::Cast(CastOp::Zext, _, p) if p == x);
                let first = widened(a);
                let other = if first { kb } else if widened(b) { ka } else { None }?;
                let small = self.f.ty(x);
                if other > mask(small.scalar_bits()) {
                    return None;
                }
                let other = self.konst(small, other);
                let (a, b) = if first { (x, other) } else { (other, x) };
                let v = self.select_compare(cc, x, y, a, b, small)?;
                Some(self.cast(CastOp::Zext, ty, v))
            }
            Inst::Fcmp(Fcc::Lt, x, y) if self.f.ty(x) == ty => {
                if (a, b) == (x, y) {
                    Some(self.bin(FMin, x, y))
                } else if (a, b) == (y, x) {
                    Some(self.bin(FMax, y, x))
                } else {
                    self.other_limit(c, a, b)
                }
            }
            _ => None,
        }
    }

    fn other_limit(&mut self, c: Value, a: Value, b: Value) -> Option<Value> {
        let number = |v: Value| self.kf(v).map(|k| floats::of_bits(self.f.ty(v), k));
        let op = floats::chosen_limit(&self.f, (c, a, b), number)?;
        Some(self.bin(op, a, b))
    }

    fn chosen_twice(&mut self, c: Value, a: Value, b: Value) -> Option<Value> {
        let Inst::Cmp(_, x, y) = self.def(c) else { return None };
        for (inner, outer, taken) in [(b, a, false), (a, b, true)] {
            let Inst::Select(d, p, q) = self.def(inner) else { continue };
            if p != outer && q != outer || !matches!(self.def(d), Inst::Cmp(_, z, w) if (z, w) == (x, y) || (w, z) == (x, y)) {
                continue;
            }
            let c = if taken { c } else { self.un(UnOp::Not, c) };
            let (d, other) = if q == outer { (d, p) } else { (self.un(UnOp::Not, d), q) };
            if let Some(both) = self.join_compares(c, d, true) {
                return Some(self.select(both, other, outer));
            }
        }
        None
    }

    fn changed_where(&mut self, c: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        if let Some(v) = self.distance(c, a, b, ty) {
            return Some(v);
        }
        if self.f.ty(c) != ty {
            return None;
        }
        for (changed, kept, keep) in [(a, b, And), (b, a, AndNot)] {
            let (o, by) = match self.def(changed) {
                Inst::Bin(o @ (Add | Or | Xor | Sub), x, by) if x == kept => (o, by),
                Inst::Bin(o @ (Add | Or | Xor), by, y) if y == kept => (o, by),
                _ => continue,
            };
            if self.single(changed) {
                let by = self.bin(keep, by, c);
                return Some(self.bin(o, kept, by));
            }
        }
        None
    }

    fn distance(&mut self, c: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        let Inst::Cmp(cc, x, y) = self.def(c) else { return None };
        if !ty.is_int() || ty.scalar_bits() > 32 || self.f.ty(x) != ty {
            return None;
        }
        let (Inst::Bin(Sub, p, q), Inst::Bin(Sub, r, s)) = (self.def(a), self.def(b)) else { return None };
        let larger_first = match cc {
            Cc::Sgt | Cc::Sge | Cc::Ugt | Cc::Uge => true,
            Cc::Slt | Cc::Sle | Cc::Ult | Cc::Ule => false,
            _ => return None,
        };
        let (large, small) = if larger_first { (x, y) } else { (y, x) };
        if (p, q, r, s) != (large, small, small, large) {
            return None;
        }
        let signed = matches!(cc, Cc::Sgt | Cc::Sge | Cc::Slt | Cc::Sle);
        let max = self.bin(if signed { SMax } else { UMax }, x, y);
        let min = self.bin(if signed { SMin } else { UMin }, x, y);
        Some(self.bin(Sub, max, min))
    }

    fn converted_between(&mut self, o: BinOp, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        let outer = self.k(b)?;
        let (whole, lo, hi) = match (o, self.def(a)) {
            (SMax, Inst::Bin(SMin, w, hi)) if self.single(a) => (w, outer, self.k(hi)?),
            (SMin, Inst::Bin(SMax, w, lo)) if self.single(a) => (w, self.k(lo)?, outer),
            _ => return None,
        };
        let Inst::Cast(CastOp::FpToSi, _, x) = self.def(whole) else { return None };
        let from = self.f.ty(x);
        let exact = if from.scalar() == Type::F32 { 1 << 24 } else { 1 << 53 };
        if !self.single(whole) || lo > hi || hi >= exact || hi >> (ty.scalar_bits() - 1) != 0 {
            return None;
        }
        let float = |k: u64| if from.scalar() == Type::F32 { (k as f32).to_bits() as u64 } else { (k as f64).to_bits() };
        let (lo, hi) = (self.konst(from, float(lo)), self.konst(from, float(hi)));
        let x = self.bin(FMax, x, lo);
        let x = self.bin(FMin, x, hi);
        Some(self.cast(CastOp::FpToSi, ty, x))
    }

    fn limited_first(&mut self, cc: Cc, x: Value, y: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        let wide = self.f.ty(x);
        if !wide.is_int() || wide.scalar_bits() <= ty.scalar_bits() || !matches!(cc, Cc::Slt | Cc::Sgt | Cc::Ult | Cc::Ugt) {
            return None;
        }
        let (k, m) = (self.k(y)?, mask(wide.scalar_bits()));
        let (first, limit, other) = match (self.k(a), self.k(b)) {
            (Some(l), None) => (true, l, b),
            (None, Some(l)) => (false, l, a),
            _ => return None,
        };
        let near = [k, k.wrapping_sub(1) & m, k.wrapping_add(1) & m].into_iter().find(|n| n & mask(ty.scalar_bits()) == limit)?;
        let whole = match self.def(other) {
            Inst::Cast(CastOp::Trunc, _, w) if w == x || matches!(self.def(w), Inst::Bin(BinOp::SMin | BinOp::SMax | BinOp::UMin | BinOp::UMax, z, _) if z == x) => w,
            _ if self.cast(CastOp::Trunc, ty, x) == other => x,
            _ => return None,
        };
        let near = self.konst(wide, near);
        let (a, b) = if first { (near, whole) } else { (whole, near) };
        let v = self.select_compare(cc, x, y, a, b, wide)?;
        Some(self.cast(CastOp::Trunc, ty, v))
    }

    fn nearer_lanes(&mut self, c: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        let Inst::Cmp(cc, x, y) = self.def(c) else { return None };
        if matches!(cc, Cc::Eq | Cc::Ne) || !ty.is_int() || self.f.ty(x) != ty {
            return None;
        }
        let (when_first, when_second) = nearer(cc);
        match (a, b) {
            _ if (a, b) == (x, y) => Some(self.bin(when_first, x, y)),
            _ if (a, b) == (y, x) => Some(self.bin(when_second, x, y)),
            _ => None,
        }
    }
    fn select_compare(&mut self, cc: Cc, x: Value, y: Value, a: Value, b: Value, ty: Type) -> Option<Value> {
        use BinOp::*;
        let m = mask(ty.scalar_bits());
        let over = match cc {
            Cc::Ugt | Cc::Uge if self.k(b) == Some(0) => Some((a, x, y)),
            Cc::Ult | Cc::Ule if self.k(b) == Some(0) => Some((a, y, x)),
            Cc::Ugt | Cc::Uge if self.k(a) == Some(0) => Some((b, y, x)),
            Cc::Ult | Cc::Ule if self.k(a) == Some(0) => Some((b, x, y)),
            _ => None,
        };
        if let Some((less, x, y)) = over
            && matches!(self.def(less), Inst::Bin(Sub, p, q) if (p, q) == (x, y))
        {
            return Some(self.bin(USubSat, x, y));
        }
        if matches!(cc, Cc::Eq | Cc::Ne) {
            let (equal, other) = if cc == Cc::Eq { (a, b) } else { (b, a) };
            if (equal, other) == (x, y) || (equal, other) == (y, x) {
                return Some(other);
            }
            if self.k(y) == Some(0) && self.k(equal) == Some(ty.scalar_bits() as u64) {
                if matches!(self.def(other), Inst::Un(UnOp::Ctz | UnOp::Clz, z) if z == x) {
                    return Some(other);
                }
            }
            return None;
        }
        let (when_first, when_second) = nearer(cc);
        if (a, b) == (x, y) {
            return Some(self.bin(when_first, x, y));
        }
        if (a, b) == (y, x) {
            return Some(self.bin(when_second, x, y));
        }
        if let Some(k) = self.k(y) {
            if matches!(cc, Cc::Slt | Cc::Sgt)
                && let (o, beyond, inner) = if cc == Cc::Slt { (SMax, SMin, Cc::Sge) } else { (SMin, SMax, Cc::Sle) }
                && let Inst::Bin(p, z, far) = self.def(b)
                && (p, z, self.k(a)) == (beyond, x, Some(k))
                && let Some(far) = self.k(far)
                && fold::cmp(inner, ty, far, k)
            {
                return Some(self.bin(o, b, a));
            }
            let near = match cc {
                Cc::Slt | Cc::Ult => k.wrapping_sub(1) & m,
                Cc::Sgt | Cc::Ugt => k.wrapping_add(1) & m,
                _ => return None,
            };
            if a == x && self.k(b) == Some(near) {
                return Some(self.bin(when_first, x, b));
            }
            if b == x && self.k(a) == Some(near) {
                return Some(self.bin(when_second, x, a));
            }
            let negated = |s: &Self, p: Value, q: Value| matches!(s.def(p), Inst::Un(UnOp::Neg, z) if z == q);
            let below_zero = cc == Cc::Slt && k <= 1;
            let above_zero = cc == Cc::Sgt && (k == 0 || k == m);
            if below_zero && b == x && negated(self, a, x) || above_zero && a == x && negated(self, b, x) {
                return Some(self.un(UnOp::Abs, x));
            }
        }
        None
    }

    fn addr(&mut self, base: Value, index: Value, scale: u32, disp: i32) -> Option<Value> {
        let make = |s: &mut Self, base, index: Value, scale, disp| {
            let scale = if index.is_none() { 1 } else { scale };
            {
                let ty = s.f.pointer();
                s.build(Inst::Addr { base, index, scale, disp }, ty, None)
            }
        };
        if index.is_none() {
            if disp == 0 {
                return Some(base);
            }
            if scale != 1 {
                return Some(make(self, base, index, 1, disp));
            }
        }
        match self.def(base) {
            Inst::Addr { base: b, index: Value::NONE, disp: d, .. } => {
                if let Some(d) = disp.checked_add(d) {
                    return Some(make(self, b, index, scale, d));
                }
            }
            Inst::Addr { base: b, index: i, scale: s, disp: d } if index.is_none() => {
                if let Some(d) = disp.checked_add(d) {
                    return Some(make(self, b, i, s, d));
                }
            }
            Inst::GlobalAddr(g, d) if index.is_none() || d != 0 => {
                if let Some(d) = disp.checked_add(d) {
                    let b = self.build(Inst::GlobalAddr(g, if index.is_none() { d } else { 0 }), self.f.pointer(), None);
                    return Some(if index.is_none() { b } else { make(self, b, index, scale, d) });
                }
            }
            Inst::SlotAddr(g, d) if index.is_none() || d != 0 => {
                if let Some(d) = disp.checked_add(d) {
                    let b = self.build(Inst::SlotAddr(g, if index.is_none() { d } else { 0 }), self.f.pointer(), None);
                    return Some(if index.is_none() { b } else { make(self, b, index, scale, d) });
                }
            }
            _ => {}
        }
        if index.is_none() {
            return None;
        }
        if let Some(k) = self.k(index) {
            let d = (k as i64).checked_mul(scale as i64)?.checked_add(disp as i64)?;
            return Some(make(self, base, Value::NONE, 1, i32::try_from(d).ok()?));
        }
        let displaced = |k: u64| i32::try_from((k as i64).checked_mul(scale as i64)?.checked_add(disp as i64)?).ok();
        match self.def(index) {
            Inst::Bin(BinOp::Add, x, y) => {
                if let Some(c) = self.k(y) {
                    return Some(make(self, base, x, scale, displaced(c)?));
                }
                self.single(index).then_some(())?;
                let (x, z, d) = [(x, y), (y, x)].into_iter().find_map(|(x, y)| match self.def(y) {
                    Inst::Bin(BinOp::Add, z, c) => Some((x, z, displaced(self.k(c)?)?)),
                    _ => None,
                })?;
                let sum = self.bin(BinOp::Add, x, z);
                Some(make(self, base, sum, scale, d))
            }
            Inst::Bin(BinOp::Or, x, c) => {
                let c = self.k(c)?;
                (self.fact(x).possible() & c == 0).then_some(())?;
                Some(make(self, base, x, scale, displaced(c)?))
            }
            Inst::Bin(BinOp::Shl, x, c) => {
                let s = (scale as u64).checked_mul(1u64.checked_shl(self.k(c)? as u32 & 63)?)?;
                Some(make(self, base, x, i32::try_from(s).ok()? as u32, disp))
            }
            Inst::Bin(BinOp::Mul, x, c) => {
                let s = (scale as u64).checked_mul(self.k(c)?)?;
                Some(make(self, base, x, i32::try_from(s).ok()? as u32, disp))
            }
            _ => None,
        }
    }

    pub fn address(&mut self, p: Value, off: i32) -> (Value, i32) {
        match self.def(p) {
            Inst::Addr { base, index, scale, disp } if disp != 0 => {
                if let Some(o) = off.checked_add(disp) {
                    let b = self.build(Inst::Addr { base, index, scale, disp: 0 }, self.f.pointer(), None);
                    return (b, o);
                }
            }
            Inst::GlobalAddr(g, d) if d != 0 => {
                if let Some(o) = off.checked_add(d) {
                    return (self.build(Inst::GlobalAddr(g, 0), self.f.pointer(), None), o);
                }
            }
            Inst::SlotAddr(s, d) if d != 0 => {
                if let Some(o) = off.checked_add(d) {
                    return (self.build(Inst::SlotAddr(s, 0), self.f.pointer(), None), o);
                }
            }
            _ => {}
        }
        (p, off)
    }

    fn extract(&mut self, a: Value, l: u8) -> Option<Value> {
        let ty = self.f.ty(a);
        match self.def(a) {
            Inst::Splat(_, x) => Some(x),
            Inst::Vconst(_, c) => {
                let bits = fold::lane(ty, &self.f.consts[c], l as usize);
                Some(self.konst(ty.scalar(), bits))
            }
            Inst::Insert(v, x, m) => {
                if m == l {
                    return Some(x);
                }
                Some(self.build(Inst::Extract(v, l), ty.scalar(), None))
            }
            Inst::Shuffle(x, y, c) => {
                let k = self.f.consts[c][l as usize] as u32;
                let n = self.f.ty(x).lanes();
                let (v, k) = if k < n { (x, k) } else { (y, k - n) };
                Some(self.build(Inst::Extract(v, k as u8), ty.scalar(), None))
            }
            _ => None,
        }
    }

    fn shuffle(&mut self, a: Value, b: Value, c: ConstId, ty: Type) -> Option<Value> {
        let idx = self.f.consts[c].clone();
        let src = self.f.ty(a);
        let n = src.lanes() as usize;
        if ty == src && idx.iter().enumerate().all(|(k, i)| *i as usize == k) {
            return Some(a);
        }
        if ty == src && idx.iter().enumerate().all(|(k, i)| *i as usize == k + n) {
            return Some(b);
        }
        if let Some(whole) = self.put_together(a, b, &idx, ty) {
            return Some(whole);
        }
        if let (Some((_, x)), Some((_, y))) = (self.vector_constant(a), self.vector_constant(b)) {
            let (x, y) = (fold::lanes(src, &self.f.consts[x]), fold::lanes(src, &self.f.consts[y]));
            let r: Vec<u64> = idx.iter().map(|i| if (*i as usize) < n { x[*i as usize] } else { y[*i as usize - n] }).collect();
            return Some(self.vconst(ty, fold::pack(ty, &r)));
        }
        if let Inst::Splat(_, x) = self.def(a) {
            if a == b || idx.iter().all(|i| (*i as usize) < n) {
                return Some(self.build(Inst::Splat(ty, x), ty, None));
            }
        }
        self.composed(a, b, &idx, ty)
    }

    fn put_together(&self, a: Value, b: Value, places: &[u8], ty: Type) -> Option<Value> {
        let lanes = self.f.ty(a).lanes() as u8;
        let mut from = None;
        for (k, &place) in places.iter().enumerate() {
            let mut at = if place < lanes { (a, place) } else { (b, place - lanes) };
            for _ in 0..SHUFFLES {
                if self.f.ty(at.0) == ty && at.1 as usize == k && from.is_none_or(|v| v == at.0) {
                    break;
                }
                let Inst::Shuffle(a, b, c) = self.def(at.0) else { break };
                let (from, n) = (self.f.consts[c][at.1 as usize], self.f.ty(a).lanes() as u8);
                at = if from < n { (a, from) } else { (b, from - n) };
            }
            if self.f.ty(at.0) != ty || at.1 as usize != k || from.is_some_and(|v| v != at.0) {
                return None;
            }
            from = Some(at.0);
        }
        from
    }

    fn composed(&mut self, a: Value, b: Value, places: &[u8], ty: Type) -> Option<Value> {
        let whole = |s: &Self, v: Value| matches!(s.def(v), Inst::Shuffle(x, ..) if s.f.ty(x) == ty);
        if self.f.ty(a) != ty || !whole(self, a) && !whole(self, b) {
            return None;
        }
        let lanes = ty.lanes() as u8;
        let traced: Vec<(Value, u8)> = places
            .iter()
            .map(|&k| {
                let mut at = if k < lanes { (a, k) } else { (b, k - lanes) };
                for _ in 0..SHUFFLES {
                    at = self.origin(at.0, at.1);
                }
                at
            })
            .collect();
        let from = traced[0].0;
        let block = (16 / ty.scalar_bytes()) as u8;
        let near = ty.scalar_bytes() >= 4 || traced.iter().enumerate().all(|(k, t)| t.1 / block == k as u8 / block);
        let sources: Vec<Value> = if a == b { vec![a] } else { vec![a, b] };
        if !near || traced.iter().any(|t| t.0 != from) || sources == [from] {
            return None;
        }
        Some(self.shuffled(from, from, traced.iter().map(|t| t.1).collect(), ty))
    }

    fn reduce(&mut self, o: RedOp, a: Value, ty: Type) -> Option<Value> {
        let b = match o {
            RedOp::Add => BinOp::Add,
            RedOp::Mul => BinOp::Mul,
            RedOp::And => BinOp::And,
            RedOp::Or => BinOp::Or,
            RedOp::Xor => BinOp::Xor,
            RedOp::SMin => BinOp::SMin,
            RedOp::SMax => BinOp::SMax,
            RedOp::UMin => BinOp::UMin,
            RedOp::UMax => BinOp::UMax,
            RedOp::FAdd | RedOp::FMin | RedOp::FMax => return None,
        };
        if let Some((t, c)) = self.vector_constant(a) {
            let l = fold::lanes(t, &self.f.consts[c]);
            let r = l[1..].iter().try_fold(l[0], |x, y| fold::bin(b, t, x, *y))?;
            return Some(self.konst(ty, r));
        }
        if let Inst::Splat(t, x) = self.def(a) {
            return match b {
                BinOp::Add => Some(self.bin_k(BinOp::Mul, x, t.lanes() as u64)),
                BinOp::Xor => Some(self.konst(ty, 0)),
                BinOp::Mul => None,
                _ => Some(x),
            };
        }
        None
    }
}

fn nearer(cc: Cc) -> (BinOp, BinOp) {
    use BinOp::*;
    match cc {
        Cc::Slt | Cc::Sle => (SMin, SMax),
        Cc::Sgt | Cc::Sge => (SMax, SMin),
        Cc::Ult | Cc::Ule => (UMin, UMax),
        _ => (UMax, UMin),
    }
}

fn interval(cc: Cc, k: u64, ty: Type) -> Option<(u64, u64)> {
    let m = mask(ty.scalar_bits());
    let min = Fact::top(ty).smin as u64 & m;
    let max = m >> 1;
    Some(match cc {
        Cc::Eq => (k, 0),
        Cc::Ne => (k.wrapping_add(1) & m, m - 1),
        Cc::Ult if k > 0 => (0, k - 1),
        Cc::Ule => (0, k),
        Cc::Ugt if k < m => (k + 1, m - k - 1),
        Cc::Uge => (k, m - k),
        Cc::Slt if k != min => (min, k.wrapping_sub(1).wrapping_sub(min) & m),
        Cc::Sle => (min, k.wrapping_sub(min) & m),
        Cc::Sgt if k != max => (k.wrapping_add(1) & m, max.wrapping_sub(k).wrapping_sub(1) & m),
        Cc::Sge => (k, max.wrapping_sub(k) & m),
        _ => return None,
    })
}

fn intersect((s1, l1): (u64, u64), (s2, l2): (u64, u64), m: u64) -> Option<(u64, u64)> {
    let inside = |x: u64, s: u64, l: u64| x.wrapping_sub(s) & m <= l;
    let (e1, e2) = (s1.wrapping_add(l1) & m, s2.wrapping_add(l2) & m);
    let start = match (inside(s2, s1, l1), inside(s1, s2, l2)) {
        (true, false) => s2,
        (false, true) => s1,
        (true, true) if s1 == s2 => s1,
        _ => return None,
    };
    let end = match (inside(e2, s1, l1), inside(e1, s2, l2)) {
        (true, false) => e2,
        (false, true) => e1,
        (true, true) if e1 == e2 => e1,
        _ => return None,
    };
    let len = end.wrapping_sub(start) & m;
    (len <= l1.min(l2)).then_some((start, len))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn circular_interval_intersection_is_exact() {
        for s1 in 0..16u64 {
            for l1 in 0..15 {
                for s2 in 0..16u64 {
                    for l2 in 0..15 {
                        if let Some((s, l)) = intersect((s1, l1), (s2, l2), 15) {
                            for x in 0..16u64 {
                                let has = |s: u64, l: u64| x.wrapping_sub(s) & 15 <= l;
                                assert_eq!(has(s, l), has(s1, l1) && has(s2, l2), "{s1} {l1} {s2} {l2} -> {s} {l} at {x}");
                            }
                        }
                    }
                }
            }
        }
    }
}
