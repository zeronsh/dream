use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use crate::sem;
use dream_ir::build::Builder;
use dream_ir::*;

const ARGS: usize = 12;
const RESULTS: i32 = 128;
const REGION: usize = 1024;
const REGIONS: usize = 3;
const FIRST_REGION: usize = 512;
const LOG: i32 = 384;
const MOST_TRIPS: usize = 150;
const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const FLOATS: [Type; 2] = [Type::F32, Type::F64];

#[derive(Clone, Copy)]
struct Known {
    value: Value,
    ty: Type,
    bits: u64,
}

struct Edges<'a> {
    r: Rng,
    b: Builder<'a>,
    regions: [Value; REGIONS],
    log: Value,
    tys: [Type; REGIONS],
    known: Vec<Known>,
    vals: Vec<(Type, Value)>,
    helpers: Vec<(FuncId, usize)>,
}

fn extreme_float(r: &mut Rng, ty: Type) -> u64 {
    const V: [f64; 16] = [0.0, -0.0, 0.0, -0.0, 1.0, -1.0, 0.5, -1.5, 2.5, f64::INFINITY, f64::NEG_INFINITY, f64::NAN, 2147483648.0, -9223372036854775808.0, 18446744073709551616.0, 1e-320];
    let v = r.pick(&V);
    if ty == Type::F32 { (v as f32).to_bits() as u64 } else { v.to_bits() }
}

pub fn extreme(r: &mut Rng, ty: Type) -> u64 {
    if ty.is_float() {
        return extreme_float(r, ty);
    }
    let bits = ty.scalar_bits();
    let near = r.below(5) as u64;
    let away = if r.chance(50) { near } else { near.wrapping_neg() };
    let base = match r.below(5) {
        0 | 1 => 0,
        2 => 1u64 << (bits - 1),
        3 => sem::mask(bits) >> (bits / 2),
        _ => r.next(),
    };
    base.wrapping_add(away) & sem::mask(bits)
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6564_6765);
    let size = FIRST_REGION + REGION * REGIONS;
    let mut mem = vec![0u8; size];
    let mut m = Module::default();
    let helpers: Vec<(FuncId, usize)> = (0..2).map(|k| helper(&mut m, &mut r, k)).collect();

    let arg_tys: Vec<Type> = (0..ARGS).map(|k| if k < 8 { INTS[k % 4] } else { FLOATS[k % 2] }).collect();
    let args: Vec<u64> = arg_tys.iter().map(|t| extreme(&mut r, *t)).collect();
    for (k, a) in args.iter().enumerate() {
        mem[k * 8..k * 8 + 8].copy_from_slice(&a.to_le_bytes());
    }
    let region_tys: [Type; REGIONS] = std::array::from_fn(|_| if r.chance(40) { r.pick(&FLOATS) } else { r.pick(&INTS) });
    for (k, ty) in region_tys.iter().enumerate() {
        for c in mem[FIRST_REGION + k * REGION..][..REGION].chunks_mut(ty.bytes() as usize) {
            let v = extreme(&mut r, *ty).to_le_bytes();
            let n = c.len();
            c.copy_from_slice(&v[..n]);
        }
    }

    let mut params = vec![];
    for _ in 0..=REGIONS {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL | if r.chance(60) { Param::NOALIAS } else { 0 };
        params.push(p);
    }
    params.extend(arg_tys.iter().map(|t| Param::new(*t)));
    let mut f = Function { sig: Sig { params, rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let b = Builder::start(&mut f);
    let known = (0..ARGS).filter(|k| !arg_tys[*k].is_float()).map(|k| Known { value: b.param(REGIONS + 1 + k), ty: arg_tys[k], bits: args[k] }).collect();
    let vals = (0..ARGS).map(|k| (arg_tys[k], b.param(REGIONS + 1 + k))).collect();
    let mut g = Edges { r: Rng::new(seed), regions: std::array::from_fn(|k| b.param(k)), log: b.param(REGIONS), tys: region_tys, known, vals, helpers, b };
    let rets = g.body();
    f.sig.rets = rets.clone();
    let attrs = FuncAttrs { inline: if r.chance(70) { Inline::Never } else { Inline::Auto }, ..FuncAttrs::default() };
    let edge = m.declare("edge", f.sig.clone(), attrs);
    f.attrs = attrs;
    m.define(edge, f);

    let mut p = Param::new(Type::PTR);
    p.flags = Param::NONNULL;
    p.deref = size as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let base = b.param(0);
    let mut passed: Vec<Value> = (0..REGIONS).map(|k| b.addr(base, Value::NONE, 1, (FIRST_REGION + k * REGION) as i32)).collect();
    passed.push(b.addr(base, Value::NONE, 1, LOG));
    for (k, t) in arg_tys.iter().enumerate() {
        passed.push(b.load(*t, base, k as i32 * 8));
    }
    let out = b.call(Callee::Func(edge), &rets, &passed);
    for (k, v) in out.into_iter().enumerate() {
        b.store(v, base, RESULTS + k as i32 * 8);
    }
    b.ret(&[]);
    let attrs = FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() };
    let entry = m.declare("main", f.sig.clone(), attrs);
    f.attrs = attrs;
    m.define(entry, f);
    Case { module: m, entry, mem }
}

fn helper(m: &mut Module, r: &mut Rng, k: usize) -> (FuncId, usize) {
    let ty = r.pick(&INTS);
    let mut to = Param::new(Type::PTR);
    to.flags = Param::NONNULL | Param::NOALIAS;
    let mut from = Param::new(Type::PTR);
    from.flags = Param::NONNULL | Param::READONLY | if r.chance(50) { Param::NOALIAS } else { 0 };
    if r.chance(50) {
        to.deref = ty.bytes();
        from.deref = ty.bytes();
    }
    let mut f = Function { sig: Sig { params: vec![to, from], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    f.attrs.inline = r.pick(&[Inline::Always, Inline::Auto]);
    let mut b = Builder::start(&mut f);
    let (to, from) = (b.param(0), b.param(1));
    let old = b.load(ty, from, 0);
    let c = b.iconst(ty, r.range(1, 5) as i64);
    let op = r.pick(&[BinOp::Add, BinOp::Xor, BinOp::Mul]);
    let new = b.bin(op, old, c);
    if r.chance(40) {
        let mine = b.load(ty, to, 0);
        let sum = b.bin(BinOp::Add, new, mine);
        b.store(sum, to, 0);
    } else {
        b.store(new, to, 0);
        if r.chance(40) {
            let again = b.load(ty, from, 0);
            let last = b.bin(BinOp::Sub, new, again);
            b.store(last, to, 0);
        }
    }
    b.ret(&[]);
    let id = m.declare(format!("step{k}"), f.sig.clone(), f.attrs);
    m.define(id, f);
    (id, ty.bytes() as usize)
}

#[derive(Clone, Copy)]
enum Shape {
    Id,
    With(BinOp, u64),
    From(u64),
}

impl Edges<'_> {
    fn body(&mut self) -> Vec<Type> {
        let mut out = vec![];
        for _ in 0..self.r.range(1, 3) {
            match self.r.below(8) {
                0..=3 => self.counted(),
                4 => self.dependent(),
                5 => self.guarded(),
                _ => self.straight(),
            }
            out.extend(self.vals.last().copied());
        }
        for _ in 0..4 {
            let v = self.r.pick(&self.vals);
            out.push(v);
        }
        out.truncate(8);
        let vals: Vec<Value> = out.iter().map(|x| x.1).collect();
        self.b.ret(&vals);
        out.into_iter().map(|x| x.0).collect()
    }
    fn constant(&mut self, ty: Type) -> Value {
        let bits = extreme(&mut self.r, ty);
        self.literal(ty, bits)
    }
    fn literal(&mut self, ty: Type, bits: u64) -> Value {
        if ty.is_float() { self.b.ins(Inst::Fconst(ty, bits)) } else { self.b.iconst(ty, sem::sx(bits, ty.scalar_bits())) }
    }
    fn val(&mut self, ty: Type) -> Value {
        let have: Vec<Value> = self.vals.iter().rev().filter(|v| v.0 == ty).map(|v| v.1).take(8).collect();
        if have.is_empty() || self.r.chance(30) { self.constant(ty) } else { self.r.pick(&have) }
    }
    fn exact(&mut self, ty: Type) -> Known {
        let have: Vec<Known> = self.known.iter().copied().filter(|k| k.ty == ty).collect();
        if !have.is_empty() && self.r.chance(60) {
            let k = self.r.pick(&have);
            if self.r.chance(50) {
                return k;
            }
            let c = extreme(&mut self.r, ty);
            let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::And, BinOp::Xor, BinOp::UMin, BinOp::SMax]);
            let c_value = self.literal(ty, c);
            let value = self.b.bin(op, k.value, c_value);
            return Known { value, ty, bits: sem::bin(op, ty, k.bits, c).unwrap() };
        }
        let bits = extreme(&mut self.r, ty);
        Known { value: self.literal(ty, bits), ty, bits }
    }
    fn bool(&mut self, ty: Type) -> Value {
        let (a, b) = (self.val(ty), self.val(ty));
        if ty.is_float() {
            let cc = self.r.pick(Fcc::ALL);
            self.b.ins(Inst::Fcmp(cc, a, b))
        } else {
            let cc = self.r.pick(Cc::ALL);
            self.b.cmp(cc, a, b)
        }
    }
    fn any_ty(&mut self) -> Type {
        let k = self.r.below(REGIONS);
        if self.r.chance(60) { self.tys[k] } else if self.r.chance(35) { self.r.pick(&FLOATS) } else { self.r.pick(&INTS) }
    }
    fn push(&mut self, v: Value) {
        let ty = self.b.f.ty(v);
        if ty != Type::B1 {
            self.vals.push((ty, v));
        }
    }
    fn compute(&mut self) {
        let ty = self.any_ty();
        let v = if ty.is_float() { self.float(ty) } else { self.int(ty) };
        self.push(v);
    }
    fn float(&mut self, ty: Type) -> Value {
        let (a, b) = (self.val(ty), self.val(ty));
        match self.r.below(10) {
            0..=2 => {
                let cc = self.r.pick(&[Fcc::Lt, Fcc::Le, Fcc::Gt, Fcc::Ge, Fcc::Eq, Fcc::Ne]);
                let c = self.b.ins(Inst::Fcmp(cc, a, b));
                let zero = self.literal(ty, 0);
                let neg = self.b.un(UnOp::FNeg, a);
                let (x, y) = self.r.pick(&[(a, b), (b, a), (a, neg), (neg, a), (a, zero), (zero, a)]);
                self.b.ins(Inst::Select(c, x, y))
            }
            3 => {
                let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FSqrt, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound]);
                self.b.un(op, a)
            }
            4 => {
                let from = self.r.pick(&INTS);
                let x = self.val(from);
                let op = self.r.pick(&[CastOp::SiToFp, CastOp::UiToFp]);
                self.b.cast(op, ty, x)
            }
            5 => {
                let c = self.val(ty);
                self.b.ins(Inst::Fma(a, b, c))
            }
            _ => {
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FDiv, BinOp::FMin, BinOp::FMax]);
                self.b.bin(op, a, b)
            }
        }
    }
    fn int(&mut self, ty: Type) -> Value {
        let (a, b) = (self.val(ty), self.val(ty));
        match self.r.below(12) {
            0 => {
                let c = self.bool(ty);
                self.b.ins(Inst::Select(c, a, b))
            }
            1 => {
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap, UnOp::Bitrev]);
                self.b.un(op, a)
            }
            2 => {
                let from = self.r.pick(&FLOATS);
                let x = self.val(from);
                let op = self.r.pick(&[CastOp::FpToSi, CastOp::FpToUi]);
                self.b.cast(op, ty, x)
            }
            3 | 4 => {
                let from = self.r.pick(&INTS);
                let x = self.val(from);
                self.resize(x, ty)
            }
            5 => {
                let cond = self.any_ty();
                let c = self.bool(cond);
                let op = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
                self.b.cast(op, ty, c)
            }
            6 => {
                let d = match extreme(&mut self.r, ty) {
                    0 => 3,
                    d if d == sem::mask(ty.scalar_bits()) => 1 << (ty.scalar_bits() - 1),
                    d => d,
                };
                let d = self.literal(ty, d);
                let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                self.b.bin(op, a, d)
            }
            _ => {
                let ops: Vec<BinOp> = BinOp::ALL.iter().copied().filter(|o| !o.is_float() && !o.is_div()).collect();
                let op = self.r.pick(&ops);
                self.b.bin(op, a, b)
            }
        }
    }
    fn resize(&mut self, v: Value, to: Type) -> Value {
        let from = self.b.f.ty(v);
        match from.scalar_bits().cmp(&to.scalar_bits()) {
            std::cmp::Ordering::Equal => v,
            std::cmp::Ordering::Greater => self.b.cast(CastOp::Trunc, to, v),
            std::cmp::Ordering::Less => {
                let op = self.r.pick(&[CastOp::Zext, CastOp::Sext]);
                self.b.cast(op, to, v)
            }
        }
    }
    fn straight(&mut self) {
        for _ in 0..self.r.range(2, 10) {
            self.compute();
        }
    }
    fn say(&mut self, v: Value) {
        let mem = Mem::natural(self.b.f.ty(v)).with(Mem::VOLATILE);
        self.b.emit(Inst::Store(v, self.log, 0, mem));
    }
    fn guarded(&mut self) {
        let ty = self.r.pick(&INTS);
        let result = self.any_ty();
        let join = self.b.block();
        let joined = self.b.f.add_param(join, result);
        let mark = self.vals.len();
        for _ in 0..self.r.range(1, 4) {
            let c = self.bool(ty);
            let next = self.b.block();
            let v = self.val(result);
            if self.r.chance(50) { self.b.br(c, next, &[], join, &[v]) } else { self.b.br(c, join, &[v], next, &[]) }
            self.b.switch_to(next);
            for _ in 0..self.r.below(3) {
                self.compute();
            }
            if self.r.chance(30) {
                let (a, b) = (self.val(ty), self.val(ty));
                let op = self.r.pick(CkOp::ALL);
                let (v, over) = self.b.ins2(Inst::Ovf(op, a, b));
                self.push(v);
                let other = self.b.block();
                let w = self.val(result);
                self.b.br(over, join, &[w], other, &[]);
                self.b.switch_to(other);
            }
        }
        let v = self.val(result);
        self.b.jump(join, &[v]);
        self.b.switch_to(join);
        self.vals.truncate(mark);
        self.push(joined);
    }

    fn dependent(&mut self) {
        let (id, width) = self.r.pick(&self.helpers);
        let without_nans: Vec<Value> = (0..REGIONS).filter(|k| !self.tys[*k].is_float()).map(|k| self.regions[k]).collect();
        if without_nans.is_empty() {
            return self.straight();
        }
        let region = self.r.pick(&without_nans);
        let trips = self.r.range(2, 40) as i64;
        let outer = self.b.i64(if self.r.chance(40) { 2 } else { 1 });
        let (zero, one, n) = (self.b.i64(0), self.b.i64(1), self.b.i64(trips));
        let (around, head, after, done) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        self.b.jump(around, &[zero]);
        self.b.switch_to(around);
        let j = self.b.f.add_param(around, Type::I64);
        self.b.jump(head, &[zero]);
        self.b.switch_to(head);
        let i = self.b.f.add_param(head, Type::I64);
        let w = width as i32;
        let gap = self.r.pick(&[1, 1, 2, 3, 4, 8]);
        let (a, b) = if self.r.chance(50) { (gap, 0) } else { (0, gap) };
        for (to, from) in [(a, b), (a + 1, b + 1)].into_iter().take(self.r.range(1, 2)) {
            let to = self.b.addr(region, i, width as u32, to * w);
            let from = self.b.addr(region, i, width as u32, from * w);
            self.b.call(Callee::Func(id), &[], &[to, from]);
        }
        let next = self.b.bin(BinOp::Add, i, one);
        let more = self.b.cmp(Cc::Ult, next, n);
        self.b.br(more, head, &[next], after, &[]);
        self.b.switch_to(after);
        let next = self.b.bin(BinOp::Add, j, one);
        let more = self.b.cmp(Cc::Ult, next, outer);
        self.b.br(more, around, &[next], done, &[]);
        self.b.switch_to(done);
    }

    fn trips(&self, ty: Type, start: u64, step: u64, cc: Cc, bound: u64, rotated: bool) -> Option<Vec<u64>> {
        let bits = ty.scalar_bits();
        let mut seen = vec![];
        let mut i = start;
        loop {
            if !rotated && !sem::cmp(cc, bits, i, bound) {
                return Some(seen);
            }
            if seen.len() == MOST_TRIPS {
                return None;
            }
            seen.push(i);
            i = i.wrapping_add(step) & sem::mask(bits);
            if rotated && !sem::cmp(cc, bits, i, bound) {
                return Some(seen);
            }
        }
    }
    fn shape(&mut self, ty: Type) -> Shape {
        match self.r.below(6) {
            0 | 1 => Shape::Id,
            2 => Shape::From(extreme(&mut self.r, ty)),
            _ => {
                let op = self.r.pick(&[BinOp::Add, BinOp::Add, BinOp::Sub, BinOp::Xor, BinOp::Mul, BinOp::And, BinOp::Shl, BinOp::LShr, BinOp::AShr]);
                Shape::With(op, extreme(&mut self.r, ty))
            }
        }
    }
    fn index(&mut self, ty: Type, i: Value, seen: &[u64], width: u32) -> (Value, i64, i64) {
        let bits = ty.scalar_bits();
        loop {
            let shape = self.shape(ty);
            let signed = self.r.chance(50);
            let at = |i: u64| {
                let v = match shape {
                    Shape::Id => i,
                    Shape::With(op, c) => sem::bin(op, ty, i, c).unwrap(),
                    Shape::From(c) => c.wrapping_sub(i) & sem::mask(bits),
                };
                if signed { sem::sx(v, bits) } else { v as i64 }
            };
            let (lo, hi) = seen.iter().fold((i64::MAX, i64::MIN), |(lo, hi), i| (lo.min(at(*i)), hi.max(at(*i))));
            let room = (REGION as u32 / width) as i128 - 8;
            if seen.is_empty() || hi as i128 - lo as i128 >= room {
                if !matches!(shape, Shape::Id) && self.r.chance(90) {
                    continue;
                }
                let wide = self.resize(i, Type::I64);
                let mask = self.b.i64(63);
                return (self.b.bin(BinOp::And, wide, mask), 0, 63);
            }
            let v = match shape {
                Shape::Id => i,
                Shape::With(op, c) => {
                    let c = self.literal(ty, c);
                    self.b.bin(op, i, c)
                }
                Shape::From(c) => {
                    let c = self.literal(ty, c);
                    self.b.bin(BinOp::Sub, c, i)
                }
            };
            let v = if ty == Type::I64 { v } else { self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, v) };
            return (v, lo, hi);
        }
    }
    fn place(&mut self, ty: Type, i: Value, seen: &[u64], region: usize) -> (Value, i32) {
        let width = self.tys[region].bytes();
        let (index, lo, hi) = self.index(ty, i, seen, width);
        let slack = REGION as i64 / width as i64 - (hi - lo) - 1;
        let first = self.r.below(slack.min(8) as usize + 1) as i64;
        let back = (first as i128 - lo as i128) * width as i128;
        let base = self.regions[region];
        match i32::try_from(back) {
            Ok(disp) if self.r.chance(50) => (self.b.addr(base, index, width, disp), 0),
            Ok(disp) => (self.b.addr(base, index, width, 0), disp),
            Err(_) => {
                let back = self.b.i64(back as i64);
                let base = self.b.addr(base, back, 1, 0);
                (self.b.addr(base, index, width, 0), 0)
            }
        }
    }
    fn counted(&mut self) {
        let ty = self.r.pick(&INTS);
        let rotated = self.r.chance(50);
        let (start, step, cc, bound, seen) = loop {
            let mark = self.b.f.blocks[self.b.cur].insts.len();
            let (start, bound) = (self.exact(ty), self.exact(ty));
            let step = self.r.pick(&[1i64, 1, 1, -1, -1, 2, 3, -2, 5, 64, 127]) as u64 & sem::mask(ty.scalar_bits());
            let cc = self.r.pick(Cc::ALL);
            match self.trips(ty, start.bits, step, cc, bound.bits, rotated) {
                Some(seen) if seen.len() > 1 || self.r.chance(4) => break (start, step, cc, bound, seen),
                _ => self.b.f.blocks[self.b.cur].insts.truncate(mark),
            }
        };
        let accs: Vec<Type> = (0..self.r.range(1, 3)).map(|_| self.any_ty()).collect();
        let (head, exit) = (self.b.block(), self.b.block());
        let mut init = vec![start.value];
        for t in &accs {
            let v = self.val(*t);
            init.push(v);
        }
        self.b.jump(head, &init);
        self.b.switch_to(head);
        let i = self.b.f.add_param(head, ty);
        let carried: Vec<Value> = accs.iter().map(|t| self.b.f.add_param(head, *t)).collect();
        let last = self.b.f.add_param(exit, ty);
        let results: Vec<Value> = accs.iter().map(|t| self.b.f.add_param(exit, *t)).collect();
        let now = [&[i][..], &carried].concat();
        let mark = self.vals.len();
        if !rotated {
            let c = self.b.cmp(cc, i, bound.value);
            let body = self.b.block();
            self.b.br(c, body, &[], exit, &now);
            self.b.switch_to(body);
        }
        self.push(i);
        for v in &carried {
            if self.r.chance(30) {
                self.push(*v);
            }
        }
        for _ in 0..self.r.range(1, 6) {
            let k = self.r.below(REGIONS);
            match self.r.below(9) {
                0..=2 => {
                    let (p, off) = self.place(ty, i, &seen, k);
                    let v = self.b.load(self.tys[k], p, off);
                    self.push(v);
                }
                3 | 4 => {
                    let (p, off) = self.place(ty, i, &seen, k);
                    let v = self.val(self.tys[k]);
                    self.b.store(v, p, off);
                }
                5 if !seen.is_empty() && self.r.chance(50) => {
                    let limit = self.r.pick(&seen);
                    let limit = self.literal(ty, limit);
                    let cc = self.r.pick(&[Cc::Ne, Cc::Ult, Cc::Sle, Cc::Uge]);
                    let c = self.b.cmp(cc, i, limit);
                    let code = self.r.pick(&[TrapCode::Bounds, TrapCode::Assert, TrapCode::Cast]);
                    self.b.emit(Inst::Check(c, code));
                }
                6 if self.r.chance(50) => {
                    let v = self.val(ty);
                    self.say(v);
                }
                7 if self.r.chance(60) => {
                    let t = self.any_ty();
                    let c = self.bool(t);
                    let next = self.b.block();
                    self.b.br(c, exit, &now, next, &[]);
                    self.b.switch_to(next);
                }
                _ => self.compute(),
            }
        }
        let step = self.literal(ty, step);
        let next = if self.r.chance(12) { self.b.ins(Inst::Ck(self.r.pick(&[CkOp::SAdd, CkOp::UAdd]), i, step)) } else { self.b.bin(BinOp::Add, i, step) };
        let mut nexts = vec![next];
        for (v, t) in carried.iter().zip(&accs) {
            let v = self.accumulate(*v, *t);
            nexts.push(v);
        }
        if rotated {
            let c = self.b.cmp(cc, next, bound.value);
            self.b.br(c, head, &nexts, exit, &nexts);
        } else {
            self.b.jump(head, &nexts);
        }
        self.b.switch_to(exit);
        self.vals.truncate(mark);
        self.push(last);
        results.into_iter().for_each(|v| self.push(v));
    }
    fn accumulate(&mut self, acc: Value, ty: Type) -> Value {
        let x = self.val(ty);
        if ty.is_float() {
            if self.r.chance(35) {
                let cc = self.r.pick(&[Fcc::Lt, Fcc::Gt, Fcc::Le, Fcc::Ge]);
                let (a, b) = if self.r.chance(50) { (x, acc) } else { (acc, x) };
                let c = self.b.ins(Inst::Fcmp(cc, a, b));
                return if self.r.chance(50) { self.b.ins(Inst::Select(c, x, acc)) } else { self.b.ins(Inst::Select(c, acc, x)) };
            }
            let op = self.r.pick(&[BinOp::FAdd, BinOp::FMin, BinOp::FMax, BinOp::FMul]);
            return if self.r.chance(50) { self.b.bin(op, acc, x) } else { self.b.bin(op, x, acc) };
        }
        let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Xor, BinOp::Mul, BinOp::SMin, BinOp::UMax, BinOp::And, BinOp::Or, BinOp::SAddSat]);
        self.b.bin(op, acc, x)
    }
}
