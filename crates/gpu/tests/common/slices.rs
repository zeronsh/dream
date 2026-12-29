use super::{plain, strict};
use dream_base::Span;
use dream_gpu::{Access, Code, Count, Input, Interface, Ready, Stage, Target, Tongue, Vulkan, joined, ready_with};
use dream_interp::rng::Rng;
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::*;

const ROOM: usize = 4;
const VALUES: usize = 4;
const FUEL: u64 = 60_000;
const FEW: [usize; 29] = [53, 53, 53, 54, 54, 11, 12, 13, 14, 14, 15, 16, 19, 22, 24, 25, 32, 38, 39, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52];
const WORDS: [Type; 3] = [Type::I32, Type::I64, Type::F32];

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Use {
    Own,
    Read,
    Adds,
    Part,
}

#[derive(Clone, Debug)]
pub struct Slice {
    pub how: Use,
    pub size: u32,
    pub fields: Vec<(Type, u32)>,
    pub len: u32,
    pub bytes: Vec<u8>,
}

#[derive(Clone)]
pub struct Kernel {
    pub module: Module,
    pub entry: FuncId,
    pub slices: Vec<Slice>,
    pub given: Vec<u8>,
    pub count: u32,
    pub group: u32,
    pub turns: bool,
}

struct Make<'a> {
    r: Rng,
    b: Builder<'a>,
    slices: Vec<Slice>,
    at: Vec<Value>,
    lens: Vec<Value>,
    vals: Vec<(Type, Value)>,
    vars: Vec<(Type, Value)>,
    homes: Vec<(Value, u32, bool)>,
    given: i32,
    outs: Vec<Block>,
    left: i32,
    depth: u32,
    spans: u32,
    turns: u32,
    counts: Vec<Value>,
    few: bool,
}

pub fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x51ce_5000);
    let few = r.chance(50);
    let group = r.pick(&[1, 2, 3, 4, 8]);
    let count = match r.below(6) {
        0 => 1,
        1 => group,
        2 => group + 1,
        _ => r.range(1, 14) as u32,
    };
    let mut slices = vec![];
    for k in 0..if few { 2 } else { r.range(2, 5) } {
        let how = if k == 0 { Use::Own } else if few { Use::Read } else { r.pick(&[Use::Own, Use::Read, Use::Read, Use::Read, Use::Read, Use::Adds, Use::Part]) };
        let kinds = [Type::I32, Type::I32, Type::I32, Type::I32, Type::F32, Type::I8, Type::I16, Type::I64];
        let fields: Vec<(Type, u32)> = match r.below(4) {
            _ if how == Use::Adds => vec![(Type::I32, 0)],
            1 if r.chance(40) => {
                let ty = r.pick(&[Type::I32, Type::F32]);
                (0..r.range(2, 5) as u32).map(|k| (ty, k * 4)).collect()
            }
            0 => {
                let mut at = 0;
                (0..r.range(2, 5))
                    .map(|_| {
                        let ty = r.pick(&kinds);
                        at = u32::next_multiple_of(at, ty.bytes());
                        at += ty.bytes();
                        (ty, at - ty.bytes())
                    })
                    .collect()
            }
            _ => vec![(r.pick(&kinds), 0)],
        };
        let fields = if few { vec![(Type::I32, 0)] } else { fields };
        let most = fields.iter().map(|f| f.0.bytes()).max().unwrap();
        let size = fields.last().map(|f| f.0.bytes() + f.1).unwrap().next_multiple_of(most);
        let len = match how {
            Use::Read if few && r.chance(80) => r.below(8) as u32,
            Use::Own => count,
            Use::Part => count * r.range(0, 4) as u32 + if r.chance(30) { r.below(3) as u32 } else { 0 },
            _ => match r.below(8) {
                0 => 0,
                1 => r.range(1, 3) as u32,
                2 => count,
                3 => 1 << r.range(0, 5),
                _ => r.range(1, 20) as u32,
            },
        };
        let mut bytes = vec![0; (len * size) as usize];
        let small = r.chance(80);
        for one in bytes.chunks_mut(size as usize) {
            for (ty, at) in &fields {
                let v = match *ty {
                    Type::F32 if small => ((r.below(64) as f32 - 16.0) * 0.5).to_bits() as u64,
                    Type::F32 => r.float_bits(true),
                    _ if small => r.below(20) as u64,
                    t => r.int(t.scalar_bits()),
                };
                one[*at as usize..][..ty.bytes() as usize].copy_from_slice(&v.to_le_bytes()[..ty.bytes() as usize]);
            }
        }
        slices.push(Slice { how, size, fields, len, bytes });
    }
    let mut given = vec![count];
    given.extend(slices.iter().map(|s| s.len));
    given.extend((0..VALUES).map(|k| match (k, r.below(6)) {
        (3, _) => (r.below(9) as f32 - 2.0).to_bits(),
        _ if few => {
            let near = r.below(9) as u32;
            r.pick(&[near, near, near.wrapping_neg(), slices[1].len.wrapping_add(near).wrapping_sub(4), (1 << 31) - 4 + near, near << 28, r.clone().int(32) as u32])
        }
        (_, 0) => r.int(32) as u32,
        (_, 1) => slices[r.below(slices.len())].len,
        (_, 2) => (r.below(9) as u32).wrapping_neg(),
        _ => r.below(12) as u32,
    }));
    given.extend([0; ROOM]);
    let given: Vec<u8> = given.iter().flat_map(|w| w.to_le_bytes()).collect();
    let pointer = Param { flags: Param::NOALIAS | Param::NONNULL, ..Param::new(Type::PTR) };
    let mut params = vec![Param::new(Type::I32), Param { deref: given.len() as u32, ..pointer }];
    params.extend(slices.iter().map(|s| Param { align_log2: s.size.trailing_zeros().min(2) as u8, ..pointer }));
    let sig = Sig { params, ..Sig::default() };
    let mut f = Function { sig: sig.clone(), ..Function::default() };
    let mut m = Module::default();
    let id = m.declare("shader", sig, FuncAttrs::default());
    let b = Builder::start(&mut f);
    let left = if few { r.range(1, 5) } else { r.range(3, 22) } as i32;
    let mut x = Make { r, b, slices: slices.clone(), at: vec![], lens: vec![], vals: vec![], vars: vec![], homes: vec![], given: 0, outs: vec![], counts: vec![], few, left, depth: 0, spans: 0, turns: 0 };
    x.start();
    while x.left > 0 {
        x.step();
    }
    x.finish();
    let turns = x.turns > 0;
    m.define(id, f);
    Kernel { module: m, entry: id, slices, given, count, group, turns }
}

impl Make<'_> {
    fn start(&mut self) {
        let (index, given) = (self.b.param(0), self.b.param(1));
        let count = self.b.load(Type::I32, given, 0);
        let (go, no) = (self.b.block(), self.b.block());
        let is_in = self.b.cmp(Cc::Ult, index, count);
        self.b.br(is_in, go, &[], no, &[]);
        self.b.switch_to(no);
        self.b.ret(&[]);
        self.b.switch_to(go);
        self.vals.push((Type::I32, index));
        for k in 0..self.slices.len() {
            let len = self.b.load(Type::I32, given, 4 + k as i32 * 4);
            let len = self.b.cast(CastOp::Zext, Type::I64, len);
            let mut p = self.b.param(2 + k);
            let mut own = len;
            let wide = self.b.cast(CastOp::Zext, Type::I64, index);
            match self.slices[k].how {
                Use::Own => {
                    p = self.b.addr(p, wide, self.slices[k].size, 0);
                    own = self.b.i64(1);
                }
                Use::Part => {
                    let count = self.b.load(Type::I32, given, 0);
                    let count = self.b.cast(CastOp::Zext, Type::I64, count);
                    let each = self.b.bin(BinOp::UDiv, len, count);
                    let from = self.b.bin(BinOp::Mul, wide, each);
                    p = self.b.addr(p, from, self.slices[k].size, 0);
                    own = each;
                }
                _ => {}
            }
            self.at.push(p);
            self.lens.push(own);
            self.vals.push((Type::I64, own));
        }
        for k in 0..VALUES {
            let ty = if k == 3 { Type::F32 } else { Type::I32 };
            let v = self.b.load(ty, given, 4 + (self.slices.len() + k) as i32 * 4);
            self.vals.push((ty, v));
        }
        for _ in 0..self.r.range(1, 4) {
            let ty = self.r.pick(&WORDS);
            let s = self.b.slot(8, 8);
            let p = self.b.ins(Inst::SlotAddr(s, 0));
            let v = self.known(ty);
            self.b.store(v, p, 0);
            self.vars.push((ty, p));
        }
        if self.r.chance(35) {
            let n = self.r.range(2, 9) as u32;
            let s = self.b.slot(n * 4, 4);
            let p = self.b.ins(Inst::SlotAddr(s, 0));
            for k in 0..n {
                let v = self.known(Type::I32);
                self.b.store(v, p, k as i32 * 4);
            }
            self.homes.push((p, n, true));
        }
        self.given = 4 + (self.slices.len() + VALUES) as i32 * 4;
        if self.r.chance(35) {
            let n = self.r.range(1, self.given as usize / 4) as u32;
            let from = self.r.below(self.given as usize / 4 + 1 - n as usize) as i32 * 4;
            let from = self.b.addr(given, Value::NONE, 1, from);
            let p = self.copied(from, n * 4);
            let changes = self.r.chance(40);
            self.homes.push((p, n, changes));
        }
    }
    fn copied(&mut self, from: Value, size: u32) -> Value {
        let s = self.b.slot(size, 8);
        let p = self.b.ins(Inst::SlotAddr(s, 0));
        let n = self.b.i64(size as i64);
        self.b.emit(Inst::MemCopy(p, from, n, 0));
        p
    }
    fn finish(&mut self) {
        for k in 0..self.slices.len() {
            if self.slices[k].how == Use::Own {
                let (ty, at) = self.r.pick(&self.slices[k].fields.clone());
                let v = self.of(ty);
                self.b.store(v, self.at[k], at as i32);
            }
        }
        self.b.ret(&[]);
    }
    fn known(&mut self, ty: Type) -> Value {
        match ty {
            Type::F32 => {
                let k = self.r.below(9) as f32 * 0.5 - 1.0;
                self.b.f32(k)
            }
            ty => {
                let k = if self.r.chance(75) { self.r.below(9) as i64 - if self.r.chance(30) { 6 } else { 0 } } else { self.r.int(ty.scalar_bits()) as i64 };
                self.b.iconst(ty, k << (64 - ty.scalar_bits()) >> (64 - ty.scalar_bits()))
            }
        }
    }
    fn of(&mut self, ty: Type) -> Value {
        let all: Vec<Value> = self.vals.iter().filter(|v| v.0 == ty).map(|v| v.1).collect();
        let vars: Vec<Value> = self.vars.iter().filter(|v| v.0 == ty).map(|v| v.1).collect();
        match self.r.below(12) {
            0..=2 if !vars.is_empty() => {
                let p = self.r.pick(&vars);
                self.b.load(ty, p, 0)
            }
            3..=4 => self.known(ty),
            5..=6 if ty.is_int() => {
                let other = if ty == Type::I32 { self.r.pick(&[Type::I64, Type::I8, Type::I16]) } else { Type::I32 };
                self.turned(other, ty)
            }
            _ if !all.is_empty() => {
                let late = all.len().min(4);
                if self.r.chance(50) { all[all.len() - 1 - self.r.below(late)] } else { self.r.pick(&all) }
            }
            _ if ty == Type::F32 || !ty.is_int() => self.known(ty),
            _ => self.turned(Type::I32, ty),
        }
    }
    fn turned(&mut self, from: Type, to: Type) -> Value {
        if from == to || !self.vals.iter().any(|v| v.0 == from) {
            return self.known(to);
        }
        let all: Vec<Value> = self.vals.iter().filter(|v| v.0 == from).map(|v| v.1).collect();
        let v = self.r.pick(&all);
        let op = if from.scalar_bits() > to.scalar_bits() { CastOp::Trunc } else { self.r.pick(&[CastOp::Zext, CastOp::Zext, CastOp::Sext]) };
        let v = self.b.cast(op, to, v);
        self.keep(to, v);
        v
    }
    fn traps(&mut self, op: Inst) {
        self.spans += 1;
        let i = self.b.emit(op);
        self.b.f.spans[i] = Span::new(self.spans, self.spans + 1);
    }
    fn traps_with(&mut self, op: Inst) -> Value {
        self.spans += 1;
        let v = self.b.ins(op);
        let Def::Inst(i, _) = self.b.f.values[v].def else { unreachable!() };
        self.b.f.spans[i] = Span::new(self.spans, self.spans + 1);
        v
    }
    fn condition(&mut self) -> Value {
        const ALL: [Cc; 10] = [Cc::Eq, Cc::Ne, Cc::Slt, Cc::Sle, Cc::Sgt, Cc::Sge, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Uge];
        match self.r.below(12) {
            0 => {
                let (x, y) = (self.of(Type::F32), self.of(Type::F32));
                let cc = self.r.pick(&[Fcc::Lt, Fcc::Le, Fcc::Eq, Fcc::Ne]);
                self.b.ins(Inst::Fcmp(cc, x, y))
            }
            1 => {
                let (x, y) = (self.condition(), self.condition());
                let op = self.r.pick(&[BinOp::And, BinOp::Or]);
                self.b.bin(op, x, y)
            }
            2..=3 => {
                let (x, k) = (self.of(Type::I32), self.r.pick(&[1, 3, 7, 15]));
                let k = self.b.iconst(Type::I32, k);
                let x = self.b.bin(BinOp::And, x, k);
                let y = self.of(Type::I32);
                let x = self.b.bin(BinOp::Sub, x, y);
                let y = self.of(Type::I32);
                let widen = [CastOp::Zext, CastOp::Sext];
                let (one, other) = (self.r.pick(&widen), self.r.pick(&widen));
                let (a, b) = (self.b.cast(one, Type::I64, x), self.b.cast(other, Type::I64, y));
                let again = self.r.pick(&widen);
                let again = self.b.cast(again, Type::I64, x);
                [a, b, again].into_iter().for_each(|v| self.keep(Type::I64, v));
                let cc = self.r.pick(&ALL);
                self.b.cmp(cc, a, b)
            }
            k => {
                let ty = if k < 7 { Type::I64 } else { Type::I32 };
                let (x, y) = (self.of(ty), self.of(ty));
                let cc = self.r.pick(&ALL);
                self.b.cmp(cc, x, y)
            }
        }
    }
    fn index(&mut self, below: Value) -> Value {
        match self.r.below(12) {
            10..=11 => self.of(Type::I64),
            0..=1 => {
                let k = self.r.below(5) as i64;
                self.b.i64(k)
            }
            2..=3 => {
                let v = self.of(Type::I32);
                let v = self.b.cast(CastOp::Zext, Type::I64, v);
                let k = self.r.below(4) as i64 - 1;
                let k = self.b.i64(k);
                self.b.bin(BinOp::Add, v, k)
            }
            4 => {
                let v = self.of(Type::I32);
                let k = self.r.pick(&[1, 3, 7]);
                let k = self.b.iconst(Type::I32, k);
                let v = self.b.bin(BinOp::And, v, k);
                self.b.cast(CastOp::Zext, Type::I64, v)
            }
            5 => {
                let (v, one) = (self.of(Type::I64), self.b.i64(1));
                let most = self.b.bin(BinOp::USubSat, below, one);
                self.b.bin(BinOp::UMin, v, most)
            }
            6 if self.r.chance(50) => {
                let (v, one) = (self.of(Type::I64), self.b.i64(1));
                let least = self.b.bin(BinOp::UMax, below, one);
                self.b.bin(BinOp::URem, v, least)
            }
            _ => {
                let v = self.of(Type::I32);
                self.b.cast(CastOp::Zext, Type::I64, v)
            }
        }
    }
    fn place(&mut self, k: usize) -> (Value, Type, i32) {
        let (ty, at) = self.r.pick(&self.slices[k].fields.clone());
        if self.slices[k].how == Use::Own {
            return (self.at[k], ty, at as i32);
        }
        let len = self.lens[k];
        let i = self.index(len);
        let c = self.b.cmp(Cc::Ult, i, len);
        self.traps(Inst::Check(c, TrapCode::Bounds));
        (self.b.addr(self.at[k], i, self.slices[k].size, 0), ty, at as i32)
    }
    fn keep(&mut self, ty: Type, v: Value) {
        self.vals.push((ty, v));
    }
    fn step(&mut self) {
        self.left -= 1;
        match if self.few { self.r.pick(&FEW) } else { self.r.below(55) } {
            0..=5 => {
                let all: Vec<usize> = (0..self.slices.len()).filter(|k| self.slices[*k].how != Use::Adds).collect();
                let k = self.r.pick(&all);
                let (p, ty, at) = self.place(k);
                let v = self.b.load(ty, p, at);
                self.keep(ty, v);
            }
            6..=7 => {
                let all: Vec<usize> = (0..self.slices.len()).filter(|k| !matches!(self.slices[*k].how, Use::Read)).collect();
                let k = self.r.pick(&all);
                let (p, ty, at) = self.place(k);
                let v = self.of(ty);
                if self.slices[k].how == Use::Adds {
                    self.shared(k, p, v);
                } else {
                    self.b.store(v, p, at);
                }
            }
            8..=10 => {
                let all = self.vars.clone();
                let (ty, p) = self.r.pick(&all);
                let v = self.of(ty);
                self.b.store(v, p, 0);
            }
            11..=13 => {
                let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
                let (x, y) = (self.of(ty), self.of(ty));
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax]);
                let v = self.b.bin(op, x, y);
                self.keep(ty, v);
            }
            14 => {
                let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
                let (x, y) = (self.of(ty), self.of(ty));
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub, CkOp::SMul, CkOp::UMul]);
                let v = self.traps_with(Inst::Ck(op, x, y));
                self.keep(ty, v);
            }
            15 => {
                let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
                let (x, y) = (self.of(ty), self.of(ty));
                let zero = self.b.iconst(ty, 0);
                let c = self.b.cmp(Cc::Ne, y, zero);
                self.traps(Inst::Check(c, TrapCode::DivZero));
                let signed = self.r.chance(30);
                if signed {
                    let (least, minus) = (self.b.iconst(ty, i64::MIN >> (64 - ty.scalar_bits())), self.b.iconst(ty, -1));
                    let (c, d) = (self.b.cmp(Cc::Ne, x, least), self.b.cmp(Cc::Ne, y, minus));
                    let c = self.b.bin(BinOp::Or, c, d);
                    self.traps(Inst::Check(c, TrapCode::Overflow));
                }
                let op = if signed { self.r.pick(&[BinOp::SDiv, BinOp::SRem]) } else { self.r.pick(&[BinOp::UDiv, BinOp::URem]) };
                let v = self.b.bin(op, x, y);
                self.keep(ty, v);
            }
            16 => {
                let ty = self.r.pick(&[Type::I32, Type::I64]);
                let (x, y) = (self.of(ty), self.of(ty));
                let n = self.b.iconst(ty, ty.scalar_bits() as i64);
                let y = if self.r.chance(60) {
                    let k = self.b.iconst(ty, ty.scalar_bits() as i64 - 1);
                    self.b.bin(BinOp::And, y, k)
                } else {
                    let c = self.b.cmp(Cc::Ult, y, n);
                    self.traps(Inst::Check(c, TrapCode::Shift));
                    y
                };
                let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr]);
                let v = self.b.bin(op, x, y);
                self.keep(ty, v);
            }
            17 => {
                let (x, y) = (self.of(Type::F32), self.of(Type::F32));
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul]);
                let v = self.b.bin(op, x, y);
                self.keep(Type::F32, v);
            }
            18 => {
                let v = if self.r.chance(50) {
                    let x = self.of(Type::I32);
                    self.b.cast(CastOp::SiToFp, Type::F32, x)
                } else {
                    let x = self.of(Type::F32);
                    self.b.cast(CastOp::Bitcast, Type::I32, x)
                };
                let ty = self.b.f.ty(v);
                self.keep(ty, v);
            }
            19 => {
                let c = self.condition();
                let ty = self.r.pick(&WORDS);
                let (x, y) = (self.of(ty), self.of(ty));
                let v = self.b.ins(Inst::Select(c, x, y));
                self.keep(ty, v);
            }
            20 if !self.homes.is_empty() => {
                let all = self.homes.clone();
                let (p, n, changes) = self.r.pick(&all);
                let n = self.b.i64(n as i64);
                let i = self.index(n);
                let c = self.b.cmp(Cc::Ult, i, n);
                self.traps(Inst::Check(c, TrapCode::Bounds));
                let p = self.b.addr(p, i, 4, 0);
                if changes && self.r.chance(50) {
                    let v = self.of(Type::I32);
                    self.b.store(v, p, 0);
                } else {
                    let v = self.b.load(Type::I32, p, 0);
                    self.keep(Type::I32, v);
                }
            }
            21 if self.r.chance(40) => {
                let c = self.condition();
                self.traps(Inst::Check(c, TrapCode::Assert));
            }
            22..=23 if self.depth < 4 => self.choice(),
            24..=25 if self.depth < 3 => self.turns(),
            26 => self.whole(),
            27 if !self.homes.is_empty() => {
                let all = self.homes.clone();
                let (p, n, changes) = self.r.pick(&all);
                if !changes || n < 2 {
                    return;
                }
                let many = self.r.range(1, n as usize) as u32;
                let to = self.r.below((n - many) as usize + 1) as i32 * 4;
                let from = self.r.below((n - many) as usize + 1) as i32 * 4;
                let (to, from) = (self.b.addr(p, Value::NONE, 1, to), self.b.addr(p, Value::NONE, 1, from));
                let size = self.b.i64(many as i64 * 4);
                if self.r.chance(70) {
                    self.b.emit(Inst::MemMove(to, from, size, 0));
                } else {
                    let with = self.r.pick(&[0, 0, 1, 255]);
                    let with = self.b.iconst(Type::I8, with);
                    self.b.emit(Inst::MemSet(to, with, size, 0));
                }
            }
            28 if self.depth < 4 => self.ways(),
            29 => {
                let ty = self.r.pick(&[Type::I8, Type::I16]);
                let (x, y) = (self.of(ty), self.of(ty));
                let v = match self.r.below(3) {
                    0 => {
                        let op = self.r.pick(&[BinOp::SAddSat, BinOp::SSubSat, BinOp::UAddSat, BinOp::USubSat, BinOp::SMin, BinOp::UMax, BinOp::Rotl]);
                        self.b.bin(op, x, y)
                    }
                    1 => {
                        let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub, CkOp::SMul, CkOp::UMul]);
                        self.traps_with(Inst::Ck(op, x, y))
                    }
                    _ => {
                        let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::Xor]);
                        self.b.bin(op, x, y)
                    }
                };
                self.keep(ty, v);
            }
            30 => {
                let x = self.of(Type::F32);
                let v = match self.r.below(4) {
                    0 => {
                        let y = self.of(Type::F32);
                        self.b.bin(BinOp::FDiv, x, y)
                    }
                    1 => {
                        let y = self.of(Type::F32);
                        let op = self.r.pick(&[BinOp::FMin, BinOp::FMax]);
                        self.b.bin(op, x, y)
                    }
                    2 => {
                        let op = self.r.pick(&[CastOp::FpToSi, CastOp::FpToUi]);
                        let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
                        self.b.cast(op, ty, x)
                    }
                    _ => {
                        let op = self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FFloor, UnOp::FCeil, UnOp::FTrunc, UnOp::FRound]);
                        self.b.un(op, x)
                    }
                };
                let ty = self.b.f.ty(v);
                self.keep(ty, v);
            }
            31 => {
                let ty = self.r.pick(&[Type::I32, Type::I64]);
                let x = self.of(ty);
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Clz, UnOp::Ctz, UnOp::Popcnt, UnOp::Bswap]);
                let v = self.b.un(op, x);
                self.keep(ty, v);
            }
            32..=33 if self.depth < 3 => self.at_least_once(),
            34..=35 => self.chosen_place(),
            36..=37 => self.sum_of_many(),
            38 => {
                let (x, least, most) = (self.of(Type::I32), self.known(Type::I32), self.r.pick(&[127, 255, 255, 65535, 7]));
                let most = self.b.iconst(Type::I32, most);
                let (a, b) = if self.r.chance(50) { ((BinOp::SMax, least), (BinOp::SMin, most)) } else { ((BinOp::SMin, most), (BinOp::SMax, least)) };
                let v = self.b.bin(a.0, x, a.1);
                let v = if self.r.chance(70) { self.b.bin(b.0, v, b.1) } else { v };
                let mask = self.r.pick(&[255, 255, 65535]);
                let mask = self.b.iconst(Type::I32, mask);
                let v = self.b.bin(BinOp::And, v, mask);
                self.keep(Type::I32, v);
            }
            39..=40 => {
                let x = self.of(Type::I32);
                let d = match self.r.below(4) {
                    0 => 1 << self.r.range(1, 31),
                    1 => self.r.pick(&[3, 5, 6, 7, 10, 11, 255, 256, 257, 641, 1000, 65537]),
                    _ => (self.r.int(32) as u32 >> self.r.below(31)).max(2),
                };
                let d = self.b.iconst(Type::I32, d as i32 as i64);
                let op = self.r.pick(&[BinOp::UDiv, BinOp::URem, BinOp::SDiv, BinOp::SRem]);
                let is_minus = self.b.f.as_iconst(d) == Some(-1);
                let v = self.b.bin(if is_minus { BinOp::UDiv } else { op }, x, d);
                self.keep(Type::I32, v);
            }
            41 => {
                let (x, y) = (self.of(Type::I32), self.of(Type::I32));
                let op = self.r.pick(&[BinOp::UMulHi, BinOp::SMulHi, BinOp::Rotl, BinOp::Rotr, BinOp::UAddSat, BinOp::USubSat, BinOp::SAddSat, BinOp::SSubSat]);
                let v = self.b.bin(op, x, y);
                self.keep(Type::I32, v);
            }
            42 => self.all_parts(),
            43..=47 if self.depth < 4 => self.guarded(),
            48..=50 if self.depth < 3 => self.far_turns(),
            51..=52 => self.far_sum(),
            53 if self.depth < 4 => self.met(),
            54 => self.row(),
            _ => {}
        }
    }
    fn shared(&mut self, k: usize, p: Value, v: Value) {
        const ALL: [RmwOp; 10] = [RmwOp::Add, RmwOp::And, RmwOp::Or, RmwOp::Xor, RmwOp::Sub, RmwOp::Add, RmwOp::UMin, RmwOp::UMax, RmwOp::SMin, RmwOp::SMax];
        let way = (self.slices[k].len + k as u32) as usize % ALL.len();
        self.b.ins(Inst::AtomicRmw(ALL[way], p, v, Order::Relaxed));
    }
    fn chosen_place(&mut self) {
        let writes = self.r.chance(25);
        let fits = |s: &Slice| if writes { matches!(s.how, Use::Own | Use::Part) } else { s.how != Use::Adds };
        let all: Vec<usize> = (0..self.slices.len()).filter(|k| fits(&self.slices[*k])).collect();
        let k = self.r.pick(&all);
        let same: Vec<usize> = all.into_iter().filter(|o| self.slices[*o].fields == self.slices[k].fields).collect();
        let other = self.r.pick(&same);
        let (p, ty, at) = self.place(k);
        let c = self.condition();
        let v = if self.r.chance(50) {
            let (yes, end) = (self.b.block(), self.b.block());
            let to = self.b.f.add_param(end, Type::PTR);
            self.b.br(c, yes, &[], end, &[p]);
            self.b.switch_to(yes);
            let vals = self.vals.len();
            let (q, ..) = self.place(other);
            self.vals.truncate(vals);
            self.b.jump(end, &[q]);
            self.b.switch_to(end);
            to
        } else {
            let (q, ..) = self.place(other);
            if other == k && self.r.chance(40) {
                let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Ult, Cc::Uge]);
                let v = self.b.cmp(cc, p, q);
                let v = self.b.cast(CastOp::Zext, Type::I32, v);
                self.keep(Type::I32, v);
            }
            self.b.ins(Inst::Select(c, p, q))
        };
        if writes {
            let x = self.of(ty);
            self.b.store(x, v, at);
        } else {
            let x = self.b.load(ty, v, at);
            self.keep(ty, x);
        }
    }
    fn some_of(&mut self, more: usize) -> Value {
        let (v, few) = (self.of(Type::I32), self.r.pick(&[1, 3, 7, 15]));
        let few = self.b.iconst(Type::I32, few);
        let v = self.b.bin(BinOp::And, v, few);
        let k = self.r.below(2 * more) as i64 - more as i64;
        let k = if self.r.chance(30) { self.of(Type::I32) } else { self.b.iconst(Type::I32, k.max(0)) };
        let op = self.r.pick(&[BinOp::Add, BinOp::Add, BinOp::Sub, BinOp::Mul]);
        self.b.bin(op, v, k)
    }
    fn met(&mut self) {
        let v = if self.r.chance(60) { self.some_of(4) } else { self.of(Type::I32) };
        let c = self.asked_of(v);
        let (yes, no, end) = (self.b.block(), self.b.block(), self.b.block());
        let to = self.b.f.add_param(end, Type::I32);
        let is_plain = self.r.chance(50);
        self.b.br(c, yes, &[], if is_plain { end } else { no }, if is_plain { std::slice::from_ref(&v) } else { &[] });
        self.b.switch_to(yes);
        let other = if self.r.chance(50) { v } else { self.known(Type::I32) };
        self.b.jump(end, &[other]);
        self.b.switch_to(no);
        if is_plain {
            self.b.ret(&[]);
        } else {
            let other = if other == v { self.known(Type::I32) } else { v };
            self.b.jump(end, &[other]);
        }
        self.b.switch_to(end);
        self.keep(Type::I32, to);
        self.reached(to);
    }
    fn asked_of(&mut self, v: Value) -> Value {
        let ty = if self.r.chance(30) { Type::I64 } else { Type::I32 };
        let widen = self.r.pick(&[CastOp::Zext, CastOp::Zext, CastOp::Sext]);
        let x = if ty == Type::I64 { self.b.cast(widen, ty, v) } else { v };
        let y = match self.r.below(if self.few { 7 } else { 5 }) {
            5..=6 => {
                let some = self.some_of(8);
                if ty == Type::I64 { self.b.cast(widen, ty, some) } else { some }
            }
            4 => {
                let (some, few, more) = (self.of(Type::I32), self.r.pick(&[1, 3, 7]), self.of(Type::I32));
                let few = self.b.iconst(Type::I32, few);
                let some = self.b.bin(BinOp::And, some, few);
                let sum = self.b.bin(BinOp::Add, some, more);
                if ty == Type::I64 { self.b.cast(widen, ty, sum) } else { sum }
            }
            0 => {
                let k = self.r.pick(&self.lens.clone());
                if ty == Type::I64 { k } else { self.b.cast(CastOp::Trunc, ty, k) }
            }
            1 => self.of(ty),
            _ => {
                let k = self.r.below(8) as i64;
                self.b.iconst(ty, k)
            }
        };
        let cc = self.r.pick(&[Cc::Ne, Cc::Ne, Cc::Eq, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Uge, Cc::Slt, Cc::Sle, Cc::Sgt, Cc::Sge]);
        if self.r.chance(30) { self.b.cmp(cc.swap(), y, x) } else { self.b.cmp(cc, x, y) }
    }
    fn row(&mut self) {
        let all: Vec<usize> = (0..self.slices.len()).filter(|k| matches!(self.slices[*k].how, Use::Read | Use::Part)).collect();
        if all.is_empty() {
            return;
        }
        let k = self.r.pick(&all);
        let most = self.r.pick(&[1u32, 3, 7]);
        let mut read: Vec<Value> = vec![];
        for n in 0..self.r.range(2, 5) {
            let i = if n == 0 && self.r.chance(80) {
                let more = self.r.below(3) as i64;
                self.b.i64(most as i64 + more)
            } else {
                let v = if self.r.chance(30) { read.last().copied() } else { None };
                let v = v.unwrap_or_else(|| self.of(Type::I32));
                let i = match self.r.below(5) {
                    0 => {
                        let by = self.b.iconst(Type::I32, most.leading_zeros() as i64);
                        self.b.bin(BinOp::LShr, v, by)
                    }
                    1 => {
                        let by = self.b.iconst(Type::I32, most as i64);
                        self.b.bin(BinOp::UMin, v, by)
                    }
                    2 => {
                        let by = self.b.iconst(Type::I32, most as i64 + 1);
                        self.b.bin(BinOp::URem, v, by)
                    }
                    _ => {
                        let by = self.b.iconst(Type::I32, self.r.range(1, most as usize + 1) as i64);
                        self.b.bin(BinOp::And, v, by)
                    }
                };
                self.b.cast(CastOp::Zext, Type::I64, i)
            };
            let c = self.b.cmp(Cc::Ult, i, self.lens[k]);
            self.traps(Inst::Check(c, TrapCode::Bounds));
            let (ty, at) = self.r.pick(&self.slices[k].fields.clone());
            let p = self.b.addr(self.at[k], i, self.slices[k].size, 0);
            let x = self.b.load(ty, p, at as i32);
            self.keep(ty, x);
            read.extend((ty == Type::I32).then_some(x));
            if self.r.chance(50) {
                self.asked_by(&read);
            }
        }
        self.asked_by(&read);
    }
    fn asked_by(&mut self, read: &[Value]) {
        let Some(x) = read.last().copied() else { return };
        let y = if self.r.chance(50) { self.r.pick(read) } else { self.of(Type::I32) };
        match self.r.below(3) {
            0 => {
                let zero = self.b.iconst(Type::I32, 0);
                let c = self.b.cmp(Cc::Ne, x, zero);
                self.traps(Inst::Check(c, TrapCode::DivZero));
                let v = self.b.bin(BinOp::UDiv, y, x);
                self.keep(Type::I32, v);
            }
            1 => {
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::USub, CkOp::UMul]);
                let v = self.traps_with(Inst::Ck(op, x, y));
                self.keep(Type::I32, v);
            }
            _ => {
                let c = self.asked_of(x);
                self.traps(Inst::Check(c, TrapCode::Bounds));
            }
        }
    }
    fn guarded(&mut self) {
        let count = self.counts.last().copied().filter(|_| self.r.chance(65));
        let mut v = count.unwrap_or_else(|| if self.few && self.r.chance(50) { self.some_of(4) } else { self.of(Type::I32) });
        if self.b.f.ty(v) != Type::I32 {
            v = self.b.cast(CastOp::Trunc, Type::I32, v);
        }
        if self.r.chance(25) {
            let k = self.r.below(5) as i64 - 2;
            let k = self.b.iconst(Type::I32, k);
            v = self.b.bin(BinOp::Add, v, k);
        }
        let mut c = self.asked_of(v);
        if self.r.chance(35) {
            let other = self.asked_of(v);
            let op = self.r.pick(&[BinOp::And, BinOp::And, BinOp::Or]);
            c = self.b.bin(op, c, other);
        }
        if self.r.chance(20) {
            let one = self.b.iconst(Type::B1, 1);
            c = self.b.bin(BinOp::Xor, c, one);
        }
        if self.r.chance(20) {
            let other = self.known(Type::I32);
            let (x, y) = if self.r.chance(70) { (v, other) } else { (other, v) };
            let v = self.b.ins(Inst::Select(c, x, y));
            return self.reached(v);
        }
        let (yes, no, end) = (self.b.block(), self.b.block(), self.b.block());
        self.b.br(c, yes, &[], no, &[]);
        self.b.switch_to(yes);
        let vals = self.vals.len();
        self.reached(v);
        self.vals.truncate(vals);
        self.b.jump(end, &[]);
        self.b.switch_to(no);
        if self.r.chance(35) {
            self.reached(v);
            self.vals.truncate(vals);
        }
        self.b.jump(end, &[]);
        self.b.switch_to(end);
    }
    fn reached(&mut self, v: Value) {
        let all: Vec<usize> = (0..self.slices.len()).filter(|k| matches!(self.slices[*k].how, Use::Read | Use::Part)).collect();
        if all.is_empty() {
            return;
        }
        let k = self.r.pick(&all);
        let widen = if self.r.chance(20) { CastOp::Sext } else { CastOp::Zext };
        let i = self.b.cast(widen, Type::I64, v);
        let i = if self.r.chance(25) {
            let by = self.r.pick(&[1, -1]);
            let by = self.b.i64(by);
            self.b.bin(BinOp::Add, i, by)
        } else {
            i
        };
        let c = self.b.cmp(Cc::Ult, i, self.lens[k]);
        self.traps(Inst::Check(c, TrapCode::Bounds));
        let (ty, at) = self.r.pick(&self.slices[k].fields.clone());
        let p = self.b.addr(self.at[k], i, self.slices[k].size, 0);
        let var = self.vars.iter().find(|x| x.0 == ty).map(|x| x.1);
        if self.slices[k].how == Use::Part && self.r.chance(50) {
            let v = self.of(ty);
            self.b.store(v, p, at as i32);
        } else {
            let x = self.b.load(ty, p, at as i32);
            match var {
                Some(var) => self.b.store(x, var, 0),
                None => self.keep(ty, x),
            }
        }
    }
    fn sum_of_many(&mut self) {
        let mut sum = self.of(Type::I32);
        let bits = self.r.pick(&[0xff_ffff, 0xffff, 0x7fff_ffff, -1]);
        let bits = self.b.iconst(Type::I32, bits);
        for _ in 0..self.r.range(2, 6) {
            let v = self.of(Type::I32);
            let v = if self.r.chance(70) { self.b.bin(BinOp::And, v, bits) } else { v };
            sum = self.traps_with(Inst::Ck(CkOp::UAdd, sum, v));
            if self.r.chance(20) {
                self.keep(Type::I32, sum);
            }
        }
        self.keep(Type::I32, sum);
        let wide = self.b.cast(CastOp::Zext, Type::I64, sum);
        self.keep(Type::I64, wide);
    }
    fn all_parts(&mut self) {
        let all: Vec<usize> = (0..self.slices.len()).filter(|k| self.slices[*k].how != Use::Adds && self.slices[*k].fields.len() > 1).collect();
        if all.is_empty() {
            return;
        }
        let k = self.r.pick(&all);
        let fields = self.slices[k].fields.clone();
        let (p, ..) = self.place(k);
        let mut read: Vec<Value> = fields.iter().map(|(ty, at)| self.b.load(*ty, p, *at as i32)).collect();
        for (v, (ty, _)) in read.clone().into_iter().zip(&fields) {
            self.keep(*ty, v);
        }
        if matches!(self.slices[k].how, Use::Own | Use::Part) {
            if self.r.chance(50) {
                read.rotate_left(1);
            }
            for (v, (ty, at)) in read.into_iter().zip(&fields) {
                let v = if self.b.f.ty(v) == *ty && self.r.chance(70) { v } else { self.of(*ty) };
                self.b.store(v, p, *at as i32);
            }
        }
    }
    fn whole(&mut self) {
        let k = self.r.below(self.slices.len());
        if self.slices[k].how == Use::Adds {
            return;
        }
        let size = self.slices[k].size;
        let (from, ..) = self.place(k);
        let p = self.copied(from, size);
        let fields = self.slices[k].fields.clone();
        if self.r.chance(40) {
            let (ty, at) = self.r.pick(&fields);
            let v = self.of(ty);
            self.b.store(v, p, at as i32);
        }
        let to: Vec<usize> = (0..self.slices.len()).filter(|t| self.slices[*t].size == size && matches!(self.slices[*t].how, Use::Own | Use::Part)).collect();
        if !to.is_empty() && self.r.chance(50) {
            let t = self.r.pick(&to);
            let (to, ..) = self.place(t);
            let n = self.b.i64(size as i64);
            self.b.emit(Inst::MemCopy(to, p, n, 0));
        }
        let (ty, at) = self.r.pick(&fields);
        let v = self.b.load(ty, p, at as i32);
        self.keep(ty, v);
    }
    fn ways(&mut self) {
        let ty = self.r.pick(&[Type::I32, Type::I32, Type::I64]);
        let val = self.of(ty);
        let end = self.b.block();
        let own: Vec<Block> = (0..self.r.range(1, 4)).map(|_| self.b.block()).collect();
        let default = if self.r.chance(50) { self.b.block() } else { end };
        let mut cases = vec![];
        let first = if self.r.chance(80) { 0 } else { self.r.int(ty.scalar_bits()) as i64 };
        for k in 0..self.r.range(1, 6) as i64 {
            let case = first.wrapping_add(k * if self.r.chance(80) { 1 } else { 3 });
            let case = case << (64 - ty.scalar_bits()) >> (64 - ty.scalar_bits());
            if cases.iter().all(|c: &(i64, dream_ir::Target)| c.0 != case) {
                let to = self.r.pick(&own);
                cases.push((case, self.b.target(to, &[])));
            }
        }
        let cases = self.b.f.cases.extend(cases);
        let default_to = self.b.target(default, &[]);
        self.b.term(Term::Switch { val, cases, default: default_to });
        for b in own.into_iter().chain((default != end).then_some(default)) {
            self.b.switch_to(b);
            self.inside(4);
            self.b.jump(end, &[]);
        }
        self.b.switch_to(end);
    }
    fn at_least_once(&mut self) {
        self.turns += 1;
        let (body, next, end) = (self.b.block(), self.b.block(), self.b.block());
        let many = self.r.range(1, if self.depth == 0 { 12 } else { 4 }) as i64;
        let falls = self.r.chance(40);
        let zero = self.b.iconst(Type::I32, 0);
        let many = if self.r.chance(60) {
            self.b.iconst(Type::I32, many)
        } else {
            let (v, few, one) = (self.of(Type::I32), self.b.iconst(Type::I32, 3), self.b.iconst(Type::I32, 1));
            let v = self.b.bin(BinOp::And, v, few);
            self.b.bin(BinOp::Add, v, one)
        };
        let many = if self.few && self.r.chance(40) { self.of(Type::I32) } else { many };
        let start = if self.few && self.r.chance(40) { if self.r.chance(50) { self.some_of(4) } else { self.of(Type::I32) } } else if falls { many } else { zero };
        let i = self.b.f.add_param(body, Type::I32);
        self.b.jump(body, &[start]);
        self.b.switch_to(body);
        let vals = self.vals.len();
        self.keep(Type::I32, i);
        self.outs.push(if self.r.chance(50) { end } else { next });
        self.counts.push(i);
        self.inside(6);
        self.counts.pop();
        self.outs.pop();
        self.b.jump(next, &[]);
        self.b.switch_to(next);
        let one = self.b.iconst(Type::I32, if falls { -1 } else { 1 });
        let n = self.b.bin(BinOp::Add, i, one);
        let last = if falls { zero } else { many };
        let cc = if self.r.chance(30) { Cc::Ne } else if falls { self.r.pick(&[Cc::Sgt, Cc::Ugt]) } else { self.r.pick(&[Cc::Slt, Cc::Ult]) };
        let asked = if self.r.chance(30) { i } else { n };
        let mut c = self.b.cmp(cc, asked, last);
        if self.r.chance(50) {
            let other = self.condition();
            c = self.b.bin(BinOp::And, c, other);
        }
        self.b.br(c, body, &[n], end, &[]);
        self.vals.truncate(vals);
        self.b.switch_to(end);
    }
    fn far(&mut self) -> Value {
        let v = if self.r.chance(50) {
            let (v, few) = (self.of(Type::I32), self.b.iconst(Type::I32, 15));
            let v = self.b.bin(BinOp::And, v, few);
            let by = self.b.iconst(Type::I32, 28);
            self.b.bin(BinOp::Shl, v, by)
        } else {
            let k = self.r.below(16) as i32;
            self.b.iconst(Type::I32, (k << 28) as i64)
        };
        if self.r.chance(80) {
            return v;
        }
        let near = self.r.pick(&[1, -1]);
        let near = self.b.iconst(Type::I32, near);
        self.b.bin(BinOp::Add, v, near)
    }
    fn near(&mut self, v: Value) -> Value {
        let (op, by) = self.r.pick(&[(BinOp::LShr, 28), (BinOp::LShr, 28), (BinOp::AShr, 28), (BinOp::UDiv, 1 << 28), (BinOp::SDiv, 1 << 28)]);
        let by = self.b.iconst(Type::I32, by);
        self.b.bin(op, v, by)
    }
    fn far_sum(&mut self) {
        let (x, y) = (self.far(), self.far());
        let v = match self.r.below(3) {
            0 => {
                let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub]);
                self.traps_with(Inst::Ck(op, x, y))
            }
            1 => {
                let few = self.r.range(2, 6) as i64;
                let few = self.b.iconst(Type::I32, few);
                self.b.bin(BinOp::Mul, x, few)
            }
            _ => {
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax]);
                self.b.bin(op, x, y)
            }
        };
        self.keep(Type::I32, v);
        let v = self.near(v);
        self.keep(Type::I32, v);
        self.reached(v);
    }
    fn far_turns(&mut self) {
        self.turns += 1;
        let start = if self.r.chance(50) { self.b.iconst(Type::I32, 0) } else { self.far() };
        let limit = self.far();
        let step = (self.r.pick(&[1, 1, 2, 3, 4, 7, 8, 12, 15]) << 28) as i32;
        let step = self.b.iconst(Type::I32, step as i64);
        let cc = self.r.pick(&[Cc::Ne, Cc::Ne, Cc::Ult, Cc::Ult, Cc::Ule, Cc::Slt, Cc::Sle, Cc::Ugt, Cc::Sgt]);
        let (is_first, asks_old, checks) = (self.r.chance(50), self.r.chance(25), self.r.chance(40));
        let (head, body, end) = (self.b.block(), self.b.block(), self.b.block());
        let i = self.b.f.add_param(head, Type::I32);
        self.b.jump(head, &[start]);
        self.b.switch_to(head);
        if is_first {
            let c = self.b.cmp(cc, i, limit);
            self.b.br(c, body, &[], end, &[]);
        } else {
            self.b.jump(body, &[]);
        }
        self.b.switch_to(body);
        let vals = self.vals.len();
        self.keep(Type::I32, i);
        let v = self.near(i);
        self.keep(Type::I32, v);
        self.counts.push(v);
        if self.r.chance(70) {
            self.reached(v);
        } else {
            self.guarded();
        }
        if self.r.chance(30) {
            let next = self.b.block();
            self.outs.push(next);
            self.inside(3);
            self.outs.pop();
            self.b.jump(next, &[]);
            self.b.switch_to(next);
        }
        self.counts.pop();
        let op = self.r.pick(&[CkOp::UAdd, CkOp::SAdd]);
        let n = if checks { self.traps_with(Inst::Ck(op, i, step)) } else { self.b.bin(BinOp::Add, i, step) };
        if is_first {
            self.b.jump(head, &[n]);
        } else {
            let c = self.b.cmp(cc, if asks_old { i } else { n }, limit);
            self.b.br(c, head, &[n], end, &[]);
        }
        self.vals.truncate(vals);
        self.b.switch_to(end);
    }
    fn inside(&mut self, most: usize) {
        let (vals, depth) = (self.vals.len(), self.depth);
        self.depth += 1;
        for _ in 0..self.r.range(1, most) {
            self.step();
        }
        self.depth = depth;
        self.vals.truncate(vals);
    }
    fn choice(&mut self) {
        let c = self.condition();
        let (yes, end) = (self.b.block(), self.b.block());
        let no = if self.r.chance(50) { self.b.block() } else { end };
        self.b.br(c, yes, &[], no, &[]);
        self.b.switch_to(yes);
        self.inside(5);
        match self.r.below(8) {
            0 if !self.outs.is_empty() => {
                let to = self.outs[self.outs.len() - 1];
                self.b.jump(to, &[]);
            }
            1 if self.r.chance(50) => self.b.ret(&[]),
            _ => self.b.jump(end, &[]),
        }
        if no != end {
            self.b.switch_to(no);
            self.inside(4);
            self.b.jump(end, &[]);
        }
        self.b.switch_to(end);
    }
    fn turns(&mut self) {
        self.turns += 1;
        let ty = self.r.pick(&[Type::I32, Type::I64, Type::I64]);
        let k = self.r.below(4);
        let limit = match k {
            0 => self.known(ty),
            _ => self.of(ty),
        };
        let start = if self.r.chance(60) { self.b.iconst(ty, 0) } else { self.of(ty) };
        let signed = self.r.chance(35);
        let many = self.b.iconst(ty, if self.depth == 0 { 14 } else { 5 });
        let far = self.b.bin(BinOp::Add, start, many);
        let caps = self.r.chance(55);
        let is_met = self.r.chance(15);
        let limit = if is_met {
            let few = self.b.iconst(ty, 7);
            let more = self.b.bin(BinOp::And, limit, few);
            self.b.bin(BinOp::Add, start, more)
        } else if caps { self.b.bin(if signed { BinOp::SMin } else { BinOp::UMin }, limit, far) } else { limit };
        let step = if is_met { 1 } else { self.r.pick(&[1, 1, 1, 1, 2, 3]) };
        let cc = match (signed, self.r.chance(15)) {
            _ if is_met => Cc::Ne,
            (true, false) => Cc::Slt,
            (true, true) => Cc::Sle,
            (false, false) => Cc::Ult,
            (false, true) => Cc::Ule,
        };
        let (head, body, next, end) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        let i = {
            let v = self.b.f.add_param(head, ty);
            self.b.jump(head, &[start]);
            v
        };
        self.b.switch_to(head);
        let c = self.b.cmp(cc, i, limit);
        self.b.br(c, body, &[], end, &[]);
        self.b.switch_to(body);
        let vals = self.vals.len();
        self.keep(ty, i);
        self.outs.push(if self.r.chance(50) { end } else { next });
        self.counts.push(i);
        self.inside(6);
        self.counts.pop();
        self.outs.pop();
        self.b.jump(next, &[]);
        self.b.switch_to(next);
        let by = self.b.iconst(ty, step);
        let n = if self.r.chance(50) { self.b.bin(BinOp::Add, i, by) } else { self.traps_with(Inst::Ck(if signed { CkOp::SAdd } else { CkOp::UAdd }, i, by)) };
        self.b.jump(head, &[n]);
        self.vals.truncate(vals);
        self.b.switch_to(end);
    }
}

#[derive(Debug)]
pub enum Said {
    Same,
    Skipped(String),
}

pub struct Expected {
    pub slices: Vec<Vec<u8>>,
    pub traps: Vec<(TrapCode, Span)>,
}

pub fn expected(k: &Kernel) -> Result<Expected, String> {
    let mut slices: Vec<Vec<u8>> = k.slices.iter().map(|s| s.bytes.clone()).collect();
    let mut traps = vec![];
    let mut next = 0;
    while next < k.count {
        let limits = Limits { fuel: FUEL * k.count as u64, ..Limits::default() };
        let mut x = Machine::with(&k.module, limits, Box::new(NoHost)).map_err(|e| format!("{e:?}"))?;
        let given = x.buffer(&k.given, 16).map_err(|e| format!("{e:?}"))?;
        let all: Vec<Val> = slices.iter().map(|s| x.buffer(s, 16).unwrap()).collect();
        while next < k.count {
            let mut args = vec![Val::i32(next as i32), given];
            args.extend(all.iter().copied());
            next += 1;
            match x.call(k.entry, &args) {
                Outcome::Returned(_) => {}
                Outcome::Trapped(code, span) => {
                    traps.push((code, span));
                    break;
                }
                other => return Err(format!("{other:?}")),
            }
        }
        slices = all.iter().zip(&slices).map(|(p, s)| x.read(*p, s.len() as u64).unwrap().0).collect();
    }
    Ok(Expected { slices, traps })
}

pub struct Shader {
    pub words: Vec<u32>,
    pub text: String,
    pub bytes: Vec<u8>,
    pub ready: Ready,
}

pub struct Whole {
    early: Option<Module>,
    shader: Shader,
    otherwise: Option<(u32, Shader)>,
}

impl Whole {
    pub fn of(k: &Kernel, to: &Target) -> Result<Whole, String> {
        let m = joined(&k.module, k.entry, &[], &|own, _| own, to, dream_gpu::Fails::Tells).map_err(|e| e.message)?;
        let counts = k.slices.iter().enumerate().map(|(n, s)| Count { buffer: n as u32 + 2, given: 1, at: n as u32 * 4 + 4, size: s.size }).collect();
        let mut now = ready_with(&m, k.entry, to, None, counts).map_err(|e| e.message)?;
        let room = k.given.len() - ROOM * 4;
        let early = now.done_early(1, room as u32, ROOM, false, true);
        let write = |ready: Ready| {
            let mut inputs = vec![Input::Index, Input::Given];
            inputs.extend(k.slices.iter().enumerate().map(|(n, s)| Input::Buffer { place: n as u32, access: Access::Reads, size: s.size }));
            for (i, used) in inputs.iter_mut().zip(ready.uses()) {
                if let Input::Buffer { access, .. } = i {
                    *access = used.unwrap_or(Access::Reads);
                }
            }
            let trouble = (ready.stops() > 0).then_some(9);
            let face = Interface { stage: Stage::Kernel(k.group), down: 1, group: 0, inputs, outputs: vec![], given: k.given.len() as u32, given_at: 8, count_at: Some(0), trouble };
            let name = if *to == Target::Text(Tongue::Metal) { "shader" } else { "main" };
            let (words, text, bytes) = match ready.write(&face, name, to).map_err(|e| e.message)? {
                Code::Words(w) => (w, String::new(), vec![]),
                Code::Text(t) => (vec![], t, vec![]),
                Code::Bytes(b, _) => (vec![], String::new(), b),
            };
            Ok::<_, String>(Shader { words, text, bytes, ready })
        };
        let (early, otherwise) = early.map_or((None, None), |e| (Some(e.f), e.otherwise));
        let early = early.map(|f| {
            let mut m = Module::default();
            let id = m.declare("early", f.sig.clone(), FuncAttrs::default());
            m.define(id, f);
            m
        });
        let otherwise = otherwise.map(|(at, r)| write(r).map(|s| (at, s))).transpose()?;
        Ok(Whole { early, shader: write(now)?, otherwise })
    }
    pub fn hash(&self) -> u64 {
        use std::hash::{DefaultHasher, Hash, Hasher};
        let mut h = DefaultHasher::new();
        let of = |s: &Shader| (s.words.clone(), s.text.clone());
        (self.early.as_ref().map(|m| m.to_string()), of(&self.shader), self.otherwise.as_ref().map(|(at, s)| (*at, of(s)))).hash(&mut h);
        h.finish()
    }
    pub fn given(&self, given: &[u8]) -> Result<(&Shader, Vec<u8>), String> {
        let mut given = given.to_vec();
        if let Some(m) = &self.early {
            let mut x = Machine::new(m);
            let block = x.buffer(&given, 16).unwrap();
            let out = x.call(m.find("early").unwrap(), &[block]);
            if !matches!(out, Outcome::Returned(_)) {
                return Err(format!("FAULT: what is done early ends with {out:?}\n{m}"));
            }
            given = x.read(block, given.len() as u64).unwrap().0;
        }
        let is_other = |at: &u32| given[*at as usize..][..4] == [0; 4];
        Ok((self.otherwise.as_ref().filter(|o| is_other(&o.0)).map_or(&self.shader, |o| &o.1), given))
    }
    pub fn strictly(&self, before: &Kernel, k: &Kernel) -> Result<Said, String> {
        let e = match expected(before) {
            Ok(e) => e,
            Err(e) => return Ok(Said::Skipped(e)),
        };
        let (s, given) = self.given(&k.given)?;
        let mut buffers: Vec<strict::Buffer> = k.slices.iter().enumerate().map(|(n, s)| strict::Buffer { place: n as u32, bytes: s.bytes.clone() }).collect();
        buffers.push(strict::Buffer { place: 9, bytes: vec![0; 4] });
        super::is_valid(&s.words)?;
        strict::run(&s.words, &given, &mut buffers, [k.count.div_ceil(k.group), 1])?;
        let trouble = u32::from_le_bytes(buffers.pop().unwrap().bytes.try_into().unwrap());
        judged(k, &e, s, buffers.into_iter().map(|b| b.bytes).collect(), trouble)?;
        Ok(Said::Same)
    }
}

pub fn judged(k: &Kernel, e: &Expected, s: &Shader, slices: Vec<Vec<u8>>, trouble: u32) -> Result<(), String> {
    if trouble != 0 {
        let Some(t) = s.ready.troubles.get(trouble as usize - 1) else { return Err(format!("trouble {trouble} has no name")) };
        let named = if k.turns { !e.traps.is_empty() } else { e.traps.contains(&(t.code, t.span)) };
        if !named {
            return Err(format!("stops with {:?} {:?}, expected one of {:?}", t.code, t.span, e.traps));
        }
        return Ok(());
    }
    if !e.traps.is_empty() {
        return Err(format!("does not stop, expected {:?}", e.traps));
    }
    for (n, (now, was)) in slices.iter().zip(&e.slices).enumerate() {
        if now != was {
            let at = now.iter().zip(was).position(|(a, b)| a != b).unwrap();
            return Err(format!("buffer {n} ({:?}) differs at byte {at}: {:?}, expected {:?}", k.slices[n].how, &now[at / 4 * 4..(at / 4 * 4 + 4).min(now.len())], &was[at / 4 * 4..(at / 4 * 4 + 4).min(was.len())]));
        }
    }
    Ok(())
}

pub fn strictly(k: &Kernel) -> Result<Said, String> {
    strictly_as(k, k)
}

pub fn strictly_as(before: &Kernel, k: &Kernel) -> Result<Said, String> {
    verify::module(&k.module).map_err(|e| format!("malformed: {e}"))?;
    match Whole::of(k, &Target::Vulkan(Vulkan::default())) {
        Ok(w) => w.strictly(before, k),
        Err(e) => Ok(Said::Skipped(e)),
    }
}

pub fn strictly_by_direct(before: &Kernel, k: &Kernel) -> Result<Said, String> {
    let e = match expected(before) {
        Ok(e) => e,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let w = match Whole::of(k, &Target::Direct { exact: false }) {
        Ok(w) => w,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let (s, given) = w.given(&k.given)?;
    let words = super::by_direct(&s.bytes, given.len())?;
    let mut buffers: Vec<strict::Buffer> = k.slices.iter().enumerate().map(|(n, s)| strict::Buffer { place: n as u32, bytes: s.bytes.clone() }).collect();
    buffers.push(strict::Buffer { place: 9, bytes: vec![0; 4] });
    strict::run_and_tell_plainly(&words, &given, &mut buffers, [k.count.div_ceil(k.group), 1], 9)?;
    let trouble = u32::from_le_bytes(buffers.pop().unwrap().bytes.try_into().unwrap());
    judged(k, &e, s, buffers.into_iter().map(|b| b.bytes).collect(), trouble)?;
    Ok(Said::Same)
}

pub fn on_a_card(which: super::Engine, before: &Kernel, k: &Kernel) -> Result<Said, String> {
    let e = match expected(before) {
        Ok(e) => e,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let to = if which == super::Engine::Direct { Target::Direct { exact: false } } else { Target::Vulkan(Vulkan::default()) };
    let w = match Whole::of(k, &to) {
        Ok(w) => w,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let (s, given) = w.given(&k.given)?;
    let translated = if which == super::Engine::Direct { super::by_direct(&s.bytes, given.len())? } else { vec![] };
    let mut buffers: Vec<Vec<u8>> = k.slices.iter().map(|s| s.bytes.clone()).collect();
    buffers.resize(9, vec![]);
    buffers.push(vec![0; 4]);
    super::on_card(which, if which == super::Engine::Direct { &translated } else { &s.words }, &given, [k.count.div_ceil(k.group), 1, 1], &mut buffers)?;
    let trouble = u32::from_le_bytes(buffers.pop().unwrap().try_into().unwrap());
    judged(k, &e, s, buffers, trouble)?;
    Ok(Said::Same)
}

#[derive(Debug)]
pub enum Chosen {
    Checked { splits: bool },
    Unchecked,
    Nothing,
}

pub fn chosen(k: &Kernel, to: &Target) -> Result<Chosen, String> {
    let (Ok(e), Ok(w)) = (expected(k), Whole::of(k, to)) else { return Ok(Chosen::Nothing) };
    let (s, _) = w.given(&k.given)?;
    match (s.ready.stops(), e.traps.first()) {
        (0, Some(trap)) => Err(format!("the text without a check is taken, expected {trap:?}")),
        (0, None) => Ok(Chosen::Unchecked),
        (_, trap) => Ok(Chosen::Checked { splits: trap.is_some() && w.otherwise.is_some() }),
    }
}

pub fn text_of(k: &Kernel) -> Result<Code, String> {
    verify::module(&k.module).map_err(|e| format!("malformed: {e}\n{}", k.module))?;
    Whole::of(k, &Target::Text(Tongue::Metal)).map(|w| Code::Text(w.shader.text))
}

pub fn plainly(k: &Kernel) -> Result<Said, String> {
    made_plainly(k, k)
}

pub fn left_by(k: &Kernel) -> Result<(Vec<Vec<u8>>, u32), String> {
    let w = Whole::of(k, &Target::Text(Tongue::Metal))?;
    let (s, given) = w.given(&k.given)?;
    left(k, s, given)
}

fn left(k: &Kernel, s: &Shader, given: Vec<u8>) -> Result<(Vec<Vec<u8>>, u32), String> {
    let mut buffers: Vec<(u32, Vec<u8>)> = k.slices.iter().enumerate().map(|(n, s)| (n as u32, s.bytes.clone())).collect();
    buffers.push((9, vec![0; 4]));
    let mut done = plain::answer(plain::Ask { text: s.text.clone(), runs: k.count, group: k.group, given: Some((8, given)), buffers })?;
    let trouble = u32::from_le_bytes(done.pop().unwrap().try_into().unwrap());
    Ok((done, trouble))
}

pub fn made_plainly(before: &Kernel, k: &Kernel) -> Result<Said, String> {
    let e = match expected(before) {
        Ok(e) => e,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let w = match Whole::of(k, &Target::Text(Tongue::Metal)) {
        Ok(w) => w,
        Err(e) => return Ok(Said::Skipped(e)),
    };
    let (s, given) = w.given(&k.given)?;
    let (done, trouble) = left(k, s, given)?;
    judged(k, &e, s, done, trouble)?;
    Ok(Said::Same)
}

fn knows_what_is_given(m: &mut Module, entry: FuncId, words: usize) {
    let f = m.bodies[entry].as_mut().unwrap();
    f.sig.params[1].deref = words as u32 * 4;
    let sig = f.sig.clone();
    m.decls[entry].sig = sig;
}

pub fn kernel(text: &str, count: u32, group: u32, slices: &[(Use, u32, &[u8])], values: &[u32]) -> Kernel {
    let mut module = parse::parse_module(text).unwrap();
    let slices: Vec<Slice> = slices.iter().map(|(how, size, bytes)| Slice { how: *how, size: *size, fields: vec![], len: bytes.len() as u32 / size, bytes: bytes.to_vec() }).collect();
    let mut given = vec![count];
    given.extend(slices.iter().map(|s| s.len));
    given.extend(values);
    given.extend([0; ROOM]);
    let entry = module.find("shader").unwrap();
    knows_what_is_given(&mut module, entry, given.len());
    Kernel { entry, module, slices, given: given.iter().flat_map(|w| w.to_le_bytes()).collect(), count, group, turns: true }
}

pub fn two_places(body: &str, other: &str, i: u32, j: u32) -> Kernel {
    let text = format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {{
b0:
  v5 = load.i32 v1 + 0 align 4
  v6 = cmp.ult v0, v5
  br v6, b1, b2
b1:
  v7 = load.i32 v1 + 16 align 4
  v8 = load.i32 v1 + 20 align 4
  v9 = zext.i64 v7
  v10 = zext.i64 v8
  v20 = addr v2 + v9 * 16 + 0
  v21 = addr {other} + v10 * 16 + 0
  {body}
  v40 = zext.i64 v0
  v41 = addr v4 + v40 * 16 + 0
  store v30, v41 + 0 align 4
  store v31, v41 + 4 align 4
  store v32, v41 + 8 align 4
  store v33, v41 + 12 align 4
  jump b2
b2:
  ret
}}
"
    );
    let own: Vec<u8> = (0..12u32).flat_map(|k| (k + 100).to_le_bytes()).collect();
    kernel(&text, 1, 1, &[(Use::Own, 16, &own), (Use::Own, 16, &own), (Use::Own, 16, &own)], &[i, j])
}

pub fn stores_of_four(w: &Whole) -> usize {
    let words = &w.shader.words;
    let mut orders = vec![];
    let mut at = 5;
    while at < words.len() {
        let n = (words[at] >> 16) as usize;
        orders.push((words[at] & 0xffff, &words[at + 1..at + n]));
        at += n;
    }
    let made = |id: u32| orders.iter().find(|(op, w)| !matches!(op, 5 | 71 | 72 | 62 | 249 | 250) && w.len() > 1 && w[1] == id).unwrap().1[0];
    let is_four = |ty: u32| orders.iter().any(|(op, w)| *op == 23 && w[0] == ty && w[2] == 4);
    orders.iter().filter(|(op, w)| *op == 62 && is_four(made(w[1]))).count()
}
