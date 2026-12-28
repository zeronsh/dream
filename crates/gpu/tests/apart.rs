use dream_gpu::{Access, Input, Target, joined};
use dream_interp::rng::Rng;
use dream_interp::{Machine, Outcome, Val};
use dream_ir::*;
use std::collections::HashMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const FIELDS: usize = 4;
const LARGE: [u32; 6] = [0x4000_0000, 0x8000_0000, 0x1000_0001, 0xffff_ffff, 0x5555_5556, 0x0100_0000];

#[derive(Clone, Debug)]
enum Expr {
    Known(u32),
    Field(usize),
    Lane,
    Group,
    Run,
    Turn,
    Beside,
    Data,
    Two(BinOp, Box<Expr>, Box<Expr>),
    Wide(BinOp, Box<Expr>, Box<Expr>),
    Pick(Box<Test>, Box<Expr>, Box<Expr>),
    Ways(Box<Test>, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Debug)]
enum Test {
    Narrow(Cc, Expr, Expr),
    Wide(Cc, BinOp, Expr, Expr, u64),
    Among(Expr, u32, u32),
}

#[derive(Clone, Debug)]
struct Site {
    turns: u32,
    beside: (u32, u32),
    tests: Vec<Test>,
    place: Expr,
}

#[derive(Debug)]
struct Kernel {
    is_grouped: bool,
    lanes: u32,
    given: [u32; FIELDS],
    seed: u32,
    sites: Vec<Site>,
}

#[derive(Clone, Copy)]
struct Run<'a> {
    k: &'a Kernel,
    group: u32,
    lane: u32,
    turn: u32,
    beside: (u32, u32),
}

fn two(op: BinOp, a: Expr, b: Expr) -> Expr {
    Expr::Two(op, Box::new(a), Box::new(b))
}

fn done(op: BinOp, a: u64, b: u64) -> u64 {
    match op {
        BinOp::Add => a.wrapping_add(b),
        BinOp::Sub => a.wrapping_sub(b),
        BinOp::Mul => a.wrapping_mul(b),
        BinOp::UDiv => a / b.max(1),
        BinOp::URem => a % b.max(1),
        BinOp::And => a & b,
        BinOp::Or => a | b,
        BinOp::Xor => a ^ b,
        BinOp::Shl => a << (b & 31),
        BinOp::LShr => a >> (b & 31),
        BinOp::UMin => a.min(b),
        _ => unreachable!(),
    }
}

fn compared(cc: Cc, a: u64, b: u64, narrow: bool) -> bool {
    let (x, y) = if narrow { (a as u32 as i32 as i64, b as u32 as i32 as i64) } else { (a as i64, b as i64) };
    match cc {
        Cc::Eq => a == b,
        Cc::Ne => a != b,
        Cc::Ult => a < b,
        Cc::Ule => a <= b,
        Cc::Ugt => a > b,
        Cc::Uge => a >= b,
        Cc::Slt => x < y,
        Cc::Sle => x <= y,
        Cc::Sgt => x > y,
        Cc::Sge => x >= y,
    }
}

impl Run<'_> {
    fn run(self) -> u32 {
        if self.k.is_grouped { self.group * self.k.lanes + self.lane } else { self.group }
    }
    fn of(self, e: &Expr) -> u32 {
        match e {
            Expr::Known(k) => *k,
            Expr::Field(k) => self.k.given[*k],
            Expr::Lane => self.lane,
            Expr::Group => self.group,
            Expr::Run => self.run(),
            Expr::Turn => self.turn,
            Expr::Beside => self.beside.0 + self.turn * self.beside.1,
            Expr::Data => (self.k.seed ^ self.run().wrapping_mul(0x9e37_79b9) ^ self.turn.wrapping_mul(0x85eb_ca6b)).wrapping_mul(0xc2b2_ae35) >> 29,
            Expr::Two(op, a, b) => done(*op, self.of(a) as u64, self.of(b) as u64) as u32,
            Expr::Wide(op, a, b) => done(*op, self.of(a) as u64, self.of(b) as u64) as u32,
            Expr::Pick(t, a, b) | Expr::Ways(t, a, b) => self.of(if self.holds(t) { a } else { b }),
        }
    }
    fn holds(self, t: &Test) -> bool {
        match t {
            Test::Narrow(cc, a, b) => compared(*cc, self.of(a) as u64, self.of(b) as u64, true),
            Test::Wide(cc, op, a, b, k) => compared(*cc, done(*op, self.of(a) as u64, self.of(b) as u64), *k, false),
            Test::Among(e, least, most) => (*least..=*most).contains(&self.of(e)),
        }
    }
}

struct Made<'a, 'b> {
    b: &'a mut Builder<'b>,
    k: &'a Kernel,
    given: Value,
    data: Value,
    group: Value,
    lane: Value,
    run: Value,
    turn: Value,
    beside: Value,
    same: Value,
}

impl Made<'_, '_> {
    fn divisor(&mut self, op: BinOp, e: &Expr, v: Value) -> Value {
        match op {
            BinOp::Shl | BinOp::LShr if !matches!(e, Expr::Known(_)) => {
                let most = self.b.iconst(Type::I32, 31);
                self.b.bin(BinOp::And, v, most)
            }
            BinOp::UDiv | BinOp::URem if !matches!(e, Expr::Known(_) | Expr::Field(_)) => {
                let one = self.b.iconst(Type::I32, 1);
                self.b.bin(BinOp::UMax, v, one)
            }
            _ => v,
        }
    }
    fn of(&mut self, e: &Expr) -> Value {
        match e {
            Expr::Known(k) => self.b.iconst(Type::I32, *k as i64),
            Expr::Field(k) => self.b.load(Type::I32, self.given, *k as i32 * 4),
            Expr::Lane => self.lane,
            Expr::Group => self.group,
            Expr::Run => self.run,
            Expr::Turn => self.turn,
            Expr::Beside => self.b.cast(CastOp::Trunc, Type::I32, self.beside),
            Expr::Data => {
                let four = self.b.iconst(Type::I32, 4);
                let at = self.b.bin(BinOp::Mul, self.run, four);
                let at = self.b.bin(BinOp::Add, at, self.turn);
                let at = self.b.cast(CastOp::Zext, Type::I64, at);
                let p = self.b.addr(self.data, at, 4, 0);
                self.b.load(Type::I32, p, 0)
            }
            Expr::Two(op, x, y) => {
                let (a, b) = (self.of(x), self.of(y));
                let b = self.divisor(*op, y, b);
                self.b.bin(*op, a, b)
            }
            Expr::Wide(op, x, y) => {
                let (a, b) = (self.of(x), self.of(y));
                let [a, b] = [a, b].map(|v| self.b.cast(CastOp::Zext, Type::I64, v));
                let all = self.b.bin(*op, a, b);
                self.b.cast(CastOp::Trunc, Type::I32, all)
            }
            Expr::Pick(t, x, y) => {
                let c = self.test(t);
                let (a, b) = (self.of(x), self.of(y));
                self.b.ins(Inst::Select(c, a, b))
            }
            Expr::Ways(t, x, y) => {
                let c = self.test(t);
                let (yes, no, end) = (self.b.block(), self.b.block(), self.b.block());
                self.b.br(c, yes, &[], no, &[]);
                for (at, e) in [(yes, x), (no, y)] {
                    self.b.switch_to(at);
                    let v = self.of(e);
                    self.b.jump(end, &[v]);
                }
                self.b.switch_to(end);
                self.b.f.add_param(end, Type::I32)
            }
        }
    }
    fn test(&mut self, t: &Test) -> Value {
        match t {
            Test::Narrow(cc, a, b) => {
                let (a, b) = (self.of(a), self.of(b));
                self.b.cmp(*cc, a, b)
            }
            Test::Wide(cc, op, a, b, k) => {
                let (a, b) = (self.of(a), self.of(b));
                let [a, b] = [a, b].map(|v| self.b.cast(CastOp::Zext, Type::I64, v));
                let all = self.b.bin(*op, a, b);
                let k = self.b.iconst(Type::I64, *k as i64);
                self.b.cmp(*cc, all, k)
            }
            Test::Among(e, least, most) => {
                let v = self.of(e);
                let (yes, no, end) = (self.b.block(), self.b.block(), self.b.block());
                let to = self.b.target(yes, &[]);
                let cases: Vec<(i64, dream_ir::Target)> = (*least..=*most).map(|k| (k as i64, to)).collect();
                let cases = self.b.f.cases.extend(cases);
                let default = self.b.target(no, &[]);
                self.b.term(Term::Switch { val: v, cases, default });
                for (at, k) in [(yes, 1), (no, 0)] {
                    self.b.switch_to(at);
                    let k = self.b.iconst(Type::B1, k);
                    self.b.jump(end, &[k]);
                }
                self.b.switch_to(end);
                self.b.f.add_param(end, Type::B1)
            }
        }
    }
    fn site(&mut self, s: &Site, apart: FuncId, out: Value) {
        let zero = self.b.iconst(Type::I32, 0);
        let (head, body, next, end) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        if s.turns > 1 {
            let from = self.b.i64(s.beside.0 as i64);
            let first = self.b.i64(0);
            self.b.jump(head, &[zero, from, first]);
            self.b.switch_to(head);
            self.turn = self.b.f.add_param(head, Type::I32);
            self.beside = self.b.f.add_param(head, Type::I64);
            let same = self.b.f.add_param(head, Type::I64);
            let most = self.b.iconst(Type::I32, s.turns as i64);
            let goes_on = if s.beside == (0, 1) {
                let most = self.b.i64(s.turns as i64);
                self.b.cmp(Cc::Ult, same, most)
            } else {
                self.b.cmp(Cc::Ult, self.turn, most)
            };
            self.same = same;
            self.b.br(goes_on, body, &[], end, &[]);
        } else {
            self.turn = zero;
            self.beside = self.b.i64(s.beside.0 as i64);
            self.b.jump(body, &[]);
        }
        self.b.switch_to(body);
        for t in &s.tests {
            let inner = self.b.block();
            if let Test::Among(e, least, most) = t {
                let v = self.of(e);
                let to = self.b.target(inner, &[]);
                let cases: Vec<(i64, dream_ir::Target)> = (*least..=*most).map(|k| (k as i64, to)).collect();
                let cases = self.b.f.cases.extend(cases);
                let default = self.b.target(next, &[]);
                self.b.term(Term::Switch { val: v, cases, default });
            } else {
                let c = self.test(t);
                self.b.br(c, inner, &[], next, &[]);
            }
            self.b.switch_to(inner);
        }
        let at = self.of(&s.place);
        self.b.call(Callee::Func(apart), &[], &[out, at]);
        self.b.jump(next, &[]);
        self.b.switch_to(next);
        if s.turns > 1 {
            let one = self.b.iconst(Type::I32, 1);
            let more = self.b.bin(BinOp::Add, self.turn, one);
            let step = self.b.i64(s.beside.1 as i64);
            let other = self.b.bin(BinOp::Add, self.beside, step);
            let one = self.b.i64(1);
            let same = self.b.bin(BinOp::Add, self.same, one);
            self.b.jump(head, &[more, other, same]);
        } else {
            self.b.jump(end, &[]);
        }
        self.b.switch_to(end);
    }
}

fn module(k: &Kernel) -> (Module, FuncId, Vec<Input>) {
    let mut m = Module::default();
    let pointer = Param { flags: Param::NONNULL | Param::NOALIAS, ..Param::new(Type::PTR) };
    let apart = m.declare("gpu.apart", Sig { params: vec![Param::new(Type::PTR), Param::new(Type::I32)], ..Sig::default() }, FuncAttrs::default());
    let mut params = vec![pointer, pointer, pointer, Param::new(Type::I32)];
    let buffer = |place| Input::Buffer { place, access: Access::Reads, size: 4 };
    let mut inputs = vec![Input::Given, buffer(0), buffer(1), if k.is_grouped { Input::Group } else { Input::Index }];
    if k.is_grouped {
        params.push(Param::new(Type::I32));
        inputs.push(Input::Lane);
    }
    let mut f = Function { sig: Sig { params, ..Sig::default() }, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let (given, out, data, group) = (b.param(0), b.param(1), b.param(2), b.param(3));
    let zero = b.iconst(Type::I32, 0);
    let lane = if k.is_grouped { b.param(4) } else { zero };
    let lanes = b.iconst(Type::I32, k.lanes as i64);
    if k.is_grouped {
        let inside = b.cmp(Cc::Ult, lane, lanes);
        b.emit(Inst::Assume(inside));
    }
    let count = b.load(Type::I32, given, 0);
    let is_there = b.cmp(Cc::Ult, group, count);
    let (body, end) = (b.block(), b.block());
    b.br(is_there, body, &[], end, &[]);
    b.switch_to(end);
    b.ret(&[]);
    b.switch_to(body);
    let run = if k.is_grouped {
        let first = b.bin(BinOp::Mul, group, lanes);
        b.bin(BinOp::Add, first, lane)
    } else {
        group
    };
    let mut made = Made { b: &mut b, k, given, data, group, lane, run, turn: zero, beside: zero, same: zero };
    let _ = made.k;
    k.sites.iter().for_each(|s| made.site(s, apart, out));
    b.ret(&[]);
    let id = m.declare("made", f.sig.clone(), FuncAttrs::default());
    m.define(id, f);
    (m, id, inputs)
}

struct Maker {
    r: Rng,
    is_grouped: bool,
    lanes: u32,
    given: [u32; FIELDS],
}

impl Maker {
    fn one<T: Clone>(&mut self, of: &[T]) -> T {
        of[self.r.below(of.len())].clone()
    }
    fn chance(&mut self, of: usize) -> bool {
        self.r.below(100) < of
    }
    fn number(&mut self) -> u32 {
        match self.r.below(20) {
            0 => self.one(&LARGE),
            1..5 => self.lanes,
            5..8 => 1 << self.r.below(5),
            _ => self.r.below(9) as u32,
        }
    }
    fn atom(&mut self) -> Expr {
        let all: &[Expr] = if self.is_grouped { &[Expr::Lane, Expr::Lane, Expr::Group, Expr::Group, Expr::Run, Expr::Run, Expr::Turn, Expr::Beside, Expr::Data] } else { &[Expr::Run, Expr::Run, Expr::Run, Expr::Turn, Expr::Beside, Expr::Data] };
        self.one(all)
    }
    fn same(&mut self) -> Expr {
        if self.chance(10) {
            let op = self.one(&[BinOp::UDiv, BinOp::UDiv, BinOp::URem]);
            return two(op, Expr::Field(self.r.below(FIELDS)), Expr::Field(self.r.below(FIELDS)));
        }
        if self.chance(50) { Expr::Known(self.number()) } else { Expr::Field(self.r.below(FIELDS)) }
    }
    fn any(&mut self, depth: u32) -> Expr {
        if depth == 0 || self.chance(25) {
            return if self.chance(65) { self.atom() } else { self.same() };
        }
        let op = self.one(&[BinOp::Add, BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::UDiv, BinOp::URem, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Shl, BinOp::LShr, BinOp::UMin]);
        let a = self.any(depth - 1);
        let a = if op == BinOp::And && self.chance(40) { two(BinOp::Shl, a, Expr::Known(self.r.below(6) as u32)) } else { a };
        let b = match op {
            BinOp::Shl | BinOp::LShr => Expr::Known(self.r.below(32) as u32 >> self.r.below(4)),
            BinOp::UDiv | BinOp::URem if self.chance(80) => match self.same() {
                Expr::Known(k) => Expr::Known(k.max(1)),
                other => other,
            },
            BinOp::And if self.chance(80) => Expr::Known(if self.chance(50) { (1u32 << self.r.below(5)) - 1 } else { !((1u32 << self.r.below(5)) - 1) }),
            _ => self.any(depth - 1),
        };
        match self.r.below(20) {
            0 | 1 if matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::And) => Expr::Wide(op, Box::new(a), Box::new(b)),
            2 => Expr::Pick(Box::new(self.test()), Box::new(a), Box::new(b)),
            3 => Expr::Ways(Box::new(self.test()), Box::new(a), Box::new(b)),
            _ => two(op, a, b),
        }
    }
    fn test(&mut self) -> Test {
        let cc = self.one(&[Cc::Eq, Cc::Eq, Cc::Ne, Cc::Ult, Cc::Ult, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Uge, Cc::Slt, Cc::Sge, Cc::Sle, Cc::Sgt]);
        let a = if self.chance(70) { self.atom() } else { self.any(1) };
        match self.r.below(10) {
            0 => {
                let op = self.one(&[BinOp::Add, BinOp::Mul, BinOp::Sub]);
                let (b, k) = (self.same(), self.number() as u64);
                let k = if self.chance(20) { k | 1 << 32 } else { k };
                Test::Wide(cc, op, a, b, k)
            }
            1 | 2 => {
                let least = self.r.below(4) as u32;
                Test::Among(a, least, least + self.r.below(4) as u32)
            }
            _ => {
                let b = if self.chance(80) { self.same() } else { self.any(1) };
                Test::Narrow(cc, a, b)
            }
        }
    }
    fn scaled(&mut self, x: Expr, by: &[Expr]) -> Expr {
        let mut x = x;
        for k in by {
            x = match self.r.below(8) {
                0 => Expr::Wide(BinOp::Mul, Box::new(x), Box::new(k.clone())),
                1 => two(BinOp::Mul, k.clone(), x),
                _ => match k {
                    Expr::Known(k) if k.is_power_of_two() && self.chance(50) => two(BinOp::Shl, x, Expr::Known(k.trailing_zeros())),
                    _ => two(BinOp::Mul, x, k.clone()),
                },
            };
        }
        x
    }
    fn strided(&mut self, turns: u32) -> Expr {
        let bound = |m: &mut Self, v: u32| {
            let same: Vec<usize> = (0..FIELDS).filter(|k| m.given[*k] >= v).collect();
            if !same.is_empty() && m.chance(50) { Expr::Field(m.one(&same)) } else { Expr::Known(v) }
        };
        let mut all: Vec<(Expr, Expr)> = vec![];
        if self.is_grouped {
            let (lanes, count) = (self.lanes, self.given[0]);
            if self.chance(40) {
                let most = bound(self, lanes * count);
                all.push((Expr::Run, most));
            } else {
                let most = bound(self, lanes);
                all.push((Expr::Lane, most));
                all.push((Expr::Group, if self.chance(80) { Expr::Field(0) } else { bound(self, count) }));
            }
        } else if self.chance(30) {
            let by = Expr::Known(self.r.below(5) as u32 + 1);
            let by = if self.chance(50) { Expr::Field(self.r.below(FIELDS)) } else { by };
            all.push((two(BinOp::URem, Expr::Run, by.clone()), by.clone()));
            all.push((two(BinOp::UDiv, Expr::Run, by), Expr::Known(self.given[0])));
        } else if self.chance(20) {
            let (low, up) = (self.r.below(4) as u32, self.r.below(4) as u32);
            let whole = two(BinOp::And, two(BinOp::Shl, Expr::Run, Expr::Known(up)), Expr::Known(!((1 << (low + up)) - 1)));
            let rest = two(BinOp::And, Expr::Run, Expr::Known((1 << low) - 1));
            let rest = if self.chance(50) { two(BinOp::Shl, rest, Expr::Known(self.r.below(up as usize + 1) as u32)) } else { rest };
            return two(BinOp::Add, whole, rest);
        } else {
            all.push((Expr::Run, Expr::Field(0)));
        }
        if turns > 1 {
            all.push((if self.chance(60) { Expr::Turn } else { Expr::Beside }, Expr::Known(turns)));
        }
        for k in (1..all.len()).rev() {
            all.swap(k, self.r.below(k + 1));
        }
        if self.chance(12) {
            all.remove(self.r.below(all.len()));
        }
        let mut sum = self.same();
        if self.chance(60) {
            sum = Expr::Known(0);
        }
        let mut by: Vec<Expr> = vec![];
        for (x, most) in all {
            let x = if self.chance(4) { two(BinOp::Add, x, Expr::Known(1)) } else { x };
            let x = self.scaled(x, &by);
            sum = if self.chance(12) { two(BinOp::Sub, sum, x) } else { two(BinOp::Add, sum, x) };
            if !self.chance(5) {
                by.push(most);
            }
        }
        sum
    }
    fn site(&mut self, base: &Option<(Expr, u32)>) -> Site {
        let turns = if self.chance(30) { 1 + self.r.below(4) as u32 } else { 1 };
        let mut tests = vec![];
        for _ in 0..self.one(&[0, 0, 1, 1, 2]) {
            tests.push(self.test());
        }
        let (place, turns) = match base {
            Some((e, t)) if self.chance(70) => {
                let whole = self.lanes * *t * if self.chance(50) { self.given[0] } else { 1 };
                let k = Expr::Known(if self.chance(40) { whole * (1 + self.r.below(3) as u32) + self.r.below(2) as u32 } else { self.number() });
                (if self.chance(50) { two(BinOp::Add, e.clone(), k) } else { e.clone() }, *t)
            }
            _ if self.chance(75) => (self.strided(turns), turns),
            _ => (self.any(3), turns),
        };
        let beside = (if self.chance(70) { 0 } else { self.r.below(3) as u32 }, if self.chance(80) { 1 } else { self.r.below(3) as u32 });
        Site { turns, beside, tests, place }
    }
}

fn generate(seed: u64) -> Kernel {
    let mut r = Rng::new(seed);
    let is_grouped = r.below(100) < 65;
    let lanes = if is_grouped { 1 << r.below(4) } else { 1 };
    let mut given = [0; FIELDS];
    given[0] = 1 + r.below(5) as u32;
    for x in &mut given[1..] {
        *x = match r.below(12) {
            0 => LARGE[r.below(LARGE.len())],
            1..4 => lanes,
            4..6 => given_count(&mut r),
            _ => 1 + r.below(8) as u32,
        };
    }
    let mut m = Maker { r, is_grouped, lanes, given };
    let count = m.one(&[1, 1, 1, 2, 2, 3]);
    let mut sites: Vec<Site> = vec![];
    let mut base = None;
    for _ in 0..count {
        let s = m.site(&base);
        base.get_or_insert((s.place.clone(), s.turns));
        sites.push(s);
    }
    Kernel { is_grouped, lanes, given: m.given, seed: m.r.next() as u32, sites }
}

fn given_count(r: &mut Rng) -> u32 {
    1 + r.below(5) as u32
}

fn meets(k: &Kernel) -> Option<(u32, u32, u32)> {
    let mut held: HashMap<u32, u32> = HashMap::new();
    for s in &k.sites {
        for group in 0..k.given[0] {
            for lane in 0..k.lanes {
                for turn in 0..s.turns {
                    let r = Run { k, group, lane, turn, beside: s.beside };
                    if s.tests.iter().all(|t| r.holds(t)) {
                        let at = r.of(&s.place);
                        let run = r.run();
                        if let Some(other) = held.insert(at, run).filter(|o| *o != run) {
                            return Some((at, other, run));
                        }
                    }
                }
            }
        }
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Said {
    Shown,
    Asked,
    Refused,
}

fn told(k: &Kernel) -> Result<Said, String> {
    let (m, id, inputs) = module(k);
    let done = match joined(&m, id, &inputs, &|own, _| own, &Target::Direct { exact: true }, dream_gpu::Fails::Tells) {
        Ok(m) => m,
        Err(_) => return Ok(Said::Refused),
    };
    let mut x = Machine::new(&done);
    let given: Vec<u8> = k.given.iter().flat_map(|w| w.to_le_bytes()).collect();
    let p = x.buffer(&given, 16).unwrap();
    let other = x.buffer(&[0; 4096], 16).unwrap();
    let mut args = vec![p.clone(), other.clone(), other, Val::i32(0)];
    if k.is_grouped {
        args.push(Val::i32(0));
    }
    match x.call(id, &args) {
        Outcome::Returned(_) => Ok(Said::Shown),
        Outcome::Trapped(TrapCode::Unfit, _) => Ok(Said::Asked),
        other => Err(format!("ends with {other:?}\n{done}")),
    }
}

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

#[test]
fn runs_told_apart_never_write_one_place() {
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 20000));
    let next = AtomicU64::new(first);
    let counts: [AtomicU64; 6] = Default::default();
    let failed: Mutex<Vec<String>> = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            s.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Relaxed);
                    if seed >= first + count || failed.lock().unwrap().len() >= 5 {
                        return;
                    }
                    let k = generate(seed);
                    let met = meets(&k);
                    let said = std::panic::catch_unwind(|| told(&k)).unwrap_or_else(|_| Err("panics".into()));
                    match said {
                        Ok(said) => {
                            counts[said as usize * 2 + met.is_some() as usize].fetch_add(1, Relaxed);
                            if let Some((at, a, b)) = met.filter(|_| said == Said::Shown) {
                                failed.lock().unwrap().push(format!("seed {seed}: runs {a} and {b} write place {at}"));
                            }
                            if setting("FUZZ_SHOW", 0) == 1 && met.is_none() && said != Said::Shown {
                                println!("seed {seed}: {said:?}\n{k:?}");
                            }
                        }
                        Err(e) => failed.lock().unwrap().push(format!("seed {seed}: {e}")),
                    }
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    let [shown, _, asked, stopped, refused, right] = counts.map(|c| c.into_inner());
    println!("apart: {shown} shown, {asked} stopped at run time, {refused} refused; not apart: {stopped} stopped, {right} refused");
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(shown * 10 > count, "only {shown} of {count} are shown to be apart");
}

#[test]
#[ignore = "a tool that shows something"]
fn one_kernel() {
    let k = generate(setting("FUZZ_FIRST", 0));
    let (m, id, inputs) = module(&k);
    println!("{k:#?}\n{}\n{:?}", m, meets(&k));
    match joined(&m, id, &inputs, &|own, _| own, &Target::Direct { exact: true }, dream_gpu::Fails::Tells) {
        Ok(m) => println!("{m}"),
        Err(e) => println!("{}", e.message),
    }
}
