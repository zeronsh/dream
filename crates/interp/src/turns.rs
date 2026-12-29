use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const MEMORY: usize = 1024;
const OUT: i32 = 768;
const SLOT: u32 = 384;
const DEEPEST: usize = 3;
const MOST_TURNS: usize = 9;
const PURE: [BinOp; 13] = [BinOp::Add, BinOp::Add, BinOp::Sub, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::UMin, BinOp::SMax, BinOp::Shl, BinOp::LShr, BinOp::AShr];
const DIVIDE: [BinOp; 4] = [BinOp::UDiv, BinOp::URem, BinOp::SDiv, BinOp::SRem];
const TRAPPING: [CkOp; 6] = [CkOp::UAdd, CkOp::USub, CkOp::UMul, CkOp::SAdd, CkOp::SSub, CkOp::SMul];
const ASKED: [Cc; 10] = [Cc::Eq, Cc::Ne, Cc::Eq, Cc::Ne, Cc::Ult, Cc::Ule, Cc::Ugt, Cc::Slt, Cc::Sge, Cc::Sgt];
const NUMBERS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];

struct Label {
    block: Block,
    carried: Vec<bool>,
}

struct Gen<'a, 'b> {
    b: &'b mut Builder<'a>,
    r: Rng,
    tys: Vec<Type>,
    vars: Vec<Value>,
    seen: Vec<Value>,
    counters: Vec<Value>,
    places: Vec<Value>,
    outer: Vec<Label>,
    left: i32,
    helpers: Vec<FuncId>,
    fixed: Vec<Value>,
    traps: bool,
    touches: bool,
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x7475_726e_73);
    let mut mem = vec![0u8; MEMORY];
    for word in mem.chunks_mut(8) {
        let v = match r.below(6) {
            0 => 0,
            1 => 1,
            2 => r.below(4) as u64,
            3 => r.below(12) as u64 * 0x0101_0101_0101_0101,
            4 => r.int(64),
            _ => (0..8).fold(0, |all, _| all << 8 | r.below(3) as u64),
        };
        word.copy_from_slice(&v.to_le_bytes());
    }
    let mut m = Module::default();
    let mut helpers = vec![];
    for (name, size) in [("helper", 14), ("alone", 7)] {
        if r.chance(35) {
            let params = vec![Param::new(Type::PTR), Param::new(Type::I64), Param::new(Type::I64)];
            helpers.push(define(&mut m, &mut r, name, params, vec![], size));
        }
    }
    let mut q = Param::new(Type::PTR);
    q.flags = Param::NONNULL;
    q.deref = MEMORY as u32;
    q.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let size = r.range(8, 45) as i32;
    let entry = define(&mut m, &mut r, "main", vec![q], helpers, size);
    Case { module: m, entry, mem }
}

fn define(m: &mut Module, r: &mut Rng, name: &str, params: Vec<Param>, helpers: Vec<FuncId>, left: i32) -> FuncId {
    let (is_main, touches) = (name == "main", name != "alone");
    let sig = Sig { params, rets: vec![Type::I64], errs: None, conv: Conv::Dream };
    let attrs = FuncAttrs { export: is_main, inline: if is_main || r.chance(55) { Inline::Never } else { FuncAttrs::default().inline }, ..FuncAttrs::default() };
    let mut f = Function { sig: sig.clone(), attrs, ..Function::default() };
    let mut b = Builder::start(&mut f);
    let given = b.param(0);
    let mut places = vec![given];
    if touches && r.chance(35) {
        let slot = b.slot(SLOT, 16);
        let at = b.ins(Inst::SlotAddr(slot, 0));
        let len = b.i64(SLOT as i64);
        b.emit(Inst::MemCopy(at, given, len, 3));
        places.push(at);
    }
    let tys: Vec<Type> = (0..r.range(3, 6)).map(|_| r.pick(&[Type::I64, Type::I64, Type::I32, Type::I8])).collect();
    let more: Vec<Value> = (1..b.f.sig.params.len()).map(|k| b.param(k)).collect();
    let traps = r.chance(if touches { 40 } else { 15 });
    let mut g = Gen { b: &mut b, r: Rng::new(r.next()), tys: tys.clone(), vars: vec![], seen: more.clone(), counters: vec![], places, outer: vec![], left, helpers, fixed: more, traps, touches };
    for ty in tys {
        let v = if !g.touches && g.r.chance(70) { let v = g.r.pick(&g.fixed.clone()); g.sized(v, ty) } else if !g.touches || g.r.chance(35) { g.small(ty) } else { let at = g.r.below(24) as i32 * 8; g.b.load(ty, given, at) };
        g.vars.push(v);
        g.fixed.push(v);
    }
    let is_open = g.body(0);
    if is_open {
        g.finish(given, is_main);
    }
    let id = m.declare(name, sig, attrs);
    m.define(id, f);
    id
}

impl Gen<'_, '_> {
    fn small(&mut self, ty: Type) -> Value {
        let v = match self.r.below(8) {
            0 => -1,
            1 => self.r.int(ty.scalar_bits()) as i64,
            _ => self.r.below(5) as i64,
        };
        self.b.iconst(ty, v)
    }
    fn sized(&mut self, v: Value, to: Type) -> Value {
        let from = self.b.f.ty(v);
        if from == to {
            return v;
        }
        if to.scalar_bits() < from.scalar_bits() {
            return self.b.cast(CastOp::Trunc, to, v);
        }
        let op = if from == Type::B1 || self.r.chance(60) { CastOp::Zext } else { CastOp::Sext };
        self.b.cast(op, to, v)
    }
    fn value(&mut self, ty: Type) -> Value {
        let v = match self.r.below(20) {
            0..=3 => return self.small(ty),
            4..=8 if !self.seen.is_empty() => {
                let from = self.seen.len().saturating_sub(6);
                self.seen[from + self.r.below(self.seen.len() - from)]
            }
            _ => self.r.pick(&self.vars.clone()),
        };
        self.sized(v, ty)
    }
    fn question(&mut self) -> Value {
        let ty = self.r.pick(&NUMBERS);
        let x = self.value(ty);
        let y = if self.r.chance(60) { self.small(ty) } else { self.value(ty) };
        let c = self.b.cmp(self.r.pick(&ASKED), x, y);
        if !self.r.chance(12) {
            return c;
        }
        let (x, y) = (self.value(ty), self.small(ty));
        let d = self.b.cmp(self.r.pick(&ASKED), x, y);
        self.b.bin(self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]), c, d)
    }
    fn place(&mut self, ty: Type) -> Value {
        let index = if !self.counters.is_empty() && self.r.chance(70) {
            let c = self.r.pick(&self.counters.clone());
            if self.b.f.ty(c) == Type::I64 { c } else { self.b.cast(CastOp::Zext, Type::I64, c) }
        } else {
            let v = self.value(Type::I64);
            let mask = self.b.i64(self.r.pick(&[1, 3, 7, 15]));
            self.b.bin(BinOp::And, v, mask)
        };
        let base = self.r.pick(&self.places.clone());
        let bytes = ty.bytes();
        let more = self.r.below(3) as i32 * bytes as i32;
        self.b.addr(base, index, bytes, more)
    }
    fn set(&mut self, k: usize, v: Value) {
        let v = self.sized(v, self.tys[k]);
        self.vars[k] = v;
        if self.r.chance(40) {
            self.seen.push(v);
        }
    }

    fn label(&mut self, all: bool) -> Label {
        let block = self.b.block();
        let carried: Vec<bool> = self.tys.iter().map(|_| all || self.r.chance(65)).collect();
        for (ty, is) in self.tys.clone().into_iter().zip(&carried) {
            if *is {
                self.b.f.add_param(block, ty);
            }
        }
        Label { block, carried }
    }
    fn handed(&self, carried: &[bool]) -> Vec<Value> {
        self.vars.iter().zip(carried).filter(|x| *x.1).map(|x| *x.0).collect()
    }
    fn go(&mut self, l: &Label) {
        let args = self.handed(&l.carried);
        self.b.jump(l.block, &args);
    }
    fn enter(&mut self, l: &Label, known: &[Value], seen: usize, counters: usize) {
        self.b.switch_to(l.block);
        let mut params = self.b.f.blocks[l.block].params.clone().into_iter();
        self.vars = known.iter().zip(&l.carried).map(|(v, is)| if *is { params.next().unwrap() } else { *v }).collect();
        self.seen.truncate(seen);
        self.counters.truncate(counters);
    }

    fn body(&mut self, depth: usize) -> bool {
        for _ in 0..self.r.range(1, if depth == 0 { 8 } else { 5 }) {
            self.left -= 1;
            if self.left < 0 {
                break;
            }
            let k = self.r.below(self.tys.len());
            let ty = self.tys[k];
            let (deeper, touching) = (usize::from(depth < DEEPEST), usize::from(self.touches));
            match self.r.weighted(&[26, 12, 8, 10, 8, 11 * touching, 13 * touching, 12, 6, 16 * deeper, 7, 5 * deeper * touching, 4 * deeper, 2 * touching, 3 * touching, 2 * touching, 4 * usize::from(!self.counters.is_empty()), 5 * touching, 3 * touching, 2 * touching, 5 * deeper * touching]) {
                0 => {
                    let (x, y) = (self.value(ty), self.value(ty));
                    let v = self.b.bin(self.r.pick(&PURE), x, y);
                    self.set(k, v);
                }
                1 => {
                    let from = self.r.below(self.tys.len());
                    let old = self.vars[k];
                    self.set(k, self.vars[from]);
                    if self.r.chance(40) {
                        self.set(from, old);
                    }
                }
                2 => {
                    let c = self.question();
                    let (x, y) = (self.value(ty), self.value(ty));
                    let v = self.b.ins(Inst::Select(c, x, y));
                    self.set(k, v);
                }
                3 => self.behind_a_question(k, ty),
                4 if self.traps => {
                    let (x, y) = (self.value(ty), self.small(ty));
                    let v = self.b.ins(Inst::Ck(self.r.pick(&TRAPPING), x, y));
                    self.set(k, v);
                }
                4 => {
                    let v = self.question();
                    self.set(k, v);
                }
                5 => {
                    let ty = self.r.pick(&NUMBERS);
                    let at = self.place(ty);
                    let v = self.b.load(ty, at, 0);
                    self.set(k, v);
                }
                6 => {
                    let ty = self.r.pick(&NUMBERS);
                    let v = self.value(ty);
                    let at = self.place(ty);
                    self.b.store(v, at, 0);
                }
                7 if !self.arms(depth) => return false,
                8 if !self.meet(depth) => return false,
                9 => self.turns(depth),
                10 if !self.helpers.is_empty() => {
                    let args = [self.places[0], self.given(), self.given()];
                    let to = self.r.pick(&self.helpers.clone());
                    let v = self.b.call(Callee::Func(to), &[Type::I64], &args)[0];
                    self.set(k, v);
                }
                11 => self.scans(depth),
                12 => self.states(),
                13 => self.neighbours(),
                14 => self.record(k),
                15 => self.long_record(k),
                16 => self.in_turn(k),
                17 => self.floats(k),
                18 => self.sums(k),
                19 => self.lanes(),
                20 => self.counted(),
                _ => {}
            }
        }
        true
    }

    fn given(&mut self) -> Value {
        match self.r.below(10) {
            0..=2 => self.small(Type::I64),
            3..=7 => {
                let v = self.r.pick(&self.fixed.clone());
                self.sized(v, Type::I64)
            }
            _ => self.value(Type::I64),
        }
    }

    fn scans(&mut self, depth: usize) {
        let base = self.r.pick(&self.places.clone());
        let ty = self.r.pick(&[Type::I8, Type::I8, Type::I8, Type::I32, Type::I64]);
        let n = if self.r.chance(50) { self.how_many(Type::I64) } else { self.b.i64(self.r.range(4, 24) as i64) };
        let mut at = self.b.i64(0);
        let usual = self.r.below(4) as i64;
        let (seen, counters) = (self.seen.len(), self.counters.len());
        for _ in 0..self.r.range(1, 4) {
            let looks_first = self.r.chance(25);
            let (head, look, body, exit) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
            let types: Vec<Type> = std::iter::once(Type::I64).chain(self.tys.clone()).collect();
            let of_head: Vec<Value> = types.iter().map(|t| self.b.f.add_param(head, *t)).collect();
            let of_exit: Vec<Value> = types.iter().map(|t| self.b.f.add_param(exit, *t)).collect();
            let start: Vec<Value> = std::iter::once(at).chain(self.vars.iter().copied()).collect();
            self.b.jump(head, &start);
            self.b.switch_to(head);
            let here = of_head[0];
            self.vars = of_head[1..].to_vec();
            if self.r.chance(30) {
                self.of_the_turn(here);
            }
            let c = self.within(here, n);
            let out: Vec<Value> = std::iter::once(here).chain(self.vars.iter().copied()).collect();
            self.b.br(c, look, &[], exit, &out);
            self.b.switch_to(look);
            if self.r.chance(30) {
                self.of_the_turn(here);
            }
            let q = self.letter(base, ty, here, usual);
            let out: Vec<Value> = std::iter::once(here).chain(self.vars.iter().copied()).collect();
            self.b.br(q, body, &[], exit, &out);
            self.b.switch_to(body);
            self.seen.push(here);
            self.counters.push(here);
            let known = self.vars.clone();
            for _ in 0..self.r.below(3) {
                self.of_the_turn(here);
            }
            if self.r.chance(25) {
                self.near(base, ty, here, usual);
            }
            if depth + 1 < DEEPEST && self.r.chance(15) {
                let next = self.label(true);
                self.outer.push(Label { block: next.block, carried: next.carried.clone() });
                if self.body(depth + 2) {
                    self.go(&next);
                }
                self.outer.pop();
                let (seen, counters) = (self.seen.len().min(seen + 1), self.counters.len().min(counters + 1));
                self.enter(&next, &known, seen, counters);
            }
            let one = self.b.i64(1);
            let after = self.b.bin(BinOp::Add, here, one);
            let args: Vec<Value> = std::iter::once(after).chain(self.vars.iter().copied()).collect();
            if looks_first {
                let c = self.within(after, n);
                let again = self.b.block();
                self.b.br(c, again, &[], exit, &args);
                self.b.switch_to(again);
                let q = self.letter(base, ty, after, usual);
                if self.r.chance(40) {
                    let written = self.b.block();
                    self.b.br(q, written, &[], exit, &args);
                    self.b.switch_to(written);
                    self.near(base, ty, after, usual);
                    self.b.jump(head, &args);
                } else {
                    self.b.br(q, head, &args, exit, &args);
                }
            } else {
                self.b.jump(head, &args);
            }
            self.b.switch_to(exit);
            self.seen.truncate(seen);
            self.counters.truncate(counters);
            at = of_exit[0];
            self.vars = of_exit[1..].to_vec();
            self.seen.push(at);
            if self.r.chance(15) {
                self.near(base, ty, at, usual);
            }
        }
        let (inside, after) = (self.b.block(), self.label(true));
        let out = self.handed(&after.carried);
        let c = self.within(at, n);
        self.b.br(c, inside, &[], after.block, &out);
        self.b.switch_to(inside);
        let q = self.letter(base, ty, at, usual);
        let v = self.sized(q, Type::I64);
        let known = self.vars.clone();
        self.set(0, v);
        self.go(&after);
        let seen = self.seen.len().min(seen + 1);
        self.enter(&after, &known, seen, counters);
    }
    fn near(&mut self, base: Value, ty: Type, at: Value, usual: i64) {
        let k = usual + self.r.below(2) as i64;
        let v = if self.r.chance(40) { self.sized(at, ty) } else { self.b.iconst(ty, k) };
        let to = if self.r.chance(30) { self.place(ty) } else { self.b.addr(base, at, ty.bytes(), self.r.pick(&[0, 0, 1, 2]) * ty.bytes() as i32) };
        self.b.store(v, to, 0);
    }
    fn within(&mut self, at: Value, n: Value) -> Value {
        if self.r.chance(80) { self.b.cmp(Cc::Ult, at, n) } else { self.b.cmp(Cc::Ugt, n, at) }
    }
    fn letter(&mut self, base: Value, ty: Type, at: Value, usual: i64) -> Value {
        let p = self.b.addr(base, at, ty.bytes(), 0);
        let v = self.b.load(ty, p, 0);
        let k = if self.r.chance(70) { usual } else { self.r.below(4) as i64 };
        let k = self.b.iconst(ty, k);
        self.b.cmp(self.r.pick(&[Cc::Eq, Cc::Eq, Cc::Ne, Cc::Ule, Cc::Ugt]), v, k)
    }
    fn of_the_turn(&mut self, at: Value) {
        let k = self.r.below(self.tys.len());
        let from = self.r.below(self.tys.len());
        let v = self.sized(self.vars[from], self.tys[k]);
        let more = if self.r.chance(60) { self.sized(at, self.tys[k]) } else { self.small(self.tys[k]) };
        let v = match self.r.below(4) {
            0 => v,
            1 => more,
            2 => self.b.bin(BinOp::Add, v, more),
            _ => {
                let three = self.b.iconst(self.tys[k], 3);
                let v = self.b.bin(BinOp::Mul, v, three);
                self.b.bin(BinOp::Add, v, more)
            }
        };
        self.vars[k] = v;
    }

    fn states(&mut self) {
        let n = self.how_many(Type::I64);
        let (zero, one) = (self.b.i64(0), self.b.i64(1));
        let state = Type::I32;
        let [head, inside, exit] = [0; 3].map(|_| self.b.block());
        let (left, right, meets) = (self.b.block(), self.b.block(), self.b.block());
        let types: Vec<Type> = [Type::I64, state].into_iter().chain(self.tys.clone()).collect();
        let of_head: Vec<Value> = types.iter().map(|t| self.b.f.add_param(head, *t)).collect();
        let k = self.r.below(self.tys.len());
        let v = self.b.f.add_param(meets, self.tys[k]);
        let begun = self.b.iconst(state, self.r.below(3) as i64);
        let start: Vec<Value> = [zero, begun].into_iter().chain(self.vars.iter().copied()).collect();
        let outside = self.vars.clone();
        self.b.jump(head, &start);
        self.b.switch_to(head);
        let (at, now) = (of_head[0], of_head[1]);
        let of_vars = of_head[2..].to_vec();
        let c = self.b.cmp(Cc::Ult, at, n);
        self.b.br(c, inside, &[], exit, &[]);
        self.b.switch_to(inside);
        let key = self.b.iconst(state, self.r.below(3) as i64);
        let q = self.b.cmp(self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Ult]), now, key);
        let mut among = of_vars.clone();
        among.extend(&outside);
        let arm = |g: &mut Self| {
            let (x, y) = (g.r.pick(&among), g.r.pick(&among));
            let (x, y) = (g.sized(x, g.tys[k]), g.sized(y, g.tys[k]));
            if g.r.chance(30) { x } else { g.b.bin(g.r.pick(&PURE), x, y) }
        };
        if self.r.chance(70) {
            self.b.br(q, left, &[], right, &[]);
            for b in [left, right] {
                self.b.switch_to(b);
                let v = arm(self);
                self.b.jump(meets, &[v]);
            }
        } else {
            let other = self.r.pick(&of_vars);
            let other = self.sized(other, self.tys[k]);
            self.b.br(q, left, &[], meets, &[other]);
            self.b.switch_to(left);
            let v = arm(self);
            self.b.jump(meets, &[v]);
            self.b.switch_to(right);
            self.b.term(Term::Unreachable);
        }
        self.b.switch_to(meets);
        self.vars.clone_from(&of_vars);
        let mut after = of_vars.clone();
        let sum = self.b.bin(BinOp::Xor, v, of_vars[k]);
        after[k] = if self.r.chance(60) { v } else { sum };
        if self.touches && self.r.chance(50) {
            self.b.store(v, self.places[0], OUT - 16);
        }
        let next = self.b.bin(BinOp::Add, at, one);
        let ways = 1 + self.r.below(3);
        for _ in 0..ways {
            let (yes, no) = (self.b.block(), self.b.block());
            let q = self.question();
            self.b.br(q, yes, &[], no, &[]);
            self.b.switch_to(yes);
            let told = if self.r.chance(65) { self.b.iconst(state, self.r.below(3) as i64) } else { now };
            let args: Vec<Value> = [next, told].into_iter().chain(if self.r.chance(50) { of_vars.clone() } else { after.clone() }).collect();
            self.b.jump(head, &args);
            self.b.switch_to(no);
        }
        let told = if self.r.chance(50) { self.b.iconst(state, self.r.below(3) as i64) } else { now };
        let args: Vec<Value> = [next, told].into_iter().chain(after).collect();
        self.b.jump(head, &args);
        self.b.switch_to(exit);
        self.vars = of_vars;
        self.seen.push(now);
    }

    fn neighbours(&mut self) {
        let ty = self.r.pick(&NUMBERS);
        let many = self.r.pick(&[4, 8, 4, 16]);
        let bytes = ty.bytes() as i32;
        let (from, to) = (self.r.pick(&self.places.clone()), self.r.pick(&self.places.clone()));
        let (x, y, z) = (0, self.r.below(9) as i32 * bytes, 192 + self.r.below(3) as i32 * bytes);
        let op = self.r.pick(&PURE[..10]);
        let same = self.value(ty);
        let is_same = self.r.chance(30);
        let other = self.r.below(many * 6);
        let at_once = self.r.chance(50);
        let mut made = vec![];
        for k in 0..many {
            let at = k as i32 * bytes;
            let a = self.b.load(ty, from, x + at);
            let b = if is_same { same } else { self.b.load(ty, from, y + at) };
            let op = if k == other { BinOp::Sub } else { op };
            let v = self.b.bin(op, a, b);
            if at_once {
                self.b.store(v, to, z + at);
            }
            made.push(v);
        }
        if !at_once {
            for (k, v) in made.into_iter().enumerate() {
                self.b.store(v, to, z + k as i32 * bytes);
            }
        }
    }

    fn record(&mut self, k: usize) {
        let size = 8 * self.r.range(1, 7) as u32;
        let [one, other] = [0; 2].map(|_| {
            let slot = self.b.slot(size, 8);
            self.b.ins(Inst::SlotAddr(slot, 0))
        });
        for word in 0..size as i32 / 8 {
            let ty = if self.r.chance(50) { Type::I64 } else { self.r.pick(&NUMBERS) };
            let bytes = ty.bytes() as i32;
            for part in 0..8 / bytes {
                let v = self.value(ty);
                self.b.store(v, one, word * 8 + part * bytes);
            }
        }
        if self.r.chance(35) {
            let start = self.r.below(size as usize / 8) as i32 * 8;
            let from = self.b.addr(one, Value::NONE, 1, start);
            let len = self.b.i64((size as i32 - start) as i64);
            let to = if self.r.chance(50) { self.places[0] } else { other };
            self.b.emit(Inst::MemCopy(to, from, len, 3));
            let index = self.value(Type::I64);
            let mask = self.b.i64(7);
            let index = self.b.bin(BinOp::And, index, mask);
            let at = self.b.addr(one, index, 1, 0);
            let v = self.b.load(Type::I8, at, 0);
            self.set(k, v);
        }
        let len = self.b.i64(size as i64);
        self.b.emit(Inst::MemCopy(other, one, len, 3));
        if self.r.chance(60) {
            let ty = self.r.pick(&NUMBERS);
            let at = self.r.below((size / ty.bytes()) as usize) as i32 * ty.bytes() as i32;
            let v = self.value(ty);
            let to = self.r.pick(&[one, other]);
            self.b.store(v, to, at);
        }
        if self.r.chance(40) {
            let from = self.r.below((size / 8) as usize) as u32;
            let part = self.b.i64((size - from * 8) as i64);
            self.b.emit(Inst::MemCopy(self.places[0], other, part, 3));
        }
        if self.r.chance(30) {
            self.b.emit(Inst::MemCopy(one, other, len, 3));
        }
        let ty = self.r.pick(&NUMBERS);
        let at = self.r.below((size / ty.bytes()) as usize) as i32 * ty.bytes() as i32;
        let v = self.b.load(ty, other, at);
        self.set(k, v);
        let ty = self.r.pick(&NUMBERS);
        let at = self.r.below((size / ty.bytes()) as usize) as i32 * ty.bytes() as i32;
        let v = self.b.load(ty, one, at);
        self.seen.push(v);
    }

    fn long_record(&mut self, k: usize) {
        let size = 8 * self.r.range(15, 41) as u32;
        let slot = self.b.slot(size, 8);
        let at = self.b.ins(Inst::SlotAddr(slot, 0));
        let from = self.r.below(3) as i32 * 8;
        let len = self.b.i64((size as i32 - from) as i64);
        let is_filled = self.r.chance(50);
        if is_filled {
            let some = self.value(Type::I64);
            let mut to = 0;
            while to < size as i32 {
                let is_short = self.r.chance(10);
                for part in 0..1 + is_short as i32 {
                    let v = if self.r.chance(40) { some } else { self.small(Type::I64) };
                    let v = if is_short { self.sized(v, Type::I32) } else { v };
                    self.b.store(v, at, to + 4 * part);
                }
                to += 8;
            }
            if self.r.chance(20) {
                let v = self.value(Type::I16);
                let to = self.r.below(size as usize / 2) as i32 * 2;
                self.b.store(v, at, to);
            }
            let start = self.b.ins(Inst::SlotAddr(slot, from));
            self.b.emit(Inst::MemCopy(self.places[0], start, len, 3));
        } else {
            let whole = self.b.i64(size as i64);
            self.b.emit(Inst::MemCopy(at, self.places[0], whole, 3));
        }
        if self.r.chance(30) {
            let words = self.r.range(1, 5) as i32;
            let start = self.r.below((size / 8 - 4) as usize) as i32 * 8;
            let part = self.b.ins(Inst::SlotAddr(slot, start));
            let len = self.b.i64(8 * words as i64);
            if self.r.chance(50) {
                let byte = self.value(Type::I8);
                self.b.emit(Inst::MemSet(part, byte, len, 3));
            } else {
                self.b.emit(Inst::MemCopy(self.places[0], part, len, 3));
            }
        }
        if !is_filled || self.r.chance(20) {
            for _ in 0..self.r.range(1, 5) {
                let ty = self.r.pick(&NUMBERS);
                let from = self.r.below((size / ty.bytes()) as usize) as i32 * ty.bytes() as i32;
                if self.r.chance(20) {
                    let v = self.value(ty);
                    self.b.store(v, at, from);
                } else {
                    let v = self.b.load(ty, at, from);
                    self.seen.push(v);
                    self.set(k, v);
                }
            }
        }
    }

    fn in_turn(&mut self, k: usize) {
        let c = self.r.pick(&self.counters.clone());
        let ty = self.b.f.ty(c);
        let factor = self.b.iconst(ty, self.r.pick(&[1, 1, 1, 2, 3, -1]));
        let more = self.b.iconst(ty, self.r.below(4) as i64);
        let of = self.b.bin(BinOp::Mul, c, factor);
        let of = if self.r.chance(50) { self.b.bin(BinOp::Add, of, more) } else { c };
        let mask = self.b.iconst(ty, self.r.pick(&[1, 1, 3, 2, 7, 4, 5]));
        let low = if self.r.chance(25) { self.b.cast(CastOp::Trunc, Type::B1, of) } else { self.b.bin(BinOp::And, of, mask) };
        if self.b.f.ty(low) == Type::B1 || self.r.chance(30) {
            return self.set(k, low);
        }
        let key = self.b.iconst(ty, self.r.below(4) as i64);
        let q = self.b.cmp(self.r.pick(&[Cc::Eq, Cc::Ne]), low, key);
        let ty = self.tys[k];
        let (x, y) = (self.value(ty), self.value(ty));
        let v = self.b.ins(Inst::Select(q, x, y));
        self.set(k, v);
    }

    fn counted(&mut self) {
        let ty = self.r.pick(&[Type::I64, Type::I64, Type::I32]);
        let from = self.b.load(ty, self.places[0], self.r.below(24) as i32 * 8);
        let mask = self.b.iconst(ty, self.r.pick(&[63, 31, 127]));
        let n = self.b.bin(BinOp::And, from, mask);
        let n = if self.r.chance(70) { let more = self.b.iconst(ty, self.r.range(4, 24) as i64); self.b.bin(BinOp::Add, n, more) } else { n };
        let step = self.r.pick(&[1, 1, 1, 2, 3, 4]);
        let first = self.b.iconst(ty, self.r.pick(&[0, 0, 0, 1, 2, 5]));
        let (head, inside, exit) = (self.b.block(), self.b.block(), self.b.block());
        let types: Vec<Type> = std::iter::once(ty).chain(self.tys.clone()).collect();
        let of_head: Vec<Value> = types.iter().map(|t| self.b.f.add_param(head, *t)).collect();
        let start: Vec<Value> = std::iter::once(first).chain(self.vars.iter().copied()).collect();
        self.b.jump(head, &start);
        self.b.switch_to(head);
        let c = self.b.cmp(Cc::Ult, of_head[0], n);
        self.b.br(c, inside, &[], exit, &[]);
        self.b.switch_to(inside);
        self.vars = of_head[1..].to_vec();
        let seen = self.seen.len();
        let counters = std::mem::replace(&mut self.counters, vec![of_head[0]]);
        for _ in 0..self.r.range(1, 4) {
            let k = self.r.below(self.tys.len());
            if self.r.chance(65) {
                let old = self.vars[k];
                self.in_turn(k);
                if self.r.chance(70) {
                    let three = self.b.iconst(self.tys[k], 3);
                    let old = self.b.bin(BinOp::Mul, old, three);
                    self.vars[k] = self.b.bin(BinOp::Add, old, self.vars[k]);
                }
            } else {
                self.of_the_turn(of_head[0]);
            }
        }
        if self.r.chance(30) {
            let mask = self.b.iconst(ty, 31);
            let at = self.b.bin(BinOp::And, of_head[0], mask);
            let at = self.sized(at, Type::I64);
            let p = self.b.addr(self.places[0], at, 8, OUT - 512);
            let v = self.sized(self.vars[0], Type::I64);
            self.b.store(v, p, 0);
        }
        let step = self.b.iconst(ty, step);
        let next = self.b.bin(BinOp::Add, of_head[0], step);
        let args: Vec<Value> = std::iter::once(next).chain(self.vars.iter().copied()).collect();
        self.b.jump(head, &args);
        self.b.switch_to(exit);
        self.seen.truncate(seen);
        self.counters = counters;
        self.vars = of_head[1..].to_vec();
        self.seen.push(of_head[0]);
    }

    fn sums(&mut self, k: usize) {
        let ty = self.r.pick(&NUMBERS);
        let op = self.r.pick(&[BinOp::Add, BinOp::Add, BinOp::Xor, BinOp::Mul, BinOp::Or]);
        let at = self.place(ty);
        let bytes = ty.bytes() as i32;
        let mut terms: Vec<Value> = (0..self.r.range(1, 4)).map(|k| self.b.load(ty, at, k as i32 * bytes)).collect();
        let many = terms.len();
        for _ in 0..self.r.range(1, 4) {
            let v = self.value(ty);
            let to = self.r.below(terms.len() + 1);
            terms.insert(to, v);
        }
        let mut sum = terms[0];
        for v in &terms[1..] {
            let (x, y) = if self.r.chance(50) { (sum, *v) } else { (*v, sum) };
            sum = self.b.bin(op, x, y);
        }
        for _ in 0..self.r.range(1, 3) {
            let to = self.r.below(many) as i32 * bytes;
            self.b.store(sum, at, to);
        }
        self.set(k, sum);
    }

    fn lanes(&mut self) {
        let (ty, lanes) = self.r.pick(&[(Type::I32, 4), (Type::I8, 16), (Type::I16, 8), (Type::I32, 8), (Type::I64, 2)]);
        let vector = ty.vec(lanes);
        let given = self.places[0];
        let mut all: Vec<Value> = (0..2).map(|_| self.r.below(12) as i32 * 8).map(|at| self.b.ins(Inst::Load(vector, given, at, Mem::align(8)))).collect();
        for _ in 0..self.r.range(1, 4) {
            let (x, y) = (self.r.pick(&all), self.r.pick(&all));
            let v = if self.r.chance(35) {
                self.b.bin(self.r.pick(&PURE[..8]), x, y)
            } else {
                let c = self.b.cmp(self.r.pick(&ASKED), x, y);
                let (a, b) = match self.r.below(5) {
                    0 | 1 => (x, y),
                    2 | 3 => (y, x),
                    _ => (self.r.pick(&all), self.r.pick(&all)),
                };
                self.b.ins(Inst::Select(c, a, b))
            };
            all.push(v);
        }
        self.b.emit(Inst::Store(all[all.len() - 1], given, 512, Mem::align(8)));
    }

    fn floats(&mut self, k: usize) {
        let ty = self.r.pick(&[Type::F64, Type::F64, Type::F32]);
        let given = self.places[0];
        let mut all = vec![];
        for _ in 0..3 {
            let v = match self.r.below(4) {
                0 => {
                    let bits: f64 = self.r.pick(&[0.0, -0.0, -0.0, 1.0, 2.5, -1.0]);
                    self.b.ins(Inst::Fconst(ty, if ty == Type::F64 { bits.to_bits() } else { (bits as f32).to_bits() as u64 }))
                }
                1 => {
                    let v = self.value(Type::I32);
                    self.b.cast(CastOp::SiToFp, ty, v)
                }
                _ => {
                    let at = self.r.below(24) as i32 * 8;
                    self.b.load(ty, given, at)
                }
            };
            all.push(v);
        }
        let mut asked = None;
        for _ in 0..self.r.range(1, 6) {
            let from = all.len().saturating_sub(4);
            let one = |g: &mut Self| all[from + g.r.below(all.len() - from)];
            let (x, y) = (one(self), one(self));
            let v = match self.r.below(7) {
                0 => self.b.ins(Inst::Un(UnOp::FNeg, x)),
                1 => {
                    let zero = self.b.ins(Inst::Fconst(ty, 0));
                    let v = self.b.bin(BinOp::FSub, zero, x);
                    let k = if ty == Type::F64 { self.r.pick(&[-0.0f64, 0.0, 1.0]).to_bits() } else { self.r.pick(&[-0.0f32, 0.0, 1.0]).to_bits() as u64 };
                    let k = self.b.ins(Inst::Fconst(ty, k));
                    if self.r.chance(50) { self.b.bin(BinOp::FAdd, v, k) } else { v }
                }
                2 => self.b.bin(BinOp::FAdd, x, y),
                3 => self.b.bin(BinOp::FSub, x, y),
                4 => self.b.bin(BinOp::FMul, x, y),
                _ => {
                    let mut c = self.b.ins(Inst::Fcmp(Fcc::Lt, x, y));
                    if self.r.chance(30) {
                        let d = self.question();
                        c = self.b.bin(BinOp::And, c, d);
                    }
                    let (a, b) = if self.r.chance(60) { (x, y) } else { (y, x) };
                    asked = Some(b);
                    self.b.ins(Inst::Select(c, a, b))
                }
            };
            all.push(v);
        }
        let last = all.len() - 1;
        let (x, y) = (all[last], all[last - 1 - self.r.below(2)]);
        let y = asked.filter(|_| self.r.chance(70)).unwrap_or(y);
        let (x, y) = if self.r.chance(80) { (x, y) } else { (y, x) };
        let c = self.b.ins(Inst::Fcmp(self.r.pick(&[Fcc::Lt, Fcc::Lt, Fcc::Le, Fcc::Eq, Fcc::Ne]), x, y));
        self.set(k, c);
        self.b.store(x, given, OUT - 24);
    }

    fn behind_a_question(&mut self, k: usize, ty: Type) {
        let (x, y) = (self.value(ty), self.value(ty));
        let (inside, after) = (self.b.block(), self.b.block());
        let v = self.b.f.add_param(after, ty);
        let other = self.value(ty);
        let is_division = self.r.chance(60);
        let ok = if is_division {
            let zero = self.b.iconst(ty, 0);
            self.b.cmp(Cc::Ne, y, zero)
        } else {
            self.b.cmp(Cc::Ule, y, x)
        };
        self.b.br(ok, inside, &[], after, &[other]);
        self.b.switch_to(inside);
        let made = if !is_division {
            self.b.ins(Inst::Ck(CkOp::USub, x, y))
        } else {
            let op = self.r.pick(&DIVIDE);
            let y = if matches!(op, BinOp::SDiv | BinOp::SRem) {
                let low = self.b.iconst(ty, 0x7f);
                let one = self.b.iconst(ty, 1);
                let y = self.b.bin(BinOp::And, y, low);
                self.b.bin(BinOp::Or, y, one)
            } else {
                y
            };
            self.b.bin(op, x, y)
        };
        self.b.jump(after, &[made]);
        self.b.switch_to(after);
        self.set(k, v);
    }

    fn leaves(&mut self) -> bool {
        if self.outer.is_empty() || !self.r.chance(35) {
            return false;
        }
        let k = self.outer.len() - 1 - self.r.below(self.outer.len().min(3));
        let l = Label { block: self.outer[k].block, carried: self.outer[k].carried.clone() };
        self.go(&l);
        true
    }

    fn arms(&mut self, depth: usize) -> bool {
        let c = self.question();
        let (then, els) = (self.b.block(), self.b.block());
        let after = self.label(false);
        let (known, seen, counters) = (self.vars.clone(), self.seen.len(), self.counters.len());
        let has_two = self.r.chance(50);
        if has_two {
            self.b.br(c, then, &[], els, &[]);
        } else {
            let args = self.handed(&after.carried);
            self.b.br(c, then, &[], after.block, &args);
        }
        let mut is_reached = !has_two;
        for (k, arm) in [then, els].into_iter().take(1 + has_two as usize).enumerate() {
            self.b.switch_to(arm);
            self.vars.clone_from(&known);
            self.seen.truncate(seen);
            self.counters.truncate(counters);
            let is_open = self.r.chance(15) && k == 0 || self.body(depth + 1);
            if is_open && !self.leaves() {
                self.go(&after);
                is_reached = true;
            }
        }
        if !is_reached {
            self.b.switch_to(after.block);
            self.b.term(Term::Unreachable);
            return false;
        }
        self.enter(&after, &known, seen, counters);
        true
    }

    fn one_arm(&mut self, depth: usize) {
        let ty = self.r.pick(&NUMBERS);
        let val = self.value(ty);
        let (arm, below, after) = (self.b.block(), self.b.block(), self.label(false));
        let (known, seen, counters) = (self.vars.clone(), self.seen.len(), self.counters.len());
        let first = self.r.pick(&[0, 0, 0, 1, -1]);
        let apart = if self.r.chance(80) { 1 } else { 2 };
        let to = self.b.target(arm, &[]);
        let cases = (0..self.r.range(2, 5) as i64).map(|k| (first + k * apart, to)).collect::<Vec<_>>();
        let args = self.handed(&after.carried);
        let default = self.b.target(after.block, &args);
        let cases = self.b.f.cases.extend(cases);
        self.b.term(Term::Switch { val, cases, default });
        self.b.switch_to(arm);
        let k = self.r.below(self.tys.len());
        let v = if self.r.chance(80) { self.small(self.tys[k]) } else { self.value(self.tys[k]) };
        self.seen.push(v);
        if self.r.chance(70) {
            self.vars[k] = v;
        }
        self.b.jump(below, &[]);
        self.b.switch_to(below);
        if self.body(depth + 1) && !self.leaves() {
            self.go(&after);
        }
        self.enter(&after, &known, seen, counters);
    }
    fn meet(&mut self, depth: usize) -> bool {
        if self.r.chance(25) {
            self.one_arm(depth);
            return true;
        }
        let ty = self.r.pick(&NUMBERS);
        let val = self.value(ty);
        let (shared, after) = (self.label(true), self.label(false));
        let (known, seen, counters) = (self.vars.clone(), self.seen.len(), self.counters.len());
        let first = self.b.block();
        let mut cases = vec![];
        for key in 0..self.r.range(1, 4) {
            let to = match self.r.below(3) {
                0 => self.b.target(first, &[]),
                _ => {
                    let k = self.r.below(self.tys.len());
                    self.vars.clone_from(&known);
                    self.vars[k] = self.vars_like(k);
                    let args = self.handed(&shared.carried);
                    self.b.target(shared.block, &args)
                }
            };
            cases.push((key as i64, to));
        }
        self.vars.clone_from(&known);
        let args = self.handed(&after.carried);
        let default = self.b.target(after.block, &args);
        let cases = self.b.f.cases.extend(cases);
        self.b.term(Term::Switch { val, cases, default });
        self.b.switch_to(first);
        if self.body(depth + 1) && !self.leaves() {
            let to = if self.r.chance(60) { &shared } else { &after };
            self.go(to);
        }
        self.enter(&shared, &known, seen, counters);
        if self.body(depth + 1) && !self.leaves() {
            self.go(&after);
        }
        self.enter(&after, &known, seen, counters);
        true
    }
    fn vars_like(&mut self, k: usize) -> Value {
        let all: Vec<Value> = (0..self.tys.len()).filter(|j| self.tys[*j] == self.tys[k]).map(|j| self.vars[j]).collect();
        self.r.pick(&all)
    }

    fn how_many(&mut self, ty: Type) -> Value {
        match self.r.below(10) {
            0 => self.b.iconst(ty, 0),
            1 | 2 => self.b.iconst(ty, 1),
            3 | 4 => self.b.iconst(ty, 2),
            5 => self.b.iconst(ty, self.r.range(3, MOST_TURNS) as i64),
            k => {
                let v = self.value(ty);
                let mask = self.b.iconst(ty, if self.r.chance(25) { 31 } else if k < 9 { 3 } else { 7 });
                self.b.bin(BinOp::And, v, mask)
            }
        }
    }

    fn turns(&mut self, depth: usize) {
        let ty = self.r.pick(&[Type::I64, Type::I64, Type::I32]);
        let mut n = self.how_many(ty);
        let goes_down = self.r.chance(20);
        let asks_at_the_end = self.r.chance(35);
        let has_two_entries = !asks_at_the_end && self.r.chance(6);
        if asks_at_the_end {
            let one = self.b.iconst(ty, 1);
            n = self.b.bin(BinOp::UMax, n, one);
        }
        let step = if goes_down { 1 } else { self.r.pick(&[1, 1, 1, 1, 2, 3]) };
        let zero = self.b.iconst(ty, 0);
        let first = if goes_down { n } else { zero };
        let (seen, counters) = (self.seen.len(), self.counters.len());
        let (head, body) = (self.b.block(), self.b.block());
        let of_head: Vec<Value> = std::iter::once(ty).chain(self.tys.clone()).map(|t| self.b.f.add_param(head, t)).collect();
        let of_body: Vec<Value> = if has_two_entries { std::iter::once(ty).chain(self.tys.clone()).map(|t| self.b.f.add_param(body, t)).collect() } else { vec![] };
        let start: Vec<Value> = std::iter::once(first).chain(self.vars.iter().copied()).collect();
        if has_two_entries {
            let c = self.question();
            let least = self.b.iconst(ty, 1);
            let begun: Vec<Value> = std::iter::once(if goes_down { least } else { first }).chain(self.vars.iter().rev().zip(self.tys.clone().iter().rev()).map(|x| *x.0).rev()).collect();
            self.b.br(c, head, &start, body, &begun);
        } else {
            self.b.jump(head, &start);
        }
        self.b.switch_to(head);
        let (exit, next) = (self.label(has_two_entries), self.label(has_two_entries));
        self.vars = of_head[1..].to_vec();
        let known = self.vars.clone();
        let goes_on = |g: &mut Self, at: Value| if goes_down { g.b.cmp(Cc::Ne, at, zero) } else { g.b.cmp(Cc::Ult, at, n) };
        if asks_at_the_end {
            self.b.jump(body, &[]);
        } else {
            if self.r.chance(15) {
                let k = self.r.below(self.tys.len());
                let v = self.value(self.tys[k]);
                self.set(k, v);
            }
            let c = goes_on(self, of_head[0]);
            let args = self.handed(&exit.carried);
            let to_body: Vec<Value> = if has_two_entries { std::iter::once(of_head[0]).chain(self.vars.iter().copied()).collect() } else { vec![] };
            self.b.br(c, body, &to_body, exit.block, &args);
        }
        self.b.switch_to(body);
        let at = if has_two_entries {
            self.vars = of_body[1..].to_vec();
            self.seen.truncate(seen);
            of_body[0]
        } else {
            of_head[0]
        };
        let (inside, of_inside) = (self.seen.len(), self.counters.len());
        self.seen.push(at);
        self.counters.push(at);
        if self.r.chance(40) {
            let k = self.r.below(self.tys.len());
            self.set(k, at);
        }
        self.outer.push(Label { block: exit.block, carried: exit.carried.clone() });
        self.outer.push(Label { block: next.block, carried: next.carried.clone() });
        if self.body(depth + 1) {
            self.go(&next);
        }
        self.outer.truncate(self.outer.len() - 2);
        let before = if has_two_entries { self.vars.clone() } else { known.clone() };
        self.enter(&next, &before, inside, of_inside);
        if !has_two_entries {
            self.seen.push(at);
        }
        let one = self.b.iconst(ty, step);
        let after = self.b.bin(if goes_down { BinOp::Sub } else { BinOp::Add }, at, one);
        if self.r.chance(20) {
            let k = self.r.below(self.tys.len());
            let v = self.r.pick(&[after, at]);
            self.set(k, v);
        }
        let args: Vec<Value> = std::iter::once(after).chain(self.vars.iter().copied()).collect();
        if asks_at_the_end {
            let c = goes_on(self, after);
            let out = self.handed(&exit.carried);
            self.b.br(c, head, &args, exit.block, &out);
        } else {
            self.b.jump(head, &args);
        }
        let before = if has_two_entries { self.vars.clone() } else { known };
        self.enter(&exit, &before, seen, counters);
        if !has_two_entries {
            self.seen.extend(&of_head);
            self.counters.push(of_head[0]);
        }
    }

    fn finish(&mut self, given: Value, is_main: bool) {
        let mut sum = self.b.i64(0);
        for (k, v) in self.vars.clone().into_iter().enumerate() {
            if is_main {
                self.b.store(v, given, OUT + 8 * k as i32);
            }
            let v = if self.b.f.ty(v) == Type::I64 { v } else { self.b.cast(CastOp::Zext, Type::I64, v) };
            let times = self.b.i64(31);
            let more = self.b.bin(BinOp::Mul, sum, times);
            sum = self.b.bin(BinOp::Add, more, v);
        }
        self.b.ret(&[sum]);
    }
}
