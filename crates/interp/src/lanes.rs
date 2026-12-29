use crate::fuzz::{Case, MEM_ALIGN};
use crate::rng::Rng;
use dream_ir::build::Builder;
use dream_ir::*;

const REGIONS: usize = 4;
const REGION: usize = 2688;
const BASE: usize = 128;
const RESULTS: usize = 256;
const MOST: i64 = 75;
const NARROW: [Type; 2] = [Type::I8, Type::I16];
const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const FLOATS: [Type; 2] = [Type::F32, Type::F64];
const OF_INTS: usize = 20;
const OF_FLOATS: usize = 8;
const DEPTH: u32 = 2;

#[derive(Clone, Copy, PartialEq)]
enum Fold {
    By(BinOp),
    Checked(CkOp),
    Fused,
    Last,
    Where,
    Appended,
    Flag,
}

#[derive(Clone, Copy, PartialEq)]
enum Style {
    Plain,
    Wild,
    Appends,
    Rows,
    Alike,
    Kinds,
}

struct Lane<'a> {
    style: Style,
    is_whole: bool,
    places: Vec<Value>,
    kind: Option<Value>,
    r: Rng,
    b: Builder<'a>,
    ptrs: [Value; REGIONS],
    tys: [Type; REGIONS],
    n: Value,
    i: Value,
    fixed: Vec<Value>,
    items: Vec<Value>,
    table: GlobalId,
    focus: usize,
    exit: Block,
    writes: usize,
    factors: [u32; REGIONS],
    is_behind: bool,
    chosen: Option<Value>,
    answers: Option<[Value; 2]>,
}

pub fn generate(seed: u64) -> Case {
    let mut r = Rng::new(seed ^ 0x6c61_6e65);
    let mut tys = [Type::I32; REGIONS];
    for t in &mut tys {
        *t = r.pick(&[Type::I8, Type::I8, Type::I16, Type::I16, Type::I32, Type::I32, Type::I64, Type::F32, Type::F64, Type::B1]);
    }
    let style = match r.below(20) {
        0..=9 => Style::Plain,
        10 | 11 => Style::Kinds,
        12 => Style::Wild,
        13 | 14 => Style::Appends,
        15..=17 => Style::Rows,
        _ => Style::Alike,
    };
    if style == Style::Alike {
        tys = [r.pick(&[Type::I8, Type::I16, Type::I32, Type::I32, Type::I64, Type::F32, Type::F32, Type::F64]); REGIONS];
    }
    if style == Style::Kinds {
        let own = r.pick(&[Type::F32, Type::F64, Type::F64, Type::I32, Type::I64]);
        tys = [r.pick(&INTS), own, own, if r.chance(70) { own } else { r.pick(&FLOATS) }];
    }
    if style == Style::Appends {
        let own = r.pick(&[Type::I32, Type::I32, Type::I64, Type::F32, Type::F64]);
        for t in &mut tys {
            *t = if r.chance(85) { own } else { r.pick(&[Type::I32, Type::I64, Type::F32, Type::F64]) };
        }
    }
    let writes = r.range(1, 2);
    let mut at: [usize; REGIONS] = std::array::from_fn(|k| RESULTS + k * REGION + BASE);
    let overlap = writes == 2 && r.chance(if style == Style::Appends { 50 } else { 25 });
    if overlap {
        tys[2] = tys[3];
        let far = r.pick(&[0usize, 8, 16, 24, 32, 64, 128]);
        at[2] = if r.chance(50) { at[3] + far } else { at[3] - far };
    }
    let mut params = vec![];
    let is_whole = r.chance(if matches!(style, Style::Plain | Style::Kinds) { 70 } else { 20 });
    let mut far = [0i32; REGIONS];
    if r.chance(6) {
        far[r.below(REGIONS)] = i32::MAX - r.pick(&[7, 15, 16, 31, 40, 63, 64, 100, 255, 400]);
    }
    for k in 0..REGIONS {
        let mut p = Param::new(Type::PTR);
        p.flags = Param::NONNULL;
        p.deref = if is_whole { (REGION - 2 * BASE) as u32 } else { 0 };
        if !(overlap && k >= 2) {
            p.flags |= if r.chance(70) { Param::NOALIAS } else { 0 } | if k + writes < REGIONS && r.chance(60) { Param::READONLY } else { 0 };
        }
        params.push(if far[k] == 0 { p } else { Param::new(Type::PTR) });
    }
    let fixed = [Type::I64, r.pick(&INTS), Type::I32, r.pick(&FLOATS)];
    params.push(Param::new(Type::I64));
    params.extend(fixed.iter().map(|t| Param::new(*t)));
    let mut m = Module::default();
    let data: Vec<u8> = (0..256).map(|_| r.next() as u8).collect();
    let table = m.globals.push(Global { name: "table".into(), data, zeroed: 0, align_log2: 0, writable: false, relocs: vec![] });
    let mut f = Function { sig: Sig { params, rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    let rets = {
        let mut b = Builder::start(&mut f);
        let ptrs = std::array::from_fn(|k| {
            let p = b.param(k);
            if far[k] == 0 { p } else { b.addr(p, Value::NONE, 1, far[k]) }
        });
        let n = b.param(REGIONS);
        let fixed = (0..fixed.len()).map(|k| b.param(REGIONS + 1 + k)).collect();
        let focus = r.below(OF_INTS);
        let factors = std::array::from_fn(|_| if matches!(style, Style::Appends | Style::Rows | Style::Alike | Style::Kinds) || r.chance(75) { 1 } else { r.pick(&[2, 2, 3, 4]) });
        let mut l = Lane { style, is_whole, places: vec![], kind: None, r: Rng::new(seed), b, ptrs, tys, n, i: Value::NONE, fixed, items: vec![], table, focus, exit: Block::NONE, writes, factors, is_behind: false, chosen: None, answers: None };
        match style {
            Style::Rows => l.rows(),
            Style::Alike => l.alike(),
            _ => l.kernel(),
        }
    };
    f.sig.rets = rets.clone();
    let sig = f.sig.clone();
    let id = m.declare("kernel", sig, FuncAttrs { inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[id].attrs;
    m.define(id, f);
    let n = match r.below(4) {
        0 => r.pick(&[4, 8, 16, 32, 48, 64]),
        1 => r.range(0, 20) as i64,
        _ => r.range(16, MOST as usize) as i64,
    };
    let given: Vec<(Type, i64)> = std::iter::once((Type::I64, n)).chain(fixed.iter().map(|t| (*t, r.below(60) as i64 - 12))).collect();
    let is_seen = r.chance(30);
    let mut p = Param::new(Type::PTR);
    let size = RESULTS + REGIONS * REGION;
    p.flags = Param::NONNULL;
    p.deref = size as u32;
    p.align_log2 = MEM_ALIGN.trailing_zeros() as u8;
    let mut f = Function { sig: Sig { params: vec![p], rets: vec![], errs: None, conv: Conv::Dream }, ..Function::default() };
    {
        let mut b = Builder::start(&mut f);
        let mem = b.param(0);
        let mut args: Vec<Value> = at.iter().zip(far).map(|(a, far)| b.addr(mem, Value::NONE, 1, *a as i32 - far)).collect();
        for (k, (ty, v)) in given.iter().enumerate() {
            args.push(match *ty {
                Type::F32 => b.f32(*v as f32 * 0.5),
                Type::F64 => b.f64(*v as f64 * 0.5),
                ty if is_seen => b.iconst(ty, *v),
                ty => b.load(ty, mem, k as i32 * 8),
            });
        }
        let out = b.call(Callee::Func(id), &rets, &args);
        for (k, v) in out.into_iter().enumerate() {
            b.store(v, mem, 64 + k as i32 * 8);
        }
        b.ret(&[]);
    }
    let sig = f.sig.clone();
    let entry = m.declare("main", sig, FuncAttrs { export: true, inline: Inline::Never, ..FuncAttrs::default() });
    f.attrs = m.decls[entry].attrs;
    m.define(entry, f);
    let mut mem = vec![0u8; size];
    for (k, (_, v)) in given.iter().enumerate() {
        mem[k * 8..][..8].copy_from_slice(&v.to_le_bytes());
    }
    for (k, ty) in tys.into_iter().enumerate() {
        let (most, wild) = (r.pick(&[3, 30, 60, 128]), r.pick(&[0, 0, 5, 100]));
        for c in mem[RESULTS + k * REGION..RESULTS + (k + 1) * REGION].chunks_mut(ty.bytes() as usize) {
            let small = r.below(most) as u64;
            let v = match ty {
                Type::B1 => r.below(2) as u64,
                t if t.is_float() && r.chance(wild / 5) => crate::edges::extreme(&mut r, t),
                Type::F32 => ((small as f32 - 20.0) * 0.25).to_bits() as u64,
                Type::F64 => ((small as f64 - 20.0) * 0.25).to_bits(),
                _ if r.chance(wild) => r.int(ty.scalar_bits()),
                _ => small,
            };
            let n = c.len();
            c.copy_from_slice(&v.to_le_bytes()[..n]);
        }
    }
    Case { module: m, entry, mem }
}

impl Lane<'_> {
    fn kernel(&mut self) -> Vec<Type> {
        let (zero, one) = (self.b.i64(0), self.b.i64(1));
        if self.is_whole || self.r.chance(60) {
            let most = self.b.i64(MOST);
            let c = self.b.cmp(Cc::Ule, self.n, most);
            self.b.emit(Inst::Assume(c));
            for k in 0..REGIONS {
                self.b.emit(Inst::Valid(self.ptrs[k], self.n, self.tys[k].bytes() * self.factors[k]));
            }
        }
        let folds: Vec<(Fold, Type)> = match self.style {
            Style::Plain if self.r.chance(8) => vec![(Fold::Flag, Type::B1)],
            Style::Appends => vec![(Fold::Appended, Type::I64)],
            Style::Kinds => (0..self.r.range(2, 3)).map(|_| self.fold()).collect(),
            _ => (0..self.r.pick(&[0, 1, 1, 1, 2, 2, 3])).map(|_| self.fold()).collect(),
        };
        let mut tys = vec![Type::I64];
        tys.extend(folds.iter().map(|f| f.1));
        let mut init = vec![zero];
        for (f, ty) in &folds {
            init.push(if *f == Fold::Appended { zero } else { self.constant(*ty) });
        }
        if folds.is_empty() && self.r.chance(40) {
            self.answers = Some([zero, one]);
        }
        let (head, exit) = (self.b.block(), self.b.block());
        self.exit = exit;
        let is_tested_first = self.r.chance(35);
        if !is_tested_first {
            let some = self.b.cmp(Cc::Ne, self.n, zero);
            let before = self.b.block();
            let out = self.answered(0, &init);
            self.b.br(some, before, &[], exit, &out);
            self.b.switch_to(before);
        }
        self.b.jump(head, &init);
        self.b.switch_to(head);
        let ps: Vec<Value> = tys.iter().map(|t| self.b.f.add_param(head, *t)).collect();
        let outs: Vec<Value> = tys.iter().map(|t| self.b.f.add_param(exit, *t)).collect();
        if is_tested_first {
            let c = self.b.cmp(Cc::Ult, ps[0], self.n);
            let body = self.b.block();
            let out = self.answered(0, &ps);
            self.b.br(c, body, &[], exit, &out);
            self.b.switch_to(body);
        }
        self.i = ps[0];
        if !is_tested_first && self.r.chance(25) {
            let other = match self.r.below(3) {
                0 => self.fixed[0],
                1 => {
                    let most = self.r.below(MOST as usize) as i64;
                    self.b.i64(most)
                }
                _ => {
                    let by = self.r.pick(&[-9i64, -8, -1, 1, 16]);
                    let by = self.b.i64(by);
                    self.b.bin(BinOp::Add, self.n, by)
                }
            };
            let c = self.b.cmp(Cc::Ult, ps[0], other);
            let body = self.b.block();
            let out = self.answered(0, &ps);
            self.b.br(c, body, &[], exit, &out);
            self.b.switch_to(body);
        }
        if self.style == Style::Kinds || self.r.chance(35) {
            let v = if self.style == Style::Kinds {
                let p = self.b.addr(self.ptrs[0], self.i, self.tys[0].bytes(), 0);
                self.b.load(self.tys[0], p, 0)
            } else {
                let ty = self.r.pick(&INTS);
                self.leaf(ty)
            };
            let ty = self.b.f.ty(v);
            let v = if self.r.chance(60) {
                let low = self.b.iconst(ty, 3);
                self.b.bin(BinOp::And, v, low)
            } else {
                v
            };
            self.kind = Some(v);
            if self.style == Style::Kinds {
                for _ in 0..self.r.range(1, 3) {
                    let k = self.r.range(1, REGIONS - 1);
                    let p = self.b.addr(self.ptrs[k], self.i, self.tys[k].bytes(), 0);
                    let x = self.b.load(self.tys[k], p, 0);
                    self.items.push(x);
                }
            }
        }
        for (p, f) in ps[1..].iter().zip(&folds) {
            if self.style == Style::Wild && (f.0 == Fold::Last || self.r.chance(20)) {
                self.items.push(*p);
            }
        }
        let first = if matches!(self.style, Style::Appends | Style::Kinds) { 0 } else { self.r.below(3) };
        for k in 0..first + folds.is_empty() as usize {
            match self.r.below(8) {
                _ if self.answers.is_some() => self.leave(&ps),
                0..=3 if folds.is_empty() => self.leave(&ps),
                0 => self.leave(&ps),
                1 => self.check(),
                2 if k > 0 => {
                    let ty = self.some_ty();
                    let v = self.value(ty, 1);
                    self.items.push(v);
                }
                _ => self.store(),
            }
        }
        let (mut next, mut seen) = (vec![], vec![]);
        for (p, (f, ty)) in ps[1..].iter().zip(&folds) {
            if matches!(f, Fold::By(_)) && !is_tested_first && self.r.chance(8) {
                let v = self.step(*f, *ty, *p);
                let of = self.some_ty();
                let c = self.cond(of, 1);
                let kept = if self.r.chance(50) {
                    let (then, join) = (self.b.block(), self.b.block());
                    let kept = self.b.f.add_param(join, *ty);
                    self.b.br(c, then, &[], join, &[*p]);
                    self.b.switch_to(then);
                    self.b.jump(join, &[v]);
                    self.b.switch_to(join);
                    kept
                } else {
                    self.b.ins(Inst::Select(c, v, *p))
                };
                seen.push(kept);
                next.push(v);
                continue;
            }
            let v = self.folded(*f, *ty, *p);
            if *f != Fold::Appended && self.r.chance(if self.style == Style::Wild { 30 } else { 8 }) {
                let k = REGIONS - 1;
                let kept = if self.r.chance(70) { v } else { *p };
                if self.tys[k] != Type::B1 {
                    let kept = self.converted(kept, self.tys[k]);
                    let at = self.b.addr(self.ptrs[k], self.i, self.tys[k].bytes(), 0);
                    self.b.store(kept, at, 0);
                }
            }
            next.push(v);
            seen.push(v);
        }
        if self.answers.is_none() && !matches!(self.style, Style::Appends | Style::Kinds) && self.r.chance(20) {
            self.store();
        }
        let i = self.b.bin(BinOp::Add, self.i, one);
        next.insert(0, i);
        if is_tested_first {
            self.b.jump(head, &next);
        } else {
            let c = self.b.cmp(Cc::Ult, i, self.n);
            seen.insert(0, i);
            let out = self.answered(0, &seen);
            self.b.br(c, head, &next, exit, &out);
        }
        self.b.switch_to(exit);
        self.b.ret(&outs);
        tys
    }
    fn rows(&mut self) -> Vec<Type> {
        const MOST_ROWS: i64 = 16;
        let (zero, one, most) = (self.b.i64(0), self.b.i64(1), self.b.i64(MOST_ROWS));
        let rows = self.b.bin(BinOp::UMin, self.n, most);
        let length = self.r.pick(&[2i64, 3, 4, 5, 7, 8, 12, 16]);
        let length = self.b.i64(length);
        let (head, inner, behind, exit) = (self.b.block(), self.b.block(), self.b.block(), self.b.block());
        let some = self.b.cmp(Cc::Ne, rows, zero);
        self.b.br(some, head, &[zero], exit, &[]);
        self.b.switch_to(head);
        let j = self.b.f.add_param(head, Type::I64);
        (self.i, self.places) = (j, vec![j]);
        if self.r.chance(50) {
            let ty = self.some_ty();
            self.leaf(ty);
        }
        let of_the_row = self.items.len();
        let folds: Vec<(Fold, Type)> = (0..self.r.pick(&[0, 1, 1, 1, 2])).map(|_| self.fold()).collect();
        let mut init = vec![zero];
        for (_, ty) in &folds {
            let start = if self.r.chance(80) { self.constant(*ty) } else { self.leaf(*ty) };
            init.push(start);
        }
        self.items.truncate(of_the_row);
        self.b.jump(inner, &init);
        self.b.switch_to(inner);
        let k = self.b.f.add_param(inner, Type::I64);
        let sums: Vec<Value> = folds.iter().map(|f| self.b.f.add_param(inner, f.1)).collect();
        let before = self.b.bin(BinOp::Mul, j, length);
        let along = self.b.bin(BinOp::Add, before, k);
        let before = self.b.bin(BinOp::Mul, k, most);
        let across = self.b.bin(BinOp::Add, before, j);
        let near = self.b.bin(BinOp::Add, j, k);
        self.places = vec![along, along, across, across, k, near, j];
        self.i = self.r.pick(&[along, across]);
        if folds.is_empty() || self.r.chance(25) {
            self.store();
        }
        let mut next = vec![];
        for ((f, ty), p) in folds.iter().zip(&sums) {
            next.push(self.folded(*f, *ty, *p));
        }
        let more = self.b.bin(BinOp::Add, k, one);
        next.insert(0, more);
        let c = self.b.cmp(Cc::Ult, more, length);
        self.b.br(c, inner, &next, behind, &[]);
        self.b.switch_to(behind);
        self.items.truncate(of_the_row);
        self.items.extend(&next[1..]);
        self.chosen = None;
        (self.i, self.places) = (j, vec![j]);
        for v in &next[1..] {
            let to = REGIONS - 1 - self.r.below(self.writes);
            let v = if self.r.chance(30) { self.stored(self.tys[to]) } else { self.converted(*v, self.tys[to]) };
            let at = self.b.addr(self.ptrs[to], j, self.tys[to].bytes(), 0);
            self.b.store(v, at, 0);
        }
        let more = self.b.bin(BinOp::Add, j, one);
        let c = self.b.cmp(Cc::Ult, more, rows);
        self.b.br(c, head, &[more], exit, &[]);
        self.b.switch_to(exit);
        self.b.ret(&[]);
        vec![]
    }
    fn alike(&mut self) -> Vec<Type> {
        let ty = self.tys[0];
        let (zero, one) = (self.b.i64(0), self.b.i64(1));
        let members = self.r.pick(&[2usize, 2, 3, 4, 4, 4]);
        let (head, exit) = (self.b.block(), self.b.block());
        let some = self.b.cmp(Cc::Ne, self.n, zero);
        self.b.br(some, head, &[zero], exit, &[]);
        self.b.switch_to(head);
        self.i = self.b.f.add_param(head, Type::I64);
        let to = REGIONS - 1;
        let mut values = self.each(ty, members, DEPTH);
        if self.r.chance(15) {
            let k = self.r.below(members);
            values[k] = self.leaf(ty);
        }
        let p = self.b.addr(self.ptrs[to], self.i, ty.bytes() * members as u32, 0);
        let left_out = if self.r.chance(15) { self.r.below(members) } else { members };
        let first = self.r.below(members);
        for k in (0..members).map(|k| (k + first) % members).filter(|k| *k != left_out) {
            self.b.store(values[k], p, (k as u32 * ty.bytes()) as i32);
        }
        let i = self.b.bin(BinOp::Add, self.i, one);
        let c = self.b.cmp(Cc::Ult, i, self.n);
        self.b.br(c, head, &[i], exit, &[]);
        self.b.switch_to(exit);
        self.b.ret(&[]);
        vec![]
    }
    fn each(&mut self, ty: Type, members: usize, depth: u32) -> Vec<Value> {
        let kind = if depth == 0 { self.r.below(4) } else { 4 + self.r.below(8) };
        match kind {
            0 | 1 => {
                let from = self.r.below(REGIONS);
                let record = ty.bytes() * members as u32;
                let turns = if self.r.chance(30) { self.r.pick(&[-3, -2, -1, 1, 2, 3]) } else { 0 };
                let p = self.b.addr(self.ptrs[from], self.i, record, turns * record as i32);
                let way = self.r.below(4);
                (0..members)
                    .map(|k| {
                        let at = match way {
                            0 | 1 => k,
                            2 => members - 1 - k,
                            _ => self.r.below(members),
                        };
                        self.b.load(ty, p, (at as u32 * ty.bytes()) as i32)
                    })
                    .collect()
            }
            2 => {
                let from = self.r.below(REGIONS);
                let p = self.b.addr(self.ptrs[from], self.i, ty.bytes(), 0);
                let v = self.b.load(ty, p, 0);
                vec![v; members]
            }
            3 => (0..members).map(|_| self.constant(ty)).collect(),
            4 => {
                let x = self.each(ty, members, depth - 1);
                let op = if ty.is_float() { self.r.pick(&[UnOp::FNeg, UnOp::FAbs, UnOp::FSqrt]) } else { self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs]) };
                x.into_iter().map(|x| self.b.un(op, x)).collect()
            }
            5 if ty.is_float() => {
                let (x, y, z) = (self.each(ty, members, depth - 1), self.each(ty, members, depth - 1), self.each(ty, members, depth - 1));
                (0..members).map(|k| self.b.ins(Inst::Fma(x[k], y[k], z[k]))).collect()
            }
            _ => {
                let (x, y) = (self.each(ty, members, depth - 1), self.each(ty, members, depth - 1));
                let ops: &[BinOp] = if ty.is_float() { &[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMin, BinOp::FMax] } else { &[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::SMin, BinOp::UMax] };
                let op = self.r.pick(ops);
                let other = match op {
                    _ if self.r.chance(70) => op,
                    BinOp::Add => BinOp::Sub,
                    BinOp::Sub => BinOp::Add,
                    BinOp::FAdd => BinOp::FSub,
                    BinOp::FSub => BinOp::FAdd,
                    op => op,
                };
                (0..members)
                    .map(|k| {
                        let (x, y) = if op.commutative() && self.r.chance(20) { (y[k], x[k]) } else { (x[k], y[k]) };
                        self.b.bin(if k % 2 == 1 { other } else { op }, x, y)
                    })
                    .collect()
            }
        }
    }
    fn answered(&self, k: usize, all: &[Value]) -> Vec<Value> {
        self.answers.map_or_else(|| all.to_vec(), |a| vec![a[k]])
    }
    fn fold(&mut self) -> (Fold, Type) {
        let ty = self.r.pick(&[Type::I8, Type::I16, Type::I32, Type::I32, Type::I32, Type::I64, Type::I64, Type::F32, Type::F64]);
        let own = self.tys[self.r.below(REGIONS)];
        let ty = if own != Type::B1 && self.r.chance(40) { own } else { ty };
        if self.style == Style::Kinds && self.r.chance(85) {
            let ty = self.tys[self.r.range(1, 3)];
            let ops = if ty.is_float() { [BinOp::FAdd, BinOp::FSub, BinOp::FMul] } else { [BinOp::Add, BinOp::Sub, BinOp::Mul] };
            return (Fold::By(self.r.pick(&ops)), ty);
        }
        if ty.is_float() {
            if self.style != Style::Wild {
                return (Fold::By(self.r.pick(&[BinOp::FAdd, BinOp::FAdd, BinOp::FSub, BinOp::FMul])), ty);
            }
            let op = self.r.pick(&[BinOp::FAdd, BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMin, BinOp::FMax]);
            return (self.r.pick(&[Fold::By(op), Fold::By(op), Fold::By(op), Fold::Fused, Fold::Last]), ty);
        }
        let some = [BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax];
        match self.r.below(12) {
            0..=4 => (Fold::By(BinOp::Add), ty),
            5..=7 => (Fold::By(self.r.pick(&some)), ty),
            8 => (Fold::Checked(self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub])), ty),
            _ if self.style != Style::Wild => (Fold::By(BinOp::Add), ty),
            9 if self.r.chance(60) => (Fold::Last, ty),
            10 => (Fold::Where, Type::I64),
            _ => (Fold::Appended, Type::I64),
        }
    }
    fn step(&mut self, f: Fold, ty: Type, acc: Value) -> Value {
        match f {
            Fold::By(op) => {
                let x = match self.r.below(100) {
                    _ if self.style == Style::Kinds && self.r.chance(70) => self.leaf(ty),
                    0..=7 => self.one(ty),
                    8..=22 if ty.is_int() => self.product(ty),
                    _ => self.value(ty, DEPTH),
                };
                self.b.bin(op, acc, x)
            }
            Fold::Checked(op) => {
                let x = if self.r.chance(30) { self.one(ty) } else { self.value(ty, 1) };
                self.b.ins(Inst::Ck(op, acc, x))
            }
            Fold::Fused => {
                let (x, y) = (self.value(ty, 1), self.value(ty, 1));
                self.b.ins(Inst::Fma(x, y, acc))
            }
            Fold::Last => self.value(ty, DEPTH),
            Fold::Where => self.i,
            Fold::Appended | Fold::Flag => self.one(ty),
        }
    }
    fn folded(&mut self, f: Fold, ty: Type, acc: Value) -> Value {
        if f == Fold::Appended {
            return self.append(acc);
        }
        let of = self.some_ty();
        if f == Fold::Flag {
            let c = self.cond(of, DEPTH);
            let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Or]);
            return self.b.bin(op, acc, c);
        }
        if let Fold::By(BinOp::Add | BinOp::Sub) = f
            && matches!(ty, Type::I32 | Type::I64)
            && self.r.chance(25)
        {
            return self.signs_asked(f, ty, acc);
        }
        let way = if self.style == Style::Kinds && self.r.chance(60) { self.r.pick(&[5, 5, 6, 6, 6, 7, 7, 7, 8]) } else { self.r.below(9) };
        if way < 2 && f != Fold::Where {
            return self.step(f, ty, acc);
        }
        let c = self.cond(of, DEPTH);
        match way {
            2 | 3 => {
                let x = self.step(f, ty, acc);
                self.b.ins(if way == 2 { Inst::Select(c, x, acc) } else { Inst::Select(c, acc, x) })
            }
            4 => {
                let before = self.step(f, ty, acc);
                let x = self.step(f, ty, before);
                let kept = self.b.ins(Inst::Select(c, x, before));
                if self.r.chance(50) { self.step(f, ty, kept) } else { kept }
            }
            5 if matches!(f, Fold::By(_)) => {
                let Fold::By(op) = f else { unreachable!() };
                let x = self.value(ty, DEPTH);
                let none = self.neutral(op, ty);
                let x = self.b.ins(Inst::Select(c, x, none));
                self.b.bin(op, acc, x)
            }
            _ => {
                let (then, join) = (self.b.block(), self.b.block());
                let p = self.b.f.add_param(join, ty);
                let mark = self.items.len();
                if way == 8 {
                    let other = self.b.block();
                    self.b.br(c, then, &[], other, &[]);
                    self.b.switch_to(other);
                    self.is_behind = true;
                    let x = self.step(f, ty, acc);
                    self.is_behind = false;
                    self.items.truncate(mark);
                    self.b.jump(join, &[x]);
                } else if way == 7 {
                    self.b.br(c, join, &[acc], then, &[]);
                } else {
                    self.b.br(c, then, &[], join, &[acc]);
                }
                self.b.switch_to(then);
                self.is_behind = true;
                let x = self.step(f, ty, acc);
                self.is_behind = false;
                self.items.truncate(mark);
                self.b.jump(join, &[x]);
                self.b.switch_to(join);
                p
            }
        }
    }
    fn signs_asked(&mut self, f: Fold, ty: Type, acc: Value) -> Value {
        let Fold::By(op) = f else { unreachable!() };
        let small = self.r.pick(&[Type::I16, Type::I16, Type::I8]);
        let (x, y) = (self.leaf(small), self.leaf(small));
        let half = 1i64 << (small.scalar_bits() - 1);
        let (cc, k) = self.r.pick(&[(Cc::Sge, 0), (Cc::Sgt, -1), (Cc::Slt, 0), (Cc::Ult, -half), (Cc::Ule, half - 1), (Cc::Uge, -half), (Cc::Sgt, 7), (Cc::Eq, 5), (Cc::Ne, 0)]);
        let k = self.b.iconst(small, k);
        let c = self.b.cmp(cc, x, k);
        let within = if ty == Type::I64 && self.r.chance(60) { Type::I32 } else { ty };
        let signed = self.r.chance(30);
        let term = |l: &mut Self, x: Value| {
            let wide = |l: &mut Self, v: Value| l.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, within, v);
            let a = wide(l, x);
            let b = match l.r.below(4) {
                0 => a,
                1 => wide(l, y),
                2 => {
                    let y = l.leaf(small);
                    wide(l, y)
                }
                _ => l.constant(within),
            };
            let v = l.b.bin(BinOp::Mul, a, b);
            l.converted(v, ty)
        };
        let choose = |l: &mut Self, c: Value, more: Value, less: Value| if l.r.chance(50) { l.b.ins(Inst::Select(c, more, less)) } else { l.b.ins(Inst::Select(c, less, more)) };
        let first = term(self, x);
        let once = self.b.bin(op, acc, first);
        match self.r.below(5) {
            0 | 1 => choose(self, c, once, acc),
            2 => {
                let z = if self.r.chance(30) { x } else { self.leaf(small) };
                let second = term(self, z);
                let twice = self.b.bin(op, once, second);
                choose(self, c, twice, acc)
            }
            3 => {
                let kept = choose(self, c, once, acc);
                let d = self.cond(small, 1);
                choose(self, d, once, kept)
            }
            _ => {
                let (then, join) = (self.b.block(), self.b.block());
                let p = self.b.f.add_param(join, ty);
                if self.r.chance(50) { self.b.br(c, then, &[], join, &[acc]) } else { self.b.br(c, join, &[acc], then, &[]) }
                self.b.switch_to(then);
                let mark = self.items.len();
                self.is_behind = true;
                let z = if self.r.chance(30) { x } else { self.leaf(small) };
                let second = term(self, z);
                self.is_behind = false;
                self.items.truncate(mark);
                let once = self.b.bin(op, acc, second);
                let last = if self.r.chance(50) { self.b.bin(op, once, first) } else { once };
                self.b.jump(join, &[last]);
                self.b.switch_to(join);
                p
            }
        }
    }
    fn append(&mut self, at: Value) -> Value {
        let k = REGIONS - 1;
        let ty = self.tys[k];
        let of = self.some_ty();
        let c = if self.style == Style::Appends { self.compared(of) } else { self.cond(of, 1) };
        let one = self.b.i64(1);
        let v = self.stored(ty);
        if self.r.chance(35) {
            let limit = match self.r.below(3) {
                0 => {
                    let most = self.r.range(1, MOST as usize) as i64;
                    self.b.i64(most)
                }
                1 => self.fixed[0],
                _ => self.n,
            };
            let fits = self.b.cmp(Cc::Ult, at, limit);
            self.b.emit(Inst::Check(fits, TrapCode::Bounds));
        }
        let p = self.b.addr(self.ptrs[k], at, ty.bytes(), 0);
        if self.r.chance(if self.style == Style::Appends { 90 } else { 50 }) {
            self.b.store(v, p, 0);
            let more = self.b.cast(CastOp::Zext, Type::I64, c);
            return self.b.bin(BinOp::Add, at, more);
        }
        let (then, join) = (self.b.block(), self.b.block());
        let out = self.b.f.add_param(join, Type::I64);
        self.b.br(c, then, &[], join, &[at]);
        self.b.switch_to(then);
        self.b.store(v, p, 0);
        let more = self.b.bin(BinOp::Add, at, one);
        self.b.jump(join, &[more]);
        self.b.switch_to(join);
        out
    }
    fn leave(&mut self, ps: &[Value]) {
        let of = self.some_ty();
        let c = self.seldom(of);
        let next = self.b.block();
        let args = self.answered(1, ps);
        self.b.br(c, self.exit, &args, next, &[]);
        self.b.switch_to(next);
    }
    fn check(&mut self) {
        let of = self.some_ty();
        let c = self.seldom(of);
        let yes = self.b.iconst(Type::B1, -1);
        let c = self.b.bin(BinOp::Xor, c, yes);
        let code = self.r.pick(&[TrapCode::Bounds, TrapCode::Assert]);
        self.b.emit(Inst::Check(c, code));
    }
    fn seldom(&mut self, of: Type) -> Value {
        let x = self.leaf(of);
        if of.is_float() {
            let k = self.number(of, 26);
            return self.b.ins(Inst::Fcmp(Fcc::Eq, x, k));
        }
        let k = self.r.pick(&[29i64, 59, 60, 127, -1]);
        let k = self.b.iconst(of, k);
        let cc = self.r.pick(&[Cc::Eq, Cc::Eq, Cc::Sgt, Cc::Ugt]);
        self.b.cmp(cc, x, k)
    }
    fn stored(&mut self, ty: Type) -> Value {
        match ty {
            Type::B1 => {
                let of = self.some_ty();
                self.cond(of, 1)
            }
            ty => self.value(ty, DEPTH),
        }
    }
    fn store(&mut self) {
        let k = REGIONS - 1 - self.r.below(self.writes);
        let ty = self.tys[k];
        let factor = self.factors[k];
        if factor > 1 && self.r.chance(if self.style == Style::Wild { 70 } else { 95 }) {
            let p = self.b.addr(self.ptrs[k], self.i, ty.bytes() * factor, 0);
            for member in 0..factor {
                let v = if member % 2 == 1 { self.leaf(if ty == Type::B1 { Type::I8 } else { ty }) } else { self.stored(ty) };
                let v = self.converted(v, ty);
                self.b.store(v, p, (member * ty.bytes()) as i32);
            }
            return;
        }
        let (p, off) = if factor == 1 && self.r.chance(85) { (self.b.addr(self.ptrs[k], self.i, ty.bytes(), 0), 0) } else { self.place(k) };
        let way = self.r.below(10);
        if way < 5 {
            let v = self.stored(ty);
            return self.b.store(v, p, off);
        }
        let of = self.some_ty();
        let c = self.cond(of, DEPTH);
        if way < 7 {
            let (v, old) = (self.stored(ty), self.b.load(ty, p, off));
            let v = self.b.ins(if way == 5 { Inst::Select(c, v, old) } else { Inst::Select(c, old, v) });
            return self.b.store(v, p, off);
        }
        let (then, join) = (self.b.block(), self.b.block());
        let mark = self.items.len();
        if way == 7 { self.b.br(c, join, &[], then, &[]) } else { self.b.br(c, then, &[], join, &[]) }
        self.b.switch_to(then);
        self.is_behind = true;
        let v = self.stored(ty);
        self.is_behind = false;
        self.b.store(v, p, off);
        self.items.truncate(mark);
        self.b.jump(join, &[]);
        self.b.switch_to(join);
    }

    fn one(&mut self, ty: Type) -> Value {
        if ty.is_float() { self.number(ty, 2) } else { self.b.iconst(ty, 1) }
    }
    fn neutral(&mut self, op: BinOp, ty: Type) -> Value {
        if ty.is_float() {
            let v = match op {
                BinOp::FMul => 1.0,
                BinOp::FMin => f64::INFINITY,
                BinOp::FMax => f64::NEG_INFINITY,
                BinOp::FAdd => self.r.pick(&[-0.0, 0.0]),
                _ => self.r.pick(&[0.0, -0.0]),
            };
            return if ty == Type::F32 { self.b.f32(v as f32) } else { self.b.f64(v) };
        }
        let least = -1i64 << (ty.scalar_bits() - 1);
        let v = match op {
            BinOp::Mul => 1,
            BinOp::And | BinOp::UMin => -1,
            BinOp::SMin => !least,
            BinOp::SMax => least,
            _ => 0,
        };
        self.b.iconst(ty, v)
    }
    fn number(&mut self, ty: Type, halves: i64) -> Value {
        if ty == Type::F32 { self.b.f32(halves as f32 * 0.5) } else { self.b.f64(halves as f64 * 0.5) }
    }
    fn constant(&mut self, ty: Type) -> Value {
        let c = match self.r.below(4) {
            0 => self.r.pick(&[0i64, 1, 2, -1, 16, 64, 127, 128, 255, 256, 32767, 65535]),
            1 => self.r.below(100) as i64 - 20,
            _ => self.r.pick(&[3i64, 5, 7, 10, 20, 30, 100, -3, -7]),
        };
        if ty.is_float() {
            return self.number(ty, c);
        }
        let by = 64 - ty.scalar_bits();
        self.b.iconst(ty, c << by >> by)
    }
    fn some_ty(&mut self) -> Type {
        let ty = match self.items.last() {
            Some(v) if self.r.chance(60) => self.b.f.ty(*v),
            _ => {
                let k = self.r.below(REGIONS);
                self.tys[k]
            }
        };
        if ty == Type::B1 { Type::I8 } else { ty }
    }
    fn converted(&mut self, v: Value, to: Type) -> Value {
        let from = self.b.f.ty(v);
        if from == to {
            return v;
        }
        let signed = self.r.chance(50);
        if from.is_float() != to.is_float() && from != Type::B1 && (from == Type::I64 || to == Type::I64) && self.r.chance(80) {
            let through = self.converted(v, Type::I32);
            return self.converted(through, to);
        }
        let op = match (from.is_float(), to.is_float()) {
            (true, false) if to == Type::B1 => {
                let c = self.number(from, 40);
                return self.b.ins(Inst::Fcmp(Fcc::Gt, v, c));
            }
            (_, false) if to == Type::B1 => {
                let c = self.b.iconst(from, 20);
                return self.b.cmp(Cc::Sgt, v, c);
            }
            (false, false) if from.scalar_bits() > to.scalar_bits() => CastOp::Trunc,
            (false, false) => if signed { CastOp::Sext } else { CastOp::Zext },
            (true, true) => if from == Type::F32 { CastOp::FpExt } else { CastOp::FpTrunc },
            (true, false) => if signed { CastOp::FpToSi } else { CastOp::FpToUi },
            (false, true) if from == Type::B1 => {
                let whole = self.b.cast(CastOp::Zext, Type::I32, v);
                return self.b.cast(CastOp::SiToFp, to, whole);
            }
            (false, true) => if signed { CastOp::SiToFp } else { CastOp::UiToFp },
        };
        self.b.cast(op, to, v)
    }
    fn place(&mut self, k: usize) -> (Value, i32) {
        let size = self.tys[k].bytes();
        if !self.places.is_empty() {
            let at = self.r.pick(&self.places.clone());
            return (self.b.addr(self.ptrs[k], at, size, 0), 0);
        }
        let near = if self.r.chance(12) { self.r.pick(&[-1, 1, 2]) * size as i32 } else { 0 };
        let way = if self.style == Style::Appends && self.r.chance(90) { 19 } else { self.r.below(20) };
        match way {
            0 | 1 => {
                let one = self.b.i64(1);
                let last = self.b.bin(BinOp::Sub, self.n, one);
                let back = self.b.bin(BinOp::Sub, last, self.i);
                (self.b.addr(self.ptrs[k], back, size, 0), near)
            }
            _ if self.factors[k] > 1 || self.style != Style::Appends && self.r.chance(4) => {
                let factor = if self.factors[k] > 1 { self.factors[k] } else { self.r.pick(&[2u32, 3, 4]) };
                let member = self.r.below(factor as usize) as i32;
                (self.b.addr(self.ptrs[k], self.i, size * factor, 0), member * size as i32)
            }
            2 => {
                let by = self.r.range(1, 3) as i64;
                let by = self.b.i64(by);
                let j = self.b.bin(BinOp::LShr, self.i, by);
                (self.b.addr(self.ptrs[k], j, size, 0), 0)
            }
            _ => (self.b.addr(self.ptrs[k], self.i, size, 0), near),
        }
    }
    fn leaf(&mut self, ty: Type) -> Value {
        let same: Vec<Value> = self.items.iter().copied().filter(|v| self.b.f.ty(*v) == ty).collect();
        if !same.is_empty() && self.r.chance(if self.is_behind { 85 } else { 45 }) {
            return self.r.pick(&same);
        }
        if self.is_behind && !self.items.is_empty() && self.r.chance(70) {
            let v = self.r.pick(&self.items.clone());
            return self.converted(v, ty);
        }
        let kind = if self.style == Style::Appends { self.r.pick(&[0usize, 1, 2, 9, 9, 9, 9, 9, 9, 9]) } else { self.r.below(20) };
        let v = match kind {
            0 => self.constant(ty),
            1 => {
                let v = self.r.pick(&self.fixed.clone());
                self.converted(v, ty)
            }
            2 => self.converted(self.i, ty),
            k => {
                let k = if self.chosen.is_some() && self.r.chance(15) { 4 } else { k };
                let fits: Vec<usize> = (0..REGIONS).filter(|k| self.tys[*k] == ty).collect();
                let at = if fits.is_empty() || self.r.chance(15) { self.r.below(REGIONS) } else { self.r.pick(&fits) };
                let (p, off) = match k {
                    3 => (self.ptrs[at], 0),
                    4 if self.r.chance(60) => match self.chosen {
                        Some(j) => {
                            let size = self.tys[at].bytes();
                            (self.b.addr(self.ptrs[at], j, size * self.factors[at], 0), (self.r.below(self.factors[at] as usize) as u32 * size) as i32)
                        }
                        None => (self.ptrs[at], 0),
                    },
                    4 => {
                        let j = self.leaf(Type::I8);
                        let most = self.b.iconst(Type::I8, 63);
                        let j = self.b.bin(BinOp::And, j, most);
                        let j = self.b.cast(CastOp::Zext, Type::I64, j);
                        if !self.is_behind {
                            self.chosen = Some(j);
                        }
                        (self.b.addr(self.ptrs[at], j, self.tys[at].bytes(), 0), 0)
                    }
                    _ => self.place(at),
                };
                let v = self.b.load(self.tys[at], p, off);
                if self.tys[at] != Type::B1 {
                    self.items.push(v);
                }
                self.converted(v, ty)
            }
        };
        self.items.push(v);
        v
    }
    fn value(&mut self, ty: Type, depth: u32) -> Value {
        if depth == 0 || self.r.chance(12) {
            return self.leaf(ty);
        }
        let v = if ty.is_float() {
            let k = if self.style == Style::Appends { self.r.pick(&[1usize, 3, 4, 7]) } else if depth == DEPTH && self.r.chance(60) { self.focus % OF_FLOATS } else { self.r.below(OF_FLOATS) };
            self.of_floats(k, ty, depth - 1)
        } else {
            let k = if self.style == Style::Appends { self.r.pick(&[8usize, 14, 19, 19]) } else if depth == DEPTH && self.r.chance(60) { self.focus } else { self.r.below(OF_INTS) };
            self.of_ints(k, ty, depth - 1)
        };
        self.items.push(v);
        v
    }
    fn of_floats(&mut self, k: usize, ty: Type, depth: u32) -> Value {
        let x = self.value(ty, depth);
        match k {
            0 => {
                let (y, z) = (self.value(ty, depth), self.value(ty, depth));
                self.b.ins(Inst::Fma(x, y, z))
            }
            1 => {
                let op = self.r.pick(&[UnOp::FAbs, UnOp::FNeg, UnOp::FSqrt]);
                self.b.un(op, x)
            }
            2 => {
                let from = self.r.pick(&INTS);
                let y = self.value(from, depth);
                self.converted(y, ty)
            }
            3 => {
                let of = self.some_ty();
                let (c, y) = (self.cond(of, 1), self.value(ty, depth));
                self.b.ins(Inst::Select(c, x, y))
            }
            4 => {
                let y = self.value(ty, depth);
                let cc = self.r.pick(&[Fcc::Lt, Fcc::Gt, Fcc::Le, Fcc::Ge]);
                let c = self.b.ins(Inst::Fcmp(cc, x, y));
                self.b.ins(if self.r.chance(50) { Inst::Select(c, x, y) } else { Inst::Select(c, y, x) })
            }
            5 => {
                let other = if ty == Type::F32 { Type::F64 } else { Type::F32 };
                let y = self.value(other, depth);
                let y = self.converted(y, ty);
                self.b.bin(BinOp::FAdd, x, y)
            }
            _ => {
                let y = if self.r.chance(30) { self.constant(ty) } else { self.value(ty, depth) };
                let op = self.r.pick(&[BinOp::FAdd, BinOp::FSub, BinOp::FMul, BinOp::FMul, BinOp::FMin, BinOp::FMax, BinOp::FDiv]);
                self.b.bin(op, x, y)
            }
        }
    }
    fn widened(&mut self, ty: Type, from: Type, signed: bool) -> Value {
        let v = self.leaf(from);
        if from == ty { v } else { self.b.cast(if signed { CastOp::Sext } else { CastOp::Zext }, ty, v) }
    }
    fn wider(&mut self, ty: Type) -> Type {
        let wide: Vec<Type> = INTS.into_iter().filter(|t| t.bytes() > ty.bytes()).collect();
        if wide.is_empty() { ty } else { self.r.pick(&wide) }
    }
    fn narrower(&mut self, ty: Type) -> Type {
        let small: Vec<Type> = INTS.into_iter().filter(|t| t.bytes() < ty.bytes()).collect();
        if small.is_empty() { ty } else { self.r.pick(&small) }
    }
    fn product(&mut self, ty: Type) -> Value {
        let from = if ty == Type::I8 { ty } else { self.r.pick(&[NARROW[0], NARROW[1], self.tys[0], self.tys[1]]) };
        let from = if from.is_float() || from == Type::B1 || from.bytes() >= ty.bytes() { Type::I8 } else { from };
        let within = if ty == Type::I64 && self.r.chance(60) { Type::I32 } else { ty };
        let from = if from.bytes() > within.bytes() { within } else { from };
        let signed = self.r.chance(50);
        let x = self.widened(within, from, signed);
        let x = if self.r.chance(15) {
            let y = self.widened(within, from, signed);
            self.b.bin(BinOp::Sub, x, y)
        } else {
            x
        };
        let y = match self.r.below(6) {
            0 => x,
            1 | 2 => self.constant(within),
            3 => {
                let y = self.r.pick(&self.fixed.clone());
                self.converted(y, within)
            }
            _ => {
                let signed = if self.r.chance(85) { signed } else { !signed };
                self.widened(within, from, signed)
            }
        };
        let v = self.b.bin(BinOp::Mul, x, y);
        self.converted(v, ty)
    }
    fn of_ints(&mut self, k: usize, ty: Type, depth: u32) -> Value {
        let bits = ty.scalar_bits();
        match k {
            0..=2 => self.product(ty),
            3 => {
                let wide = self.wider(ty);
                let signed = self.r.chance(50);
                let (x, y) = (self.widened(wide, ty, signed), self.widened(wide, ty, signed));
                let v = self.b.bin(BinOp::Mul, x, y);
                let by = self.b.iconst(wide, if wide == ty { bits as i64 / 2 } else { bits as i64 });
                let v = self.b.bin(if signed { BinOp::AShr } else { BinOp::LShr }, v, by);
                self.converted(v, ty)
            }
            4 => {
                let wide = self.wider(ty);
                let (x, y) = (self.widened(wide, ty, false), self.widened(wide, ty, false));
                let one = self.b.iconst(wide, 1);
                let v = self.b.bin(BinOp::Add, x, y);
                let v = if self.r.chance(80) { self.b.bin(BinOp::Add, v, one) } else { v };
                let v = self.b.bin(BinOp::LShr, v, one);
                self.converted(v, ty)
            }
            5 | 6 => {
                let wide = self.wider(ty);
                let signed = self.r.chance(40);
                let (x, y) = (self.widened(wide, ty, signed), self.widened(wide, ty, signed));
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul]);
                let v = self.b.bin(op, x, y);
                let top = i64::MAX >> (64 - bits.min(63));
                let (low, high) = if signed { (-(top / 2) - 1, top / 2) } else { (0, top) };
                let by = 64 - wide.scalar_bits();
                let (low, high) = (self.b.iconst(wide, low), self.b.iconst(wide, high << by >> by));
                let v = self.b.bin(BinOp::SMin, v, high);
                let v = self.b.bin(BinOp::SMax, v, low);
                self.converted(v, ty)
            }
            7 => {
                let from = self.narrower(ty);
                let signed = self.r.chance(50);
                let (x, y) = (self.widened(ty, from, signed), self.widened(ty, from, signed));
                let v = self.b.bin(BinOp::Sub, x, y);
                if self.r.chance(50) {
                    return self.b.un(UnOp::Abs, v);
                }
                let (zero, c) = (self.b.iconst(ty, 0), self.b.cmp(Cc::Sgt, x, y));
                let less = self.b.bin(BinOp::Sub, zero, v);
                self.b.ins(Inst::Select(c, v, less))
            }
            8 => {
                let (x, y) = (self.value(ty, depth), self.value(ty, depth));
                let cc = self.r.pick(&[Cc::Slt, Cc::Sgt, Cc::Ult, Cc::Uge]);
                let c = self.b.cmp(cc, x, y);
                self.b.ins(if self.r.chance(50) { Inst::Select(c, x, y) } else { Inst::Select(c, y, x) })
            }
            9 => {
                let x = self.value(ty, depth);
                let op = self.r.pick(&[BinOp::Shl, BinOp::LShr, BinOp::AShr]);
                let by = if self.r.chance(60) {
                    let by = self.r.below(bits as usize) as i64;
                    self.b.iconst(ty, by)
                } else {
                    let (y, most) = (self.value(ty, depth), self.b.iconst(ty, bits as i64 - 1));
                    self.b.bin(BinOp::And, y, most)
                };
                self.b.bin(op, x, by)
            }
            10 | 11 => {
                if ty.bytes() != 4 && self.r.chance(60) {
                    let v = self.of_ints(k, Type::I32, depth);
                    return self.converted(v, ty);
                }
                let x = self.value(ty, depth);
                let d = self.r.pick(&[2i64, 3, 5, 7, 10, 16, 25, 60, 64, 100, 127, -3, -8]);
                let d = self.b.iconst(ty, d);
                let op = self.r.pick(&[BinOp::UDiv, BinOp::SDiv, BinOp::URem, BinOp::SRem]);
                self.b.bin(op, x, d)
            }
            12 => {
                let x = self.value(ty, depth);
                let op = self.r.pick(&[UnOp::Neg, UnOp::Not, UnOp::Abs, UnOp::Popcnt, UnOp::Clz, UnOp::Ctz, UnOp::Bswap, UnOp::Bitrev]);
                self.b.un(op, x)
            }
            13 => {
                let from = self.r.pick(&FLOATS);
                let x = self.value(from, depth);
                self.converted(x, ty)
            }
            14 => {
                let of = self.some_ty();
                let (c, x) = (self.cond(of, 1), self.value(ty, depth));
                let y = if self.r.chance(40) { self.constant(ty) } else { self.value(ty, depth) };
                self.b.ins(Inst::Select(c, x, y))
            }
            15 => {
                let of = self.some_ty();
                let c = self.cond(of, 1);
                let v = self.converted(c, ty);
                if self.r.chance(50) {
                    let x = self.value(ty, depth);
                    let op = self.r.pick(&[BinOp::Add, BinOp::Mul, BinOp::And, BinOp::Or]);
                    return self.b.bin(op, x, v);
                }
                v
            }
            16 => {
                let x = self.leaf(Type::I8);
                let j = self.b.cast(CastOp::Zext, Type::I64, x);
                let at = self.b.ins(Inst::GlobalAddr(self.table, 0));
                let p = self.b.addr(at, j, 1, 0);
                let v = self.b.load(Type::I8, p, 0);
                self.converted(v, ty)
            }
            17 => {
                let from = self.narrower(ty);
                let v = self.value(from, depth);
                let v = self.converted(v, ty);
                let x = self.value(ty, depth);
                let op = self.r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Or, BinOp::Mul]);
                self.b.bin(op, x, v)
            }
            18 => {
                let wide = self.wider(ty);
                let v = self.value(wide, depth);
                self.converted(v, ty)
            }
            _ => {
                let x = self.value(ty, depth);
                let y = if self.r.chance(35) { self.constant(ty) } else { self.value(ty, depth) };
                if self.r.chance(10) {
                    let op = self.r.pick(&[CkOp::SAdd, CkOp::UAdd, CkOp::SSub, CkOp::USub, CkOp::SMul, CkOp::UMul]);
                    return self.b.ins(Inst::Ck(op, x, y));
                }
                let op = self.r.pick(&[BinOp::UAddSat, BinOp::USubSat, BinOp::SAddSat, BinOp::SSubSat, BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::SMin, BinOp::SMax, BinOp::UMin, BinOp::UMax]);
                self.b.bin(op, x, y)
            }
        }
    }
    fn cond(&mut self, ty: Type, depth: u32) -> Value {
        if let Some(kind) = self.kind.filter(|_| self.r.chance(if self.style == Style::Kinds { 90 } else { 60 })) {
            let k = self.r.below(4) as i64;
            let k = self.b.iconst(self.b.f.ty(kind), k);
            let cc = self.r.pick(&[Cc::Ne, Cc::Ne, Cc::Eq, Cc::Eq, Cc::Ult, Cc::Uge, Cc::Sgt, Cc::Sle]);
            return self.b.cmp(cc, kind, k);
        }
        match self.r.below(if depth > 0 { 14 } else { 9 }) {
            0 => {
                let k = self.r.below(MOST as usize) as i64;
                let k = self.b.i64(k);
                let cc = self.r.pick(&[Cc::Ult, Cc::Ne, Cc::Uge]);
                self.b.cmp(cc, self.i, k)
            }
            1 => {
                let (n, k) = (self.r.pick(&self.fixed.clone()[..3]), self.r.below(30) as i64);
                let k = self.b.iconst(self.b.f.ty(n), k);
                self.b.cmp(Cc::Sgt, n, k)
            }
            2 => match (0..REGIONS).find(|k| self.tys[*k] == Type::B1) {
                Some(k) => {
                    let p = self.b.addr(self.ptrs[k], self.i, 1, 0);
                    self.b.load(Type::B1, p, 0)
                }
                None => self.compared(ty),
            },
            9 | 10 => {
                let (c, other) = (self.cond(ty, depth - 1), self.some_ty());
                let d = self.cond(other, depth - 1);
                let op = self.r.pick(&[BinOp::And, BinOp::Or, BinOp::Xor]);
                self.b.bin(op, c, d)
            }
            11 => {
                let x = self.leaf(Type::I32);
                let low = self.b.iconst(Type::I32, 31);
                let by = self.b.bin(BinOp::And, x, low);
                let (one, set) = (self.b.iconst(Type::I32, 1), self.r.next() as i32 as i64);
                let bit = self.b.bin(BinOp::Shl, one, by);
                let set = self.b.iconst(Type::I32, set);
                let v = self.b.bin(BinOp::And, bit, set);
                let zero = self.b.iconst(Type::I32, 0);
                self.b.cmp(Cc::Ne, v, zero)
            }
            _ => self.compared(ty),
        }
    }
    fn compared(&mut self, ty: Type) -> Value {
        let x = self.leaf(ty);
        let y = if self.r.chance(60) { self.constant(ty) } else { self.leaf(ty) };
        if ty.is_float() {
            let cc = self.r.pick(&[Fcc::Lt, Fcc::Ge, Fcc::Eq, Fcc::Le]);
            return self.b.ins(Inst::Fcmp(cc, x, y));
        }
        let cc = self.r.pick(&[Cc::Eq, Cc::Ne, Cc::Slt, Cc::Ult, Cc::Sge, Cc::Ugt, Cc::Sle, Cc::Uge]);
        self.b.cmp(cc, x, y)
    }
}
