use super::cost;
use super::outer::{Class, Nested, Sum};
use super::tiles::Rows;
use super::weave;
use super::widen::{self, Parts};
use crate::loops::edit::*;
use crate::loops::scev::*;
use dream_base::{FxHashMap, Span};
use dream_ir::*;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Mode {
    Vectors(u32),
    Copies,
}

pub struct Built {
    pub blocks: FxHashMap<Block, Block>,
    pub pre: Block,
    pub middle: Block,
    pub count: Value,
    pub back: Vec<Value>,
    pub out: Vec<Value>,
    pub rows: Vec<Rows>,
}

struct Phi {
    param: Value,
    of: Value,
    child: Block,
}

pub struct Jam<'a> {
    f: &'a mut Function,
    n: &'a Nest,
    x: &'a Nested,
    mode: Mode,
    vf: u32,
    span: Span,
    blocks: FxHashMap<Block, Block>,
    pre: Block,
    now: FxHashMap<Value, Value>,
    parts: FxHashMap<Value, Parts>,
    rows: FxHashMap<Value, Parts>,
    masks: FxHashMap<(Value, u32), Parts>,
    phis: Vec<Phi>,
    turned: Vec<Rows>,
    sums: FxHashMap<InstId, Value>,
    apart: FxHashMap<(u32, AliasId), AliasId>,
    domain: u32,
}

impl<'a> Jam<'a> {
    pub fn build(f: &'a mut Function, n: &'a Nest, x: &'a Nested, mode: Mode, vf: u32) -> Option<Built> {
        if mode != Mode::Copies && !x.sums.is_empty() {
            return None;
        }
        let span = f.blocks[x.shape.latch].term_span;
        let pre = f.add_block();
        let mut blocks = FxHashMap::default();
        for &b in &x.blocks {
            let c = f.add_block();
            f.blocks[c].term_span = f.blocks[b].term_span;
            blocks.insert(b, c);
        }
        let domain = f.alias.iter().map(|c| c.domain + 1).max().unwrap_or(0);
        let mut j = Jam { f, n, x, mode, vf, span, blocks, pre, now: FxHashMap::default(), parts: FxHashMap::default(), rows: FxHashMap::default(), masks: FxHashMap::default(), phis: vec![], turned: vec![], sums: FxHashMap::default(), apart: FxHashMap::default(), domain };
        for &b in &x.blocks {
            j.params(b)?;
        }
        for &b in &x.blocks {
            for i in j.f.blocks[b].insts.clone() {
                j.access(b, i)?;
            }
        }
        j.finish()
    }

    fn put(&mut self, b: Block, op: Inst) -> Value {
        append(self.f, b, op, self.span)
    }
    fn emit<R>(&mut self, b: Block, g: impl FnOnce(&mut Emit) -> R) -> R {
        let mut e = Emit::new(self.f, self.span);
        let r = g(&mut e);
        e.append_to(b);
        r
    }
    fn inside(&self, v: Value) -> bool {
        self.n.defined_in(self.x.l, v)
    }
    fn home(&self, v: Value) -> Block {
        if self.inside(v) { self.blocks[&self.n.home[v]] } else { self.pre }
    }
    fn child_of(&self, v: Value) -> Option<Block> {
        if !self.inside(v) {
            return None;
        }
        let l = self.n.loops.of[self.n.home[v]];
        (l != self.x.l).then(|| self.n.shape[l].as_ref().unwrap().header)
    }
    fn split(&self, bytes: u32) -> (u32, u32) {
        let Mode::Vectors(whole) = self.mode else { return (self.vf, 1) };
        let total = self.vf * bytes;
        if total >= whole { (total / whole, whole / bytes) } else { (1, self.vf) }
    }
    fn wrapped(&self, ty: Type) -> Type {
        ty.vec(self.split(ty.scalar_bytes()).1)
    }

    fn params(&mut self, b: Block) -> Option<()> {
        let c = self.blocks[&b];
        for p in self.f.blocks[b].params.clone() {
            let ty = self.f.ty(p);
            let first = b == self.x.shape.header;
            if first || self.x.class(p) != Class::Varying {
                let q = self.f.add_param(c, ty);
                self.now.insert(p, q);
            } else if self.mode == Mode::Copies {
                let list = (0..self.vf).map(|_| self.f.add_param(c, ty)).collect();
                self.rows.insert(p, list);
            } else {
                if ty.is_ptr() || ty == Type::B1 {
                    return None;
                }
                let wide = self.wrapped(ty);
                let list = (0..self.split(ty.scalar_bytes()).0).map(|_| self.f.add_param(c, wide)).collect();
                self.parts.insert(p, list);
            }
        }
        Some(())
    }

    fn scalar(&mut self, v: Value) -> Value {
        if !self.inside(v) {
            return v;
        }
        if let Some(&x) = self.now.get(&v) {
            return x;
        }
        let r = self.copy(v, |s, x| Some(s.scalar(x))).unwrap();
        self.now.insert(v, r);
        r
    }
    fn copy(&mut self, v: Value, mut each: impl FnMut(&mut Self, Value) -> Option<Value>) -> Option<Value> {
        let mut op = self.f.def_inst(v)?;
        let mut xs = vec![];
        self.f.operands(&op, |x| xs.push(x));
        let mut map = Subst::default();
        for x in xs {
            let y = each(self, x)?;
            map.insert(x, y);
        }
        visit_direct(&mut op, |x| *x = get(&map, *x));
        let home = self.home(v);
        Some(self.put(home, op))
    }

    fn row(&mut self, v: Value, k: u32) -> Option<Value> {
        Some(self.each(v)?[k as usize])
    }
    fn each(&mut self, v: Value) -> Option<Parts> {
        if self.x.class(v) == Class::Uniform || !self.inside(v) {
            let s = self.scalar(v);
            return Some(vec![s; self.vf as usize]);
        }
        if let Some(r) = self.rows.get(&v) {
            return Some(r.clone());
        }
        let home = self.home(v);
        let ty = self.f.ty(v);
        let r: Parts = match self.x.class(v) {
            Class::Affine(d) => {
                let s = self.scalar(v);
                (0..self.vf as i64).map(|k| if k == 0 { s } else { self.emit(home, |e| moved(e, s, d.wrapping_mul(k))) }).collect()
            }
            _ if self.now.contains_key(&v) => {
                let s = self.now[&v];
                let by = self.strides(v)?;
                by.into_iter().map(|d| self.emit(home, |e| if ty.is_ptr() { e.ins(Inst::Addr { base: s, index: d, scale: 1, disp: 0 }) } else { e.bin(BinOp::Add, s, d) })).collect()
            }
            _ if self.mode == Mode::Copies || ty.is_ptr() => {
                let hoisted = self.split_address(v)?;
                match hoisted {
                    Some(r) => r,
                    None => (0..self.vf).map(|k| self.copy(v, |s, x| s.row(x, k))).collect::<Option<Parts>>()?,
                }
            }
            _ => {
                let parts = self.vec(v)?;
                let lanes = self.f.ty(parts[0]).lanes();
                (0..self.vf).map(|k| self.put(home, Inst::Extract(parts[(k / lanes) as usize], (k % lanes) as u8))).collect()
            }
        };
        self.rows.insert(v, r.clone());
        Some(r)
    }
    fn strides(&mut self, p: Value) -> Option<Parts> {
        let Def::Param(_, k) = self.f.values[p].def else { return None };
        let step = self.x.steps[k as usize];
        let ty = self.f.ty(p);
        let ty = if ty.is_ptr() { Type::I64 } else { ty };
        let pre = self.pre;
        Some(
            (0..self.vf as i64)
                .map(|k| {
                    self.emit(pre, |e| {
                        let d = emit_poly(e, &step.scale(k));
                        e.cast(CastOp::Trunc, ty, d)
                    })
                })
                .collect(),
        )
    }
    fn split_address(&mut self, v: Value) -> Option<Option<Parts>> {
        let Some(Inst::Addr { base, index, scale, disp }) = self.f.def_inst(v) else { return Some(None) };
        let (Some(child), true) = (self.child_of(v), index.is_some()) else { return Some(None) };
        if self.child_of(base) == Some(child) {
            return Some(None);
        }
        let Some(Inst::Bin(BinOp::Add, a, b)) = self.f.def_inst(index) else { return Some(None) };
        let fixed = |s: &Self, v: Value| s.child_of(v) != Some(child);
        let (still, moving) = if fixed(self, a) && self.x.class(b) == Class::Uniform {
            (a, b)
        } else if fixed(self, b) && self.x.class(a) == Class::Uniform {
            (b, a)
        } else {
            return Some(None);
        };
        let at = self.blocks[&self.n.shape[self.n.loops.of[child]].as_ref().unwrap().pre];
        let by = self.scalar(moving);
        let home = self.home(v);
        let mut out = vec![];
        for k in 0..self.vf {
            let (p, i) = (self.row(base, k)?, self.row(still, k)?);
            let start = self.put(at, Inst::Addr { base: p, index: i, scale, disp });
            out.push(self.put(home, Inst::Addr { base: start, index: by, scale, disp: 0 }));
        }
        Some(Some(out))
    }

    fn splat_const(&mut self, ty: Type, c: i64) -> Value {
        let lanes = self.split(ty.scalar_bytes()).1;
        let pre = self.pre;
        self.emit(pre, |e| e.vconst(ty.vec(lanes), widen::splat_bytes(ty, lanes, c)))
    }
    fn vec(&mut self, v: Value) -> Option<Parts> {
        if let Some(p) = self.parts.get(&v) {
            return Some(p.clone());
        }
        let ty = self.f.ty(v);
        if ty.is_ptr() || ty == Type::B1 {
            return None;
        }
        let (count, lanes) = self.split(ty.scalar_bytes());
        if lanes < 2 {
            return None;
        }
        let r = if !self.inside(v) {
            let c = self.f.as_iconst(v);
            let pre = self.pre;
            let s = match c {
                Some(c) => self.splat_const(ty, c),
                None => self.put(pre, Inst::Splat(ty.vec(lanes), v)),
            };
            vec![s; count as usize]
        } else if self.x.wide.contains(&v) {
            let Def::Param(b, _) = self.f.values[v].def else { return None };
            let list: Parts = (0..count).map(|_| self.f.add_param(self.blocks[&b], ty.vec(lanes))).collect();
            self.phis.extend(list.iter().map(|p| Phi { param: *p, of: v, child: b }));
            list
        } else if self.x.class(v) != Class::Varying && !self.rides(v, 0) {
            let s = self.scalar(v);
            let home = self.home(v);
            let s = self.put(home, Inst::Splat(ty.vec(lanes), s));
            match self.x.class(v) {
                Class::Affine(d) => (0..count)
                    .map(|k| {
                        let pre = self.pre;
                        let c = self.emit(pre, |e| e.vconst(ty.vec(lanes), widen::steps_bytes(ty, lanes, d.wrapping_mul((k * lanes) as i64), d)));
                        self.put(home, Inst::Bin(BinOp::Add, s, c))
                    })
                    .collect(),
                _ => vec![s; count as usize],
            }
        } else if self.x.class(v) == Class::Varying && self.now.contains_key(&v) {
            let (s, home, pre) = (self.now[&v], self.home(v), self.pre);
            let by = self.strides(v)?;
            let s = self.put(home, Inst::Splat(ty.vec(lanes), s));
            by.chunks(lanes as usize)
                .map(|c| {
                    let acc = self.emit(pre, |e| widen::collect(e, c));
                    self.put(home, Inst::Bin(BinOp::Add, s, acc))
                })
                .collect()
        } else {
            self.vector_inst(v, ty, lanes)?
        };
        self.parts.insert(v, r.clone());
        Some(r)
    }
    fn rides(&self, v: Value, depth: u32) -> bool {
        if self.x.wide.contains(&v) {
            return true;
        }
        if self.child_of(v).is_none() || depth > 6 {
            return false;
        }
        match self.f.def_inst(v) {
            Some(Inst::Bin(BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Shl, a, b)) => self.rides(a, depth + 1) || self.rides(b, depth + 1),
            _ => false,
        }
    }
    fn lanewise(&mut self, at: Block, xs: &[Value], mut g: impl FnMut(&[Value]) -> Inst) -> Option<Parts> {
        let all: Vec<Parts> = xs.iter().map(|x| self.vec(*x)).collect::<Option<_>>()?;
        Some(
            (0..all[0].len())
                .map(|k| {
                    let a: Vec<Value> = all.iter().map(|p| p[k]).collect();
                    self.put(at, g(&a))
                })
                .collect(),
        )
    }
    fn vector_inst(&mut self, v: Value, ty: Type, lanes: u32) -> Option<Parts> {
        let op = self.f.def_inst(v)?;
        let at = self.home(v);
        match op {
            Inst::Bin(o @ (BinOp::UDiv | BinOp::URem), a, b) => {
                let d = self.f.as_iconst(b).filter(|d| *d > 0 && (*d as u64).is_power_of_two())?;
                let (o, c) = if o == BinOp::UDiv { (BinOp::LShr, d.trailing_zeros() as i64) } else { (BinOp::And, d - 1) };
                let c = self.splat_const(ty, c);
                self.lanewise(at, &[a], |x| Inst::Bin(o, x[0], c))
            }
            Inst::Bin(BinOp::Mul, a, b) if self.x.halves.contains(&v) => {
                let low = self.splat_const(ty, u32::MAX as i64);
                let (a, b) = (self.lanewise(at, &[a], |x| Inst::Bin(BinOp::And, x[0], low))?, self.lanewise(at, &[b], |x| Inst::Bin(BinOp::And, x[0], low))?);
                Some(a.into_iter().zip(b).map(|(a, b)| self.put(at, Inst::Bin(BinOp::Mul, a, b))).collect())
            }
            Inst::Bin(o, a, b) if !o.is_div() && cost::supported(self.f, &op) => self.lanewise(at, &[a, b], |x| Inst::Bin(o, x[0], x[1])),
            Inst::Un(o, a) if cost::supported(self.f, &op) => self.lanewise(at, &[a], |x| Inst::Un(o, x[0])),
            Inst::Fma(a, b, c) => self.lanewise(at, &[a, b, c], |x| Inst::Fma(x[0], x[1], x[2])),
            Inst::Select(c, a, b) => {
                let (x, y) = (self.vec(a)?, self.vec(b)?);
                if self.x.class(c) == Class::Uniform {
                    let c = self.scalar(c);
                    let w = Type::int_of_bytes(ty.scalar_bytes());
                    let one = self.put(at, Inst::Cast(CastOp::Zext, w, c));
                    let all = self.put(at, Inst::Un(UnOp::Neg, one));
                    let m = self.put(at, Inst::Splat(w.vec(lanes), all));
                    return Some((0..x.len()).map(|k| self.put(at, Inst::Select(m, x[k], y[k]))).collect());
                }
                let m = self.mask(c, ty.scalar_bytes())?;
                Some((0..x.len()).map(|k| self.put(at, Inst::Select(m[k], x[k], y[k]))).collect())
            }
            Inst::Cast(o, to, a) => self.vector_cast(v, at, o, to, a, lanes),
            _ => None,
        }
    }
    fn vector_cast(&mut self, v: Value, at: Block, o: CastOp, to: Type, a: Value, lanes: u32) -> Option<Parts> {
        let from = self.f.ty(a);
        if from.is_ptr() || to.is_ptr() {
            return None;
        }
        if from == Type::B1 {
            let m = self.mask(a, to.scalar_bytes())?;
            return match o {
                CastOp::Sext => Some(m),
                CastOp::Zext => {
                    let one = self.splat_const(to, 1);
                    Some(m.into_iter().map(|x| self.put(at, Inst::Bin(BinOp::And, x, one))).collect())
                }
                _ => None,
            };
        }
        if matches!(o, CastOp::UiToFp | CastOp::SiToFp) && from == Type::I64 {
            let signed = *self.x.small.get(&v)?;
            let x = self.vec(a)?;
            return (to == Type::F64).then(|| self.emit(at, |e| x.into_iter().map(|x| small_to_float(e, x, signed)).collect()));
        }
        if !cost::supported(self.f, &Inst::Cast(o, to, a)) {
            return None;
        }
        let x = self.vec(a)?;
        Some(match o {
            CastOp::Zext | CastOp::Sext if from.scalar_bytes() < to.scalar_bytes() => self.emit(at, |e| widen::extend(e, x, to, lanes, o == CastOp::Sext)),
            CastOp::Trunc => self.emit(at, |e| widen::truncate(e, x, to)),
            CastOp::Bitcast => x.into_iter().map(|x| self.put(at, Inst::Cast(o, to.vec(lanes), x))).collect(),
            CastOp::FpToSi | CastOp::FpToUi if to.scalar_bytes() < 4 => return None,
            _ => self.emit(at, |e| widen::convert(e, x, o, to, lanes)),
        })
    }

    fn natural(&self, v: Value) -> Option<u32> {
        match self.f.def_inst(v)? {
            Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _) if self.f.ty(a) != Type::B1 => Some(self.f.ty(a).scalar_bytes()),
            Inst::Bin(_, a, b) => self.natural(a).or_else(|| self.natural(b)),
            Inst::Un(_, a) => self.natural(a),
            _ => None,
        }
    }
    fn mask(&mut self, v: Value, w: u32) -> Option<Parts> {
        if let Some(m) = self.masks.get(&(v, w)) {
            return Some(m.clone());
        }
        let own = self.natural(v)?;
        let at = self.home(v);
        let ity = Type::int_of_bytes(w);
        let lanes = self.split(w).1;
        let r = if own != w {
            let m = self.mask(v, own)?;
            self.emit(at, |e| if own < w { widen::extend(e, m, ity, lanes, true) } else { widen::truncate(e, m, ity) })
        } else {
            match self.f.def_inst(v)? {
                Inst::Cmp(cc, a, b) if self.f.ty(a) != Type::B1 => self.lanewise(at, &[a, b], |x| Inst::Cmp(cc, x[0], x[1]))?,
                Inst::Fcmp(cc, a, b) => self.lanewise(at, &[a, b], |x| Inst::Fcmp(cc, x[0], x[1]))?,
                Inst::Bin(o @ (BinOp::And | BinOp::Or | BinOp::Xor), a, b) => {
                    let (x, y) = (self.mask(a, w)?, self.mask(b, w)?);
                    x.into_iter().zip(y).map(|(x, y)| self.put(at, Inst::Bin(o, x, y))).collect()
                }
                Inst::Un(UnOp::Not, a) => {
                    let x = self.mask(a, w)?;
                    x.into_iter().map(|x| self.put(at, Inst::Un(UnOp::Not, x))).collect()
                }
                _ => return None,
            }
        };
        self.masks.insert((v, w), r.clone());
        Some(r)
    }

    fn flags(&self, m: Mem, ty: Type) -> Mem {
        let depth = self.n.loops.loops[self.x.l].depth;
        let mut a = m.alias;
        while a.is_some() && self.f.alias_chain(a).any(|c| c.depth >= depth) {
            a = self.f.alias[a].parent;
        }
        Mem { alias: a, align_log2: m.align_log2.min(ty.bytes().trailing_zeros() as u8), ..m }
    }
    fn access(&mut self, b: Block, i: InstId) -> Option<()> {
        let at = self.blocks[&b];
        let span = std::mem::replace(&mut self.span, self.f.spans[i]);
        match self.f.insts[i].op {
            Inst::Load(ty, p, off, mem) => {
                let v = self.f.insts[i].first;
                let mem = self.flags(mem, ty);
                if self.x.sums.iter().any(|s| s.load == i) {
                    let q = self.scalar(p);
                    let r = self.put(at, Inst::Load(ty, q, off, mem));
                    self.sums.insert(i, r);
                } else if self.x.class(v) == Class::Uniform {
                    let q = self.scalar(p);
                    let r = self.put(at, Inst::Load(ty, q, off, mem));
                    self.now.insert(v, r);
                } else {
                    self.load(at, i, ty, p, off, mem)?;
                }
            }
            Inst::Store(x, p, off, mem) => {
                let mem = self.flags(mem, self.f.ty(x));
                if let Some(s) = self.x.sums.iter().find(|s| s.store == i) {
                    let mut sum = self.sums[&s.load];
                    for k in 0..self.vf {
                        let mut known = Subst::default();
                        known.insert(self.f.insts[s.load].first, sum);
                        sum = self.summed(x, k, s, &mut known)?;
                    }
                    let q = self.scalar(p);
                    let op = self.f.make_inst(Inst::Store(sum, q, off, mem), &[], self.span);
                    self.f.blocks[at].insts.push(op);
                } else {
                    self.store(at, i, x, p, off, mem)?;
                }
            }
            _ => {}
        }
        self.span = span;
        Some(())
    }
    fn summed(&mut self, v: Value, k: u32, s: &Sum, known: &mut Subst) -> Option<Value> {
        if !s.along.contains(&v) {
            return self.row(v, k);
        }
        if let Some(x) = known.get(&v) {
            return Some(*x);
        }
        let r = self.copy(v, |g, x| g.summed(x, k, s, known))?;
        known.insert(v, r);
        Some(r)
    }
    fn load(&mut self, at: Block, i: InstId, ty: Type, p: Value, off: i32, mem: Mem) -> Option<()> {
        let v = self.f.insts[i].first;
        let size = ty.bytes() as i64;
        if self.mode == Mode::Copies {
            let each = self.each(p)?;
            let own = self.own_classes(i, mem);
            let list: Parts = each.into_iter().zip(own).map(|(q, mem)| self.put(at, Inst::Load(ty, q, off, mem))).collect();
            self.rows.insert(v, list);
            return Some(());
        }
        let (count, lanes) = self.split(ty.scalar_bytes());
        if lanes < 2 {
            return None;
        }
        let wide = ty.vec(lanes);
        let list: Parts = match self.x.class(p) {
            Class::Affine(d) if d == size || d == -size => {
                let q = self.scalar(p);
                (0..count)
                    .map(|k| {
                        let first = if d > 0 { k * lanes } else { (k + 1) * lanes - 1 };
                        let x = self.put(at, Inst::Load(wide, q, i32::try_from(off as i64 + first as i64 * d).ok()?, mem));
                        Some(if d > 0 { x } else { self.reversed(at, x) })
                    })
                    .collect::<Option<_>>()?
            }
            _ => {
                let rows = self.each(p)?;
                rows.chunks(lanes as usize)
                    .map(|c| {
                        let each: Parts = c.iter().map(|q| self.put(at, Inst::Load(ty, *q, off, mem))).collect();
                        let all = self.emit(at, |e| widen::collect(e, &each));
                        if self.x.runs.contains(&i) && weave::turns(lanes, ty.bytes()) {
                            self.turned.push(Rows { all, loads: each });
                        }
                        all
                    })
                    .collect()
            }
        };
        self.parts.insert(v, list);
        Some(())
    }
    fn own_classes(&mut self, i: InstId, mem: Mem) -> Vec<Mem> {
        if !self.x.reuses || !self.x.apart.contains(&i) {
            return vec![mem; self.vf as usize];
        }
        let (domain, depth) = (self.domain, self.n.loops.loops[self.x.l].depth);
        (0..self.vf)
            .map(|class| {
                let f = &mut *self.f;
                let alias = *self.apart.entry((class, mem.alias)).or_insert_with(|| f.alias.push(AliasClass { domain, class, depth, parent: mem.alias, owned: false }));
                Mem { alias, ..mem }
            })
            .collect()
    }
    fn reversed(&mut self, at: Block, x: Value) -> Value {
        let l = self.f.ty(x).lanes() as u8;
        self.emit(at, |e| e.shuffle(x, x, (0..l).rev().collect()))
    }
    fn store(&mut self, at: Block, i: InstId, x: Value, p: Value, off: i32, mem: Mem) -> Option<()> {
        let ty = self.f.ty(x);
        let write = |s: &mut Self, v: Value, q: Value, off: i32, mem: Mem| {
            let i = s.f.make_inst(Inst::Store(v, q, off, mem), &[], s.span);
            s.f.blocks[at].insts.push(i);
        };
        if self.mode == Mode::Copies {
            let (vs, ps) = (self.each(x)?, self.each(p)?);
            let own = self.own_classes(i, mem);
            for ((v, q), mem) in vs.into_iter().zip(ps).zip(own) {
                write(self, v, q, off, mem);
            }
            return Some(());
        }
        let size = ty.bytes() as i64;
        let Class::Affine(d) = self.x.class(p) else { return None };
        if d.unsigned_abs() != size as u64 {
            return None;
        }
        let parts = self.vec(x)?;
        let lanes = self.f.ty(parts[0]).lanes();
        let q = self.scalar(p);
        for (k, v) in parts.into_iter().enumerate() {
            let k = k as u32;
            let first = if d > 0 { k * lanes } else { (k + 1) * lanes - 1 };
            let v = if d > 0 { v } else { self.reversed(at, v) };
            write(self, v, q, i32::try_from(off as i64 + first as i64 * d).ok()?, mem);
        }
        Some(())
    }

    fn passed(&mut self, to: Block, args: &[Value]) -> Option<Vec<Value>> {
        let mut out = vec![];
        for (k, &a) in args.iter().enumerate() {
            let p = self.f.blocks[to].params[k];
            match self.x.class(p) {
                Class::Varying if self.mode == Mode::Copies => out.extend(self.each(a)?),
                Class::Varying => out.extend(self.vec(a)?),
                _ => out.push(self.scalar(a)),
            }
        }
        Some(out)
    }
    fn finish(mut self) -> Option<Built> {
        let x = self.x;
        let sh = &x.shape;
        let mut edges: Vec<(Block, Block, Vec<Value>)> = vec![];
        for &b in &x.blocks {
            if b == sh.latch {
                continue;
            }
            let mut out = vec![];
            self.f.successors(b, |t| out.push((t.block, self.f.vals[t.args].to_vec())));
            if let Term::Br { cond, .. } = self.f.blocks[b].term {
                self.scalar(cond);
            }
            for (t, args) in out {
                let args = self.passed(t, &args)?;
                edges.push((b, t, args));
            }
        }
        let leaving = edge_args(self.f, sh.latch, self.x.exit).to_vec();
        let mut left = vec![];
        for v in leaving {
            left.push(self.last(v)?);
        }
        let mut k = 0;
        while k < self.phis.len() {
            let Phi { param, of, child } = self.phis[k];
            let Def::Param(_, at) = self.f.values[of].def else { unreachable!() };
            let n = self.n;
            let shape = n.shape[n.loops.of[child]].as_ref().unwrap();
            let part = self.parts[&of].iter().position(|p| *p == param).unwrap();
            for from in [shape.pre, shape.latch] {
                let v = edge_args(self.f, from, child)[at as usize];
                let x = self.vec(v)?[part];
                edges.iter_mut().find(|e| e.0 == from && e.1 == child).unwrap().2.push(x);
            }
            k += 1;
        }
        let (pre, latch, header) = (self.pre, self.blocks[&sh.latch], self.blocks[&sh.header]);
        let start = edge_args(self.f, sh.pre, sh.header).to_vec();
        let mut back = vec![];
        for (k, p) in self.f.blocks[sh.header].params.clone().into_iter().enumerate() {
            let step = self.x.steps[k].scale(self.vf as i64);
            let ty = self.f.ty(p);
            let s = self.now[&p];
            let next = match step.as_const() {
                Some(d) => self.emit(latch, |e| moved(e, s, d)),
                None => {
                    let d = self.emit(pre, |e| {
                        let d = emit_poly(e, &step);
                        if ty.is_ptr() { d } else { e.cast(CastOp::Trunc, ty, d) }
                    });
                    self.emit(latch, |e| if ty.is_ptr() { e.ins(Inst::Addr { base: s, index: d, scale: 1, disp: 0 }) } else { e.bin(BinOp::Add, s, d) })
                }
            };
            back.push(next);
        }
        let zero = self.emit(pre, |e| e.iconst(Type::I64, 0));
        let k = self.f.add_param(header, Type::I64);
        let vf = self.vf as i64;
        let count = self.emit(latch, |e| e.bini(BinOp::Add, k, vf));
        let mut first = start;
        first.push(zero);
        let resumed = back.clone();
        back.push(count);
        let into = Target { block: header, args: self.f.vals.extend(first) };
        self.f.blocks[pre].term = Term::Jump(into);
        self.f.blocks[pre].term_span = self.span;
        for &b in &x.blocks {
            if b == sh.latch {
                continue;
            }
            let c = self.blocks[&b];
            let mut to = |s: &mut Self, t: Block| {
                let k = edges.iter().position(|e| e.0 == b && e.1 == t).unwrap();
                let args = edges.remove(k).2;
                Target { block: s.blocks[&t], args: s.f.vals.extend(args) }
            };
            self.f.blocks[c].term = match self.f.blocks[b].term {
                Term::Jump(t) => Term::Jump(to(&mut self, t.block)),
                Term::Br { cond, then, els, hint } => {
                    let cond = self.scalar(cond);
                    Term::Br { cond, then: to(&mut self, then.block), els: to(&mut self, els.block), hint }
                }
                _ => unreachable!(),
            };
        }
        let middle = self.f.add_block();
        let out: Vec<Value> = resumed.into_iter().chain(left).collect();
        for v in &out {
            let ty = self.f.ty(*v);
            self.f.add_param(middle, ty);
        }
        Some(Built { blocks: self.blocks, pre, middle, count, back, out, rows: self.turned })
    }
    fn last(&mut self, v: Value) -> Option<Value> {
        if self.x.class(v) == Class::Uniform || !self.inside(v) {
            return Some(self.scalar(v));
        }
        let at = self.blocks[&self.x.shape.latch];
        if let Class::Affine(d) = self.x.class(v) {
            let s = self.scalar(v);
            let far = d.wrapping_mul(self.vf as i64 - 1);
            return Some(self.emit(at, |e| moved(e, s, far)));
        }
        if self.mode == Mode::Copies || self.f.ty(v).is_ptr() || self.now.contains_key(&v) {
            return Some(*self.each(v)?.last().unwrap());
        }
        let x = *self.vec(v)?.last().unwrap();
        let l = self.f.ty(x).lanes();
        Some(self.put(at, Inst::Extract(x, l as u8 - 1)))
    }
}

fn moved(e: &mut Emit, s: Value, d: i64) -> Value {
    if !e.f.ty(s).is_ptr() {
        return e.bini(BinOp::Add, s, d);
    }
    match i32::try_from(d) {
        Ok(disp) => e.ins(Inst::Addr { base: s, index: Value::NONE, scale: 1, disp }),
        Err(_) => {
            let index = e.iconst(Type::I64, d);
            e.ins(Inst::Addr { base: s, index, scale: 1, disp: 0 })
        }
    }
}

const TWO_52: u64 = 0x4330_0000_0000_0000;
const TWO_52_AND_51: u64 = 0x4338_0000_0000_0000;

fn small_to_float(e: &mut Emit, x: Value, signed: bool) -> Value {
    let ty = e.f.ty(x);
    let lanes = ty.lanes();
    let to = Type::F64.vec(lanes);
    let magic = if signed { TWO_52_AND_51 } else { TWO_52 } as i64;
    let bits = e.vconst(ty, widen::splat_bytes(Type::I64, lanes, magic));
    let base = e.vconst(to, widen::splat_bytes(Type::I64, lanes, magic));
    let y = e.ins(Inst::Bin(if signed { BinOp::Add } else { BinOp::Or }, x, bits));
    let y = e.ins(Inst::Cast(CastOp::Bitcast, to, y));
    e.ins(Inst::Bin(BinOp::FSub, y, base))
}
