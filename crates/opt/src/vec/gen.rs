use super::plan::*;
use super::weave;
use super::widen::{self, Parts};
use crate::loops::edit::*;
use crate::loops::licm::{speculative, unclaimed};
use crate::loops::poly::Poly;
use crate::loops::scev::*;
use dream_base::{FxHashMap, FxHashSet, List, Span};
use dream_cpu::Width;
use dream_ir::*;

struct Phi {
    param: Value,
    init: Value,
    next: Value,
}

pub(super) struct Gen<'a> {
    pub(super) f: &'a mut Function,
    n: &'a Nest,
    pub(super) p: &'a Plan,
    pub(super) slim: FxHashMap<(Value, Type), Parts>,
    pre: Vec<InstId>,
    body: Vec<InstId>,
    in_pre: bool,
    span: Span,
    header: Block,
    phis: Vec<Phi>,
    scalar: FxHashMap<Value, Value>,
    parts: FxHashMap<Value, Parts>,
    masks: FxHashMap<(Value, u32), Parts>,
    evens: FxHashMap<(Value, u32), Parts>,
    apart: FxHashMap<u32, Vec<Parts>>,
    block_masks: FxHashMap<(Block, u32), Option<Parts>>,
    edge_masks: FxHashMap<(Block, Block, u32), Option<Parts>>,
    group_loads: FxHashMap<(u32, u32), Value>,
    neighbours: FxHashMap<InstId, Vec<Parts>>,
    quarters: FxHashMap<(Value, u32), Value>,
    bits_loaded: FxHashMap<InstId, Parts>,
    ivs: FxHashMap<(Value, Type), Parts>,
    red_acc: Vec<Acc>,
    sums: Vec<(Value, Value)>,
    rec_phi: FxHashMap<Value, Value>,
    overflow: FxHashMap<u32, Parts>,
    lanes: FxHashMap<(Value, u32), Value>,
    pairs: FxHashMap<(Value, u32), Value>,
    left: Option<Value>,
    turns: Value,
    left_masks: FxHashMap<Lanes, Value>,
    first_domain: u32,
    known_apart: FxHashMap<(u32, u32, AliasId), AliasId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct Lanes {
    bytes: u32,
    count: u32,
    from: u32,
    factor: u32,
    down: bool,
}

#[derive(Default, Clone)]
struct Acc {
    phis: Parts,
    next: Parts,
    scalar: Option<(Value, Value)>,
    guard: Parts,
    room: Option<Value>,
    guard_next: Parts,
}

pub struct Done {
    pub scalar_header: Block,
    pub vector_header: Block,
}

pub fn identity(op: RedOp, ty: Type) -> i64 {
    let b = ty.scalar_bits();
    let max = if b == 64 { i64::MAX } else { (1i64 << (b - 1)) - 1 };
    match op {
        RedOp::Add | RedOp::Or | RedOp::Xor | RedOp::UMax => 0,
        RedOp::Mul => 1,
        RedOp::And | RedOp::UMin => -1,
        RedOp::SMin => max,
        RedOp::SMax => -max - 1,
        _ => 0,
    }
}

fn ends_in_reach(ty: Type, off: i32) -> bool {
    off.checked_add(ty.bytes() as i32).is_some()
}

impl Gen<'_> {
    pub(super) fn ins(&mut self, op: Inst) -> Value {
        let tys = self.f.result_types(&op).expect("not a call");
        let i = self.f.make_inst(op, tys.as_slice(), self.span);
        if self.in_pre { self.pre.push(i) } else { self.body.push(i) }
        self.f.insts[i].first
    }
    pub(super) fn emit<R>(&mut self, g: impl FnOnce(&mut Emit) -> R) -> R {
        let out = std::mem::take(if self.in_pre { &mut self.pre } else { &mut self.body });
        let mut e = Emit { f: self.f, out, span: self.span };
        let r = g(&mut e);
        let out = e.out;
        *(if self.in_pre { &mut self.pre } else { &mut self.body }) = out;
        r
    }
    pub(super) fn hoisted<R>(&mut self, g: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.in_pre, true);
        let r = g(self);
        self.in_pre = was;
        r
    }
    pub(super) fn inside(&self, v: Value) -> bool {
        self.n.defined_in(self.p.l, v)
    }
    pub(super) fn split(&self, bytes: u32) -> (u32, u32) {
        let total = self.p.vf * bytes;
        if total >= self.p.vector { (total / self.p.vector, self.p.vector / bytes) } else { (1, self.p.vf) }
    }
    fn phi(&mut self, ty: Type, init: Value) -> Value {
        let param = self.f.add_param(self.header, ty);
        self.phis.push(Phi { param, init, next: Value::NONE });
        param
    }
    fn set_next(&mut self, param: Value, next: Value) {
        self.phis.iter_mut().find(|p| p.param == param).unwrap().next = next;
    }
    pub(super) fn splat(&mut self, v: Value, lanes: u32) -> Value {
        let ty = self.f.ty(v).vec(lanes);
        self.hoisted(|g| g.ins(Inst::Splat(ty, v)))
    }
    pub(super) fn splat_const(&mut self, ty: Type, lanes: u32, c: i64) -> Value {
        self.hoisted(|g| g.emit(|e| if lanes == 1 { e.iconst(ty, c) } else { e.vconst(ty.vec(lanes), widen::splat_bytes(ty, lanes, c)) }))
    }

    fn scalar(&mut self, v: Value) -> Value {
        if !self.inside(v) {
            return v;
        }
        if let Some(&x) = self.scalar.get(&v) {
            return x;
        }
        let r = match self.f.values[v].def {
            Def::Param(b, k) => {
                debug_assert_eq!(b, self.p.shape.header);
                let Header::Iv(step) = self.p.headers[k as usize] else { unreachable!("{v} is not an induction variable") };
                let init = edge_args(self.f, self.p.shape.pre, b)[k as usize];
                let ty = self.f.ty(v);
                let phi = self.phi(ty, init);
                self.scalar.insert(v, phi);
                let by = step.scale(self.p.vf as i64);
                let next = self.advance(phi, &by);
                self.set_next(phi, next);
                return phi;
            }
            Def::Inst(i, _) => {
                let op = self.f.insts[i].op;
                let mut map = Subst::default();
                let mut xs = vec![];
                self.f.operands(&op, |x| xs.push(x));
                for x in xs {
                    let y = self.scalar(x);
                    map.insert(x, y);
                }
                let mut op = match op {
                    Inst::Ck(o, a, b) => Inst::Bin(o.wrapping(), a, b),
                    o => o,
                };
                visit_direct(&mut op, |x| *x = get(&map, *x));
                let was = std::mem::replace(&mut self.in_pre, false);
                let r = self.ins(op);
                self.in_pre = was;
                r
            }
        };
        self.scalar.insert(v, r);
        r
    }
    fn advance(&mut self, phi: Value, by: &Poly) -> Value {
        let ty = self.f.ty(phi);
        let by_v = self.hoisted(|g| {
            let w = g.emit(|e| emit_int(e, by));
            if ty.scalar_bits() < 64 { g.emit(|e| if let Some(c) = by.as_const() { e.iconst(ty, c) } else { e.cast(CastOp::Trunc, ty, w) }) } else { w }
        });
        let was = std::mem::replace(&mut self.in_pre, false);
        let r = if ty.is_ptr() {
            match by.as_const().and_then(|c| i32::try_from(c).ok()) {
                Some(c) => self.ins(Inst::Addr { base: phi, index: Value::NONE, scale: 1, disp: c }),
                None => self.ins(Inst::Addr { base: phi, index: by_v, scale: 1, disp: 0 }),
            }
        } else {
            self.ins(Inst::Bin(BinOp::Add, phi, by_v))
        };
        self.in_pre = was;
        r
    }

    fn steps(&mut self, step: &Poly, ty: Type, lanes: u32, turns: i64) -> Value {
        if let Some(d) = step.as_const() {
            return self.splat_const(ty, lanes, d.wrapping_mul(turns));
        }
        let by = self.hoisted(|g| {
            g.emit(|e| {
                let by = emit_int(e, step);
                let by = e.bini(BinOp::Mul, by, turns);
                e.cast(CastOp::Trunc, ty, by)
            })
        });
        self.splat(by, lanes)
    }

    pub(super) fn vector_iv(&mut self, v: Value, ty: Type) -> Parts {
        if let Some(p) = self.ivs.get(&(v, ty)) {
            return p.clone();
        }
        let (_, step) = self.p.polys[&v];
        let (count, lanes) = self.split(ty.scalar_bytes());
        let whole = self.p.vf as i64;
        let (first, each): (i64, i64) = if self.p.mirrored { (whole - 1, -1) } else { (0, 1) };
        let Def::Param(b, k) = self.f.values[v].def else { unreachable!() };
        let init = edge_args(self.f, self.p.shape.pre, b)[k as usize];
        let start = self.hoisted(|g| {
            let init = if g.f.ty(init) == ty { init } else { g.ins(Inst::Cast(CastOp::Trunc, ty, init)) };
            let s = g.splat(init, lanes);
            let c = match step.as_const() {
                Some(d) => g.emit(|e| e.vconst(ty.vec(lanes), widen::steps_bytes(ty, lanes, first.wrapping_mul(d), each.wrapping_mul(d)))),
                None => {
                    let by = g.steps(&step, ty, lanes, 1);
                    let turns = g.emit(|e| e.vconst(ty.vec(lanes), widen::steps_bytes(ty, lanes, first, each)));
                    g.ins(Inst::Bin(BinOp::Mul, by, turns))
                }
            };
            g.ins(Inst::Bin(BinOp::Add, s, c))
        });
        let phi = self.phi(ty.vec(lanes), start);
        let mut parts = vec![phi];
        let was = std::mem::replace(&mut self.in_pre, false);
        for j in 1..count {
            let c = self.steps(&step, ty, lanes, each * (j * lanes) as i64);
            let x = self.ins(Inst::Bin(BinOp::Add, phi, c));
            parts.push(x);
        }
        let c = self.steps(&step, ty, lanes, whole);
        let next = self.ins(Inst::Bin(BinOp::Add, phi, c));
        self.in_pre = was;
        self.set_next(phi, next);
        self.ivs.insert((v, ty), parts.clone());
        parts
    }

    pub(super) fn vec(&mut self, v: Value) -> Parts {
        if let Some(p) = self.parts.get(&v) {
            return p.clone();
        }
        let ty = self.f.ty(v);
        let (count, lanes) = self.split(ty.scalar_bytes());
        let r = if !self.inside(v) {
            let s = match self.f.def_inst(v) {
                Some(Inst::Iconst(ty, c)) => self.splat_const(ty, lanes, c),
                _ => self.splat(v, lanes),
            };
            vec![s; count as usize]
        } else if self.p.scans.contains_key(&v) {
            self.scanned(v)
        } else if let Some(&(op, x, y)) = self.p.minmax.get(&v) {
            self.lanewise(&[x, y], |g, a| g.ins(Inst::Bin(op, a[0], a[1])))
        } else if self.p.polys.contains_key(&v) {
            self.vector_iv(v, ty)
        } else if let Some(&link) = self.p.let_in.get(&v) {
            self.vec(link)
        } else {
            match self.f.values[v].def {
                Def::Param(b, k) if b == self.p.shape.header => self.header_vec(v, k),
                Def::Param(b, k) => self.blend(b, k),
                Def::Inst(i, _) => self.inst_vec(i),
            }
        };
        debug_assert!(r.len() == count as usize && r.iter().all(|x| self.f.ty(*x) == ty.vec(lanes)), "{v}: {:?}", r.iter().map(|x| self.f.ty(*x)).collect::<Vec<_>>());
        self.parts.insert(v, r.clone());
        r
    }
    fn header_vec(&mut self, v: Value, k: u32) -> Parts {
        match self.p.headers[k as usize] {
            Header::Red(r) => self.red_acc[r].phis.clone(),
            Header::Rec(next) => {
                let ty = self.f.ty(v);
                let (_, lanes) = self.split(ty.scalar_bytes());
                let phi = self.rec_phi[&v];
                let cur = self.vec(next);
                let mut prev = phi;
                let mask: Vec<u8> = (0..lanes as u8).map(|j| lanes as u8 - 1 + j).collect();
                let mut out = vec![];
                for c in cur {
                    let m = mask.clone();
                    out.push(self.emit(|e| e.shuffle(prev, c, m)));
                    prev = c;
                }
                out
            }
            Header::Sum(_) => unreachable!("a sum in order has no lanes"),
            Header::Doubled => unreachable!("{v} is used as a place of bits only"),
            Header::Iv(_) => unreachable!("induction variable {v} without a constant step"),
        }
    }
    fn scanned(&mut self, next: Value) -> Parts {
        let Scan { param, op, steps } = self.p.scans[&next].clone();
        let ty = self.f.ty(next);
        let (count, lanes) = self.split(ty.scalar_bytes());
        let idempotent = !matches!(op, RedOp::Add | RedOp::Mul | RedOp::Xor);
        let none = (!idempotent).then(|| self.splat_const(ty, lanes, identity(op, ty)));
        let mut sums: Option<Parts> = None;
        for t in steps {
            let mut x = self.vec(t.term);
            if t.neg {
                x = x.into_iter().map(|x| self.ins(Inst::Un(UnOp::Neg, x))).collect();
            }
            if let Some(gate) = self.gate(t.gate, param, ty.scalar_bytes()) {
                let same = self.splat_const(ty, lanes, identity(op, ty));
                x = x.into_iter().zip(gate).map(|(x, g)| self.ins(Inst::Select(g, x, same))).collect();
            }
            sums = Some(match sums {
                None => x,
                Some(s) => s.into_iter().zip(x).map(|(a, b)| self.ins(Inst::Bin(bin_of(op), a, b))).collect(),
            });
        }
        let mut before = self.rec_phi[&param];
        let mut out = vec![];
        for mut x in sums.unwrap() {
            let mut half = 1;
            while half < lanes {
                let below = |t: u32| if t & half != 0 { (t & !(half - 1)) - 1 } else if idempotent { t } else { lanes };
                let lower = self.emit(|e| e.shuffle(x, none.unwrap_or(x), (0..lanes).map(|t| below(t) as u8).collect()));
                x = self.ins(Inst::Bin(bin_of(op), x, lower));
                half *= 2;
            }
            let all = self.emit(|e| e.shuffle(x, x, vec![lanes as u8 - 1; lanes as usize]));
            out.push(self.ins(Inst::Bin(bin_of(op), before, x)));
            before = self.ins(Inst::Bin(bin_of(op), before, all));
        }
        debug_assert_eq!(out.len(), count as usize);
        self.set_next(self.rec_phi[&param], before);
        self.parts.insert(next, out.clone());
        if let Def::Inst(i, _) = self.f.values[next].def
            && self.p.flagged.contains(&i)
        {
            self.inst_vec(i);
        }
        out
    }
    fn lanewise(&mut self, xs: &[Value], mut g: impl FnMut(&mut Self, &[Value]) -> Value) -> Parts {
        let ps: Vec<Parts> = xs.iter().map(|x| self.vec(*x)).collect();
        (0..ps[0].len())
            .map(|j| {
                let a: Vec<Value> = ps.iter().map(|p| p[j]).collect();
                g(self, &a)
            })
            .collect()
    }

    fn regroup(&mut self, parts: Parts, to: u32) -> Parts {
        let ty = self.f.ty(parts[0]);
        let from = ty.lanes();
        if from == to {
            return parts;
        }
        if from > to {
            let mut out = vec![];
            for p in parts {
                if let Some(pieces) = self.narrow_loads(p, to) {
                    out.extend(pieces);
                    continue;
                }
                for k in 0..from / to {
                    let mask: Vec<u8> = (0..to).map(|j| (k * to + j) as u8).collect();
                    out.push(self.emit(|e| e.shuffle(p, p, mask)));
                }
            }
            return out;
        }
        self.emit(|e| widen::regroup(e, parts, to))
    }
    fn narrow_loads(&mut self, v: Value, to: u32) -> Option<Parts> {
        let Def::Inst(i, 0) = self.f.values[v].def else { return None };
        let Inst::Load(ty, p, off, mem) = self.f.insts[i].op else { return None };
        if !ends_in_reach(ty, off) {
            return None;
        }
        let at = self.body.iter().rposition(|x| *x == i).filter(|_| !self.in_pre)?;
        let piece = ty.scalar().vec(to);
        let insts: Vec<InstId> = (0..ty.lanes() / to).map(|k| self.f.make_inst(Inst::Load(piece, p, off + (k * piece.bytes()) as i32, mem), &[piece], self.span)).collect();
        let pieces: Parts = insts.iter().map(|i| self.f.insts[*i].first).collect();
        if !mem.has(Mem::ONCE) {
            self.body.splice(at..at, insts);
            return Some(pieces);
        }
        let after = self.body.split_off(at);
        self.body.extend(insts);
        self.emit(|e| widen::regroup(e, pieces.clone(), ty.lanes()));
        let joined = self.body.pop().unwrap();
        self.f.insts[i].op = self.f.insts[joined].op;
        self.body.extend(after);
        Some(pieces)
    }
    fn in_halves(&mut self, parts: Parts, to: u32) -> Parts {
        let ty = self.f.ty(parts[0]);
        let lanes = self.split(to).1;
        if !self.p.halves_are_free || self.in_pre || ty.bytes() < Width::B64.bytes() || ty.lanes() != 2 * lanes || !parts.iter().all(|x| self.may_be_halved(*x, 0)) {
            return parts;
        }
        parts.into_iter().flat_map(|x| self.halved(x, lanes)).collect()
    }
    fn is_used_once(&self, v: Value) -> bool {
        if !self.p.halves_are_free {
            return false;
        }
        let mut uses = 0;
        let mut count = |x: Value| uses += u32::from(x == v);
        for b in &self.p.blocks {
            self.f.blocks[*b].insts.iter().for_each(|i| self.f.operands(&self.f.insts[*i].op, &mut count));
            self.f.term_operands(&self.f.blocks[*b].term, &mut count);
        }
        uses == 1
    }
    fn may_be_halved(&self, x: Value, readers: usize) -> bool {
        let Def::Inst(i, 0) = self.f.values[x].def else { return false };
        match self.f.insts[i].op {
            Inst::Splat(..) | Inst::Vconst(..) => true,
            Inst::Load(ty, _, off, mem) => !mem.has(Mem::ONCE) && ends_in_reach(ty, off) && self.body.contains(&i),
            Inst::Un(..) | Inst::Bin(..) | Inst::Cmp(..) | Inst::Fcmp(..) if !self.body.contains(&i) || self.readers(x) > readers => false,
            Inst::Un(_, a) => self.may_be_halved(a, 1),
            Inst::Bin(_, a, b) | Inst::Cmp(_, a, b) | Inst::Fcmp(_, a, b) => self.may_be_halved(a, 1) && self.may_be_halved(b, 1),
            _ => false,
        }
    }
    fn readers(&self, x: Value) -> usize {
        let mut readers = 0;
        for i in &self.body {
            self.f.operands(&self.f.insts[*i].op, |v| readers += (v == x) as usize);
        }
        readers
    }
    fn halved(&mut self, x: Value, to: u32) -> Parts {
        let ty = self.f.ty(x);
        let (half, count) = (ty.scalar().vec(to), (ty.lanes() / to) as usize);
        let Def::Inst(i, _) = self.f.values[x].def else { unreachable!() };
        match self.f.insts[i].op {
            Inst::Splat(_, s) if self.pre.contains(&i) => vec![self.hoisted(|g| g.ins(Inst::Splat(half, s))); count],
            Inst::Splat(_, s) => vec![self.ins(Inst::Splat(half, s)); count],
            Inst::Vconst(_, c) => {
                let bytes = self.f.consts[c].clone();
                bytes.chunks(half.bytes() as usize).map(|b| self.hoisted(|g| g.emit(|e| e.vconst(half, b.to_vec())))).collect()
            }
            Inst::Load(..) => self.narrow_loads(x, to).unwrap(),
            Inst::Un(o, a) => self.halved(a, to).into_iter().map(|a| self.ins(Inst::Un(o, a))).collect(),
            op @ (Inst::Bin(_, a, b) | Inst::Cmp(_, a, b) | Inst::Fcmp(_, a, b)) => {
                let (a, b) = (self.halved(a, to), self.halved(b, to));
                let with = |a, b| match op {
                    Inst::Cmp(c, ..) => Inst::Cmp(c, a, b),
                    Inst::Fcmp(c, ..) => Inst::Fcmp(c, a, b),
                    Inst::Bin(o, ..) => Inst::Bin(o, a, b),
                    _ => unreachable!(),
                };
                a.into_iter().zip(b).map(|(a, b)| self.ins(with(a, b))).collect()
            }
            _ => unreachable!(),
        }
    }
    fn sink_steps(&mut self, blocks: &[Block]) -> Vec<InstId> {
        let steps: Vec<Value> = self.phis.iter().map(|x| x.next).filter(|v| !self.f.ty(*v).is_vector()).collect();
        let mut used: FxHashSet<Value> = FxHashSet::default();
        let list: Vec<InstId> = blocks.iter().flat_map(|b| self.f.blocks[*b].insts.clone()).chain(self.body.iter().copied()).collect();
        for i in &list {
            self.f.operands(&self.f.insts[*i].op, |v| {
                used.insert(v);
            });
        }
        let late: FxHashSet<InstId> = list.into_iter().filter(|i| steps.contains(&self.f.insts[*i].first) && !used.contains(&self.f.insts[*i].first)).collect();
        let (mut out, rest): (Vec<InstId>, Vec<InstId>) = std::mem::take(&mut self.body).into_iter().partition(|i| late.contains(i));
        self.body = rest;
        for b in blocks {
            let insts = std::mem::take(&mut self.f.blocks[*b].insts);
            let (moved, kept): (Vec<InstId>, Vec<InstId>) = insts.into_iter().partition(|i| late.contains(i));
            self.f.blocks[*b].insts = kept;
            out.splice(0..0, moved);
        }
        out
    }
    pub(super) fn resize_int(&mut self, parts: Parts, to: Type, signed: bool) -> Parts {
        let from = self.f.ty(parts[0]);
        let (fb, tb) = (from.scalar_bytes(), to.scalar_bytes());
        if fb == tb {
            return parts;
        }
        let (_, lanes) = self.split(tb);
        if fb < tb && self.p.in_steps {
            return self.emit(|e| widen::extend_in_steps(e, parts, to, lanes, signed));
        }
        if fb < tb {
            let p = self.regroup(parts, lanes);
            return self.emit(|e| widen::extend(e, p, to, lanes, signed));
        }
        self.emit(|e| widen::truncate(e, parts, to))
    }

    fn resize_mask(&mut self, parts: Parts, to: Type) -> Parts {
        let from = self.f.ty(parts[0]);
        if !self.p.masks || from.scalar_bytes() <= to.scalar_bytes() || parts.len() < 2 {
            return self.resize_int(parts, to, true);
        }
        let (_, lanes) = self.split(to.scalar_bytes());
        self.emit(|e| {
            let short = parts.into_iter().map(|x| e.ins(Inst::Cast(CastOp::Trunc, to.vec(from.lanes()), x))).collect();
            widen::regroup(e, short, lanes)
        })
    }

    fn natural(&self, v: Value) -> u32 {
        match self.f.def_inst(v) {
            Some(Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _)) if self.f.ty(a) != Type::B1 => self.f.ty(a).scalar_bytes(),
            Some(Inst::Bin(_, a, b)) => if self.inside(a) { self.natural(a) } else { self.natural(b) },
            Some(Inst::Un(_, a) | Inst::Select(_, a, _) | Inst::Cmp(_, a, _)) => self.natural(a),
            Some(Inst::Cast(CastOp::Trunc, _, a)) => self.f.ty(a).scalar_bytes(),
            _ => 1,
        }
    }
    pub(super) fn mask(&mut self, v: Value, w: u32) -> Parts {
        if let Some(p) = self.masks.get(&(v, w)) {
            return p.clone();
        }
        let ity = Type::int_of_bytes(w);
        let (count, lanes) = self.split(w);
        let r = if !self.inside(v) {
            let s = self.hoisted(|g| {
                let x = g.emit(|e| {
                    if let Some(c) = e.f.as_iconst(v) {
                        return e.iconst(ity, -(c & 1));
                    }
                    let z = e.cast(CastOp::Zext, ity, v);
                    e.ins(Inst::Un(UnOp::Neg, z))
                });
                g.splat(x, lanes)
            });
            vec![s; count as usize]
        } else {
            let own = self.natural(v);
            if own != w {
                let p = self.mask(v, own);
                let p = if own < w && self.is_used_once(v) { self.in_halves(p, w) } else { p };
                self.resize_mask(p, ity)
            } else {
                self.mask_def(v, w)
            }
        };
        self.masks.insert((v, w), r.clone());
        r
    }
    fn even_where_changed(&self, c: Value, kept: Value, changed: Value) -> Option<Value> {
        let Some(Inst::Cast(CastOp::Trunc, _, bits)) = self.f.def_inst(c).filter(|_| self.inside(c)) else { return None };
        let changes = self.f.as_iconst(kept) == Some(0) || matches!(self.f.def_inst(changed), Some(Inst::Bin(_, x, y)) if x == kept || y == kept);
        changes.then_some(bits)
    }
    fn even(&mut self, bits: Value, w: u32) -> Parts {
        if let Some(p) = self.evens.get(&(bits, w)) {
            return p.clone();
        }
        let own = self.f.ty(bits).scalar_bytes();
        let p = self.lowest_bits(bits, own, Cc::Eq);
        let p = if own < w { self.in_halves(p, w) } else { p };
        let p = if own == w { p } else { self.resize_mask(p, Type::int_of_bytes(w)) };
        self.evens.insert((bits, w), p.clone());
        p
    }
    fn lowest_bits(&mut self, bits: Value, w: u32, cc: Cc) -> Parts {
        let (ity, (_, lanes)) = (Type::int_of_bytes(w), self.split(w));
        let one = self.splat_const(ity, lanes, 1);
        let zero = self.splat_const(ity, lanes, 0);
        self.lanewise(&[bits], |g, x| {
            let b = g.ins(Inst::Bin(BinOp::And, x[0], one));
            g.ins(Inst::Cmp(cc, b, zero))
        })
    }
    fn invert(&mut self, p: Parts) -> Parts {
        let opposite = |g: &Self, x: Value| match g.f.def_inst(x) {
            Some(Inst::Cmp(c, a, b)) => Inst::Cmp(c.negate(), a, b),
            _ => Inst::Un(UnOp::Not, x),
        };
        p.into_iter().map(|x| self.ins(opposite(self, x))).collect()
    }
    fn mask_def(&mut self, v: Value, w: u32) -> Parts {
        let ity = Type::int_of_bytes(w);
        let (_, lanes) = self.split(w);
        let Def::Inst(i, _) = self.f.values[v].def else {
            let Def::Param(b, k) = self.f.values[v].def else { unreachable!() };
            return self.blend_mask(b, k, w);
        };
        let zip = |g: &mut Self, a: Value, b: Value, op: BinOp| {
            let (x, y) = (g.mask(a, w), g.mask(b, w));
            x.into_iter().zip(y).map(|(x, y)| g.ins(Inst::Bin(op, x, y))).collect::<Parts>()
        };
        match self.f.insts[i].op {
            Inst::Cmp(cc, a, b) if self.f.ty(a) != Type::B1 => {
                if let Some((cc, k)) = inclusive(self.f, cc, b) {
                    let k = self.splat_const(ity, lanes, k);
                    return self.lanewise(&[a], |g, x| g.ins(Inst::Cmp(cc, x[0], k)));
                }
                self.lanewise(&[a, b], |g, x| g.ins(Inst::Cmp(cc, x[0], x[1])))
            }
            Inst::Fcmp(cc, a, b) => self.lanewise(&[a, b], |g, x| g.ins(Inst::Fcmp(cc, x[0], x[1]))),
            Inst::Cmp(cc, a, b) => {
                let x = zip(self, a, b, BinOp::Xor);
                if cc == Cc::Eq { self.invert(x) } else { x }
            }
            Inst::Bin(op, a, b) => zip(self, a, b, op),
            Inst::Un(UnOp::Not, a) => {
                let x = self.mask(a, w);
                self.invert(x)
            }
            Inst::Select(c, a, b) => {
                let (c, a, b) = (self.mask(c, w), self.mask(a, w), self.mask(b, w));
                (0..c.len()).map(|j| self.ins(Inst::Select(c[j], a[j], b[j]))).collect()
            }
            Inst::Cast(CastOp::Trunc, _, a) => self.lowest_bits(a, w, Cc::Ne),
            Inst::Load(..) => {
                let bytes = match self.bits_loaded.get(&i) {
                    Some(known) => known.clone(),
                    None => self.load_vec(i),
                };
                self.bits_loaded.insert(i, bytes.clone());
                let zero = self.splat_const(Type::I8, lanes, 0);
                bytes.into_iter().map(|x| self.ins(Inst::Cmp(Cc::Ne, x, zero))).collect()
            }
            op => unreachable!("mask of {op:?}"),
        }
    }

    pub(super) fn block_mask(&mut self, b: Block, w: u32) -> Option<Parts> {
        if b == self.p.shape.header {
            return None;
        }
        if let Some(m) = self.block_masks.get(&(b, w)) {
            return m.clone();
        }
        let m = match self.p.same_mask.get(&b) {
            Some(&d) => self.block_mask(d, w),
            None => {
                let mut preds = self.n.cfg.preds[b].to_vec();
                preds.dedup();
                let mut acc: Option<Parts> = None;
                let mut all = false;
                for q in preds {
                    match self.edge_mask(q, b, w) {
                        None => all = true,
                        Some(m) => {
                            acc = Some(match acc {
                                None => m,
                                Some(a) => a.into_iter().zip(m).map(|(x, y)| self.ins(Inst::Bin(BinOp::Or, x, y))).collect(),
                            })
                        }
                    }
                }
                if all { None } else { acc }
            }
        };
        self.block_masks.insert((b, w), m.clone());
        m
    }
    fn edge_mask(&mut self, q: Block, b: Block, w: u32) -> Option<Parts> {
        if let Some(m) = self.edge_masks.get(&(q, b, w)) {
            return m.clone();
        }
        let base = self.settled_above(q, b);
        let base = self.block_mask(base, w);
        let m = match self.f.blocks[q].term {
            Term::Br { cond, then, els, .. } if then.block != els.block && self.n.loops.contains(self.p.l, then.block) && self.n.loops.contains(self.p.l, els.block) => {
                let c = self.mask(cond, w);
                let when = then.block == b;
                Some(match base {
                    None if when => c,
                    None => self.invert(c),
                    Some(m) => {
                        let op = if when { BinOp::And } else { BinOp::AndNot };
                        m.into_iter().zip(c).map(|(m, c)| self.ins(Inst::Bin(op, m, c))).collect()
                    }
                })
            }
            _ => base,
        };
        self.edge_masks.insert((q, b, w), m.clone());
        m
    }
    fn asked_for(&self, q: Block, to: Block, when: bool) -> Option<(Value, i64)> {
        let Term::Br { cond, then, els, .. } = self.f.blocks[q].term else { return None };
        let Some(Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, key)) = self.f.def_inst(cond) else { return None };
        (then.block != els.block && (then.block == to) == (when == (cc == Cc::Eq))).then_some((x, self.f.as_iconst(key)?))
    }
    fn settled_above(&self, q: Block, b: Block) -> Block {
        let Some((x, key)) = self.asked_for(q, b, true) else { return q };
        let mut at = q;
        while at != self.p.shape.header
            && let [from] = self.n.cfg.preds[at][..]
            && self.asked_for(from, at, false).is_some_and(|(y, other)| y == x && other != key)
        {
            at = from;
        }
        at
    }
    fn arrivals(&self, b: Block) -> Vec<Block> {
        let mut preds = self.n.cfg.preds[b].to_vec();
        let conditions = |q: Block| {
            let (mut at, mut n) = (self.settled_above(q, b), matches!(self.f.blocks[q].term, Term::Br { .. }) as u32);
            while at != self.p.shape.header {
                match (self.p.same_mask.get(&at), &self.n.cfg.preds[at][..]) {
                    (Some(d), _) => at = *d,
                    (None, [from]) => (at, n) = (self.settled_above(*from, at), n + 1),
                    _ => return u32::MAX,
                }
            }
            n
        };
        if let Some(k) = (0..preds.len()).rev().max_by_key(|k| conditions(preds[*k])) {
            preds.swap(0, k);
        }
        preds
    }
    fn blend(&mut self, b: Block, k: u32) -> Parts {
        let preds = self.arrivals(b);
        let w = self.f.ty(self.f.blocks[b].params[k as usize]).scalar_bytes();
        let args: Vec<Value> = preds.iter().map(|q| edge_args(self.f, *q, b)[k as usize]).collect();
        let mut acc = self.vec(args[0]);
        for j in 1..preds.len() {
            if args[j] == args[0] && args[..j].iter().all(|a| *a == args[0]) {
                continue;
            }
            let x = self.vec(args[j]);
            let Some(m) = self.edge_mask(preds[j], b, w) else { return x };
            acc = (0..acc.len()).map(|t| if x[t] == acc[t] { acc[t] } else { self.ins(Inst::Select(m[t], x[t], acc[t])) }).collect();
        }
        acc
    }
    fn blend_mask(&mut self, b: Block, k: u32, w: u32) -> Parts {
        let preds = self.arrivals(b);
        let args: Vec<Value> = preds.iter().map(|q| edge_args(self.f, *q, b)[k as usize]).collect();
        let mut acc = self.mask(args[0], w);
        for j in 1..preds.len() {
            let x = self.mask(args[j], w);
            let Some(m) = self.edge_mask(preds[j], b, w) else { return x };
            acc = (0..acc.len()).map(|t| self.ins(Inst::Select(m[t], x[t], acc[t]))).collect();
        }
        acc
    }

    fn left_mask(&mut self, x: Lanes) -> Option<Value> {
        let left = self.left?;
        let x = if self.p.mirrored { Lanes { from: self.p.vf - x.from - x.count, down: true, ..x } } else { x };
        if let Some(m) = self.left_masks.get(&x) {
            return Some(*m);
        }
        let ty = Type::int_of_bytes(x.bytes);
        let whole = x.count == self.p.vf && x.factor == 1;
        let last = x.count as i64 - 1;
        let steps = self.hoisted(|g| g.emit(|e| e.vconst(ty.vec(x.count), if x.down { widen::steps_bytes(ty, x.count, last, -1) } else { widen::steps_bytes(ty, x.count, 0, 1) })));
        let by_sign = !self.p.masks && x.count < 128;
        let was = std::mem::replace(&mut self.in_pre, false);
        let m = self.emit(|e| {
            let mut n = left;
            if !whole {
                n = e.bini(BinOp::Mul, n, x.factor as i64);
                let from = e.iconst(Type::I64, x.from as i64);
                n = e.bin(BinOp::USubSat, n, from);
                let most = e.iconst(Type::I64, x.count as i64);
                n = e.bin(BinOp::UMin, n, most);
            }
            let n = if x.bytes < 8 { e.cast(CastOp::Trunc, ty, n) } else { n };
            let all = e.ins(Inst::Splat(ty.vec(x.count), n));
            e.cmp(if by_sign { Cc::Slt } else { Cc::Ult }, steps, all)
        });
        self.in_pre = was;
        self.left_masks.insert(x, m);
        Some(m)
    }
    fn vec_left(&mut self, v: Value) -> Parts {
        let parts = self.vec(v);
        let (bytes, count) = (self.f.ty(v).scalar_bytes(), self.f.ty(parts[0]).lanes());
        let of = |j: usize| Lanes { bytes, count, from: j as u32 * count, factor: 1, down: false };
        parts.into_iter().enumerate().map(|(j, x)| self.left_mask(of(j)).map_or(x, |m| self.ins(Inst::Bin(BinOp::And, x, m)))).collect()
    }
    fn both(&mut self, a: Option<Value>, b: Option<Value>) -> Option<Value> {
        match (a, b) {
            (Some(a), Some(b)) => Some(self.ins(Inst::Bin(BinOp::And, a, b))),
            (a, b) => a.or(b),
        }
    }
    fn load(&mut self, ty: Type, (p, o): (Value, i32), mem: Mem, mask: Option<Value>) -> Value {
        self.ins(match mask {
            Some(k) => Inst::MaskLoad(ty, k, p, o, mem),
            None => Inst::Load(ty, p, o, mem),
        })
    }
    fn access_mask(&mut self, m: &MemOp, j: u32, count: u32) -> Option<Value> {
        let bytes = m.ty.bytes();
        let down = m.shape == Shape::Reverse;
        let left = self.left_mask(Lanes { bytes, count, from: j * count, factor: 1, down });
        let own = if m.masked { self.block_mask(m.block, bytes).map(|k| k[j as usize]) } else { None };
        let own = own.map(|k| if down { self.reversed(k) } else { k });
        self.both(left, own)
    }
    fn part_addr(&mut self, m: &MemOp, shift: i64) -> (Value, i32) {
        let p = self.scalar(m.ptr);
        let off = m.off as i64 + shift;
        match i32::try_from(off) {
            Ok(o) => (p, o),
            Err(_) => {
                let c = self.emit(|e| e.iconst(Type::I64, off));
                (self.ins(Inst::Addr { base: p, index: c, scale: 1, disp: 0 }), 0)
            }
        }
    }
    fn checked_class(&mut self, m: &MemOp) -> AliasId {
        let mut class = m.mem.alias;
        if m.mem.has(Mem::AHEAD) {
            return class;
        }
        let depth = self.n.loops.loops[self.p.l].depth - 1;
        for &(pair, side) in self.p.told_apart.get(&m.inst).into_iter().flatten() {
            let (f, domain) = (&mut *self.f, self.first_domain + pair);
            class = *self.known_apart.entry((pair, side, class)).or_insert_with(|| f.alias.push(AliasClass { domain, class: side, depth, parent: class, owned: false, mapped: false }));
        }
        class
    }
    fn mem_flags(&mut self, m: &MemOp) -> Mem {
        let more = m.store.is_none() && (self.p.ahead || matches!(m.shape, Shape::Strided { .. }));
        if more || !self.n.cfg.dominates(m.block, self.p.shape.latch) {
            return if m.store.is_some() { unclaimed(m.mem) } else { speculative(m.mem) };
        }
        Mem { align_log2: m.mem.align_log2.min(m.ty.bytes().trailing_zeros() as u8), alias: self.checked_class(m), ..m.mem }
    }
    fn down_to(&self, j: u32, lanes: u32) -> i64 {
        (if self.p.mirrored { self.p.vf - j * lanes } else { (j + 1) * lanes }) as i64 - 1
    }
    fn reversed(&mut self, x: Value) -> Value {
        if self.p.mirrored { x } else { self.backwards(x) }
    }
    fn backwards(&mut self, x: Value) -> Value {
        let l = self.f.ty(x).lanes() as u8;
        self.emit(|e| e.shuffle(x, x, (0..l).rev().collect()))
    }
    fn load_vec(&mut self, i: InstId) -> Parts {
        let m = self.p.mem[&i];
        let size = m.ty.bytes() as i64;
        let (count, lanes) = self.split(m.ty.bytes());
        let ty = if m.ty == Type::B1 { Type::I8 } else { m.ty };
        let vty = ty.vec(lanes);
        let mem = self.mem_flags(&m);
        match m.shape {
            Shape::Consecutive if let Some(&next) = self.p.shifted.get(&i).filter(|_| lanes as i64 * size == WIDEST && self.left.is_none()) => {
                let first = self.hoisted(|g| {
                    let at = g.emit(|e| emit_ptr(e, &m.base));
                    let x = g.ins(Inst::Load(ty, at, 0, mem));
                    g.ins(Inst::Splat(vty, x))
                });
                let last = self.phi(vty, first);
                let parts = self.vec(self.f.insts[next].first);
                self.set_next(last, *parts.last().unwrap());
                let mask: Vec<u8> = (0..lanes).map(|t| (lanes - 1 + t) as u8).collect();
                (0..parts.len()).map(|j| self.emit(|e| e.shuffle(if j == 0 { last } else { parts[j - 1] }, parts[j], mask.clone()))).collect()
            }
            Shape::Consecutive => (0..count)
                .map(|j| {
                    let mask = self.access_mask(&m, j, lanes);
                    let at = self.part_addr(&m, (j * lanes) as i64 * size);
                    self.load(vty, at, mem, mask)
                })
                .collect(),
            Shape::Reverse => (0..count)
                .map(|j| {
                    let mask = self.access_mask(&m, j, lanes);
                    let at = self.part_addr(&m, -(self.down_to(j, lanes) * size));
                    let x = self.load(vty, at, mem, mask);
                    self.reversed(x)
                })
                .collect(),
            Shape::Uniform => {
                let (p, o) = self.part_addr(&m, 0);
                let x = self.ins(Inst::Load(ty, p, o, mem));
                let s = self.ins(Inst::Splat(vty, x));
                vec![s; count as usize]
            }
            Shape::Strided { factor, member, group } if self.p.grouped && count == 1 => {
                if !self.p.reads_whole_records(factor, group, m.ty.bytes(), lanes) {
                    return vec![self.load_in_steps(&m, ty, lanes, mem)];
                }
                let x = match self.group_loads.get(&(group, 0)) {
                    Some(&x) => self.recast(x, ty.vec(lanes * factor)),
                    None => {
                        let at = self.part_addr(&m, -(member as i64) * size);
                        let x = self.load(ty.vec(lanes * factor), at, mem, None);
                        self.group_loads.insert((group, 0), x);
                        x
                    }
                };
                vec![self.emit(|e| e.shuffle(x, x, (0..lanes).map(|t| (member + t * factor) as u8).collect()))]
            }
            Shape::Gather if self.p.grouped && m.stride != 0 && count == 1 => vec![self.load_in_steps(&m, ty, lanes, mem)],
            Shape::Strided { factor, member, group } => {
                let raw = self.whole_records(&m);
                if let Some(parts) = self.taken_apart(&raw, factor, member, group) {
                    return parts.into_iter().map(|x| self.recast(x, vty)).collect();
                }
                let each: Parts = raw.chunks(factor as usize).map(|c| self.gather_member(c, factor, member, lanes)).collect();
                each.into_iter().map(|x| self.recast(x, vty)).collect()
            }
            Shape::Table => super::cuts::looked_up(self, &self.p.tables[&i]),
            Shape::Gather if let Some(k) = self.p.held_for(self.f, &m) => self.load_held(&m, k, vty, mem),
            Shape::Gather if let Some(&near) = self.p.near.get(&i).filter(|n| n.fits(m.ty.bytes(), lanes)) => self.load_neighbours(near)[near.member as usize].clone(),
            Shape::Gather => {
                let mut out = vec![];
                for j in 0..count {
                    let mut lane: Vec<Value> = vec![];
                    for t in 0..lanes {
                        let p = self.lane(m.ptr, j * lanes + t);
                        lane.push(self.ins(Inst::Load(ty, p, m.off, mem)));
                    }
                    out.push(self.emit(|e| widen::collect(e, &lane)));
                }
                out
            }
        }
    }
    fn load_neighbours(&mut self, near: Near) -> Vec<Parts> {
        if let Some(all) = self.neighbours.get(&near.first) {
            return all.clone();
        }
        let m = self.p.mem[&near.first];
        let (count, lanes) = self.split(m.ty.bytes());
        let mem = self.mem_flags(&m);
        let (vty, bytes) = (m.ty.vec(lanes), near.count * m.ty.bytes());
        let one = if bytes == 16 { m.ty.vec(near.count) } else { Type::int_of_bytes(bytes) };
        let each: Parts = (0..self.p.vf)
            .map(|t| {
                let p = self.lane(m.ptr, t);
                self.ins(Inst::Load(one, p, m.off, mem))
            })
            .collect();
        let raw: Parts = each
            .chunks((lanes / near.count) as usize)
            .map(|c| {
                let x = self.emit(|e| if one.is_vector() { widen::regroup(e, c.to_vec(), lanes)[0] } else { widen::collect(e, c) });
                self.recast(x, vty)
            })
            .collect();
        let mut all = vec![vec![]; near.count as usize];
        for j in 0..count {
            let raw = &raw[(j * near.count) as usize..][..near.count as usize];
            let apart = self.emit(|e| weave::take_apart(e, raw)).unwrap_or_else(|| (0..near.count).map(|k| self.gather_member(raw, near.count, k, lanes)).collect());
            all.iter_mut().zip(apart).for_each(|(a, x)| a.push(x));
        }
        self.neighbours.insert(near.first, all.clone());
        all
    }
    fn whole_records(&mut self, m: &MemOp) -> Parts {
        let Shape::Strided { factor, member, group } = m.shape else { unreachable!("records are strided") };
        let size = m.ty.bytes() as i64;
        let (count, lanes) = self.split(m.ty.bytes());
        let is_mixed = self.p.mem.values().any(|o| o.ty != m.ty && matches!(o.shape, Shape::Strided { group: g, .. } if g == group));
        let vty = if is_mixed || m.ty == Type::B1 { Type::int_of_bytes(m.ty.bytes()) } else { m.ty }.vec(lanes);
        let mem = self.mem_flags(m);
        let mut raw = vec![];
        for j in 0..count * factor {
            let x = match self.group_loads.get(&(group, j)) {
                Some(&x) => self.recast(x, vty),
                None => {
                    let mask = self.left_mask(Lanes { bytes: m.ty.bytes(), count: lanes, from: j * lanes, factor, down: false });
                    let end = lanes * count * factor - self.p.ends_sharp.get(&group).copied().unwrap_or(0);
                    let beyond = ((j + 1) * lanes).saturating_sub(end);
                    let at = self.part_addr(m, ((j * lanes) as i64 - member as i64 - beyond as i64) * size);
                    let mut x = self.load(vty, at, mem, mask);
                    if beyond != 0 {
                        x = self.emit(|e| e.shuffle(x, x, (0..lanes).map(|t| if t + beyond < lanes { t + beyond } else { 0 } as u8).collect()));
                    }
                    self.group_loads.insert((group, j), x);
                    x
                }
            };
            raw.push(x);
        }
        raw
    }
    fn load_in_steps(&mut self, m: &MemOp, ty: Type, lanes: u32, mem: Mem) -> Value {
        let each: Parts = (0..lanes)
            .map(|t| {
                let (p, o) = self.part_addr(m, m.stride * t as i64);
                self.ins(Inst::Load(ty, p, o, mem))
            })
            .collect();
        self.emit(|e| widen::collect_in(e, &each, super::cost::MOST_GROUPED))
    }
    fn load_held(&mut self, m: &MemOp, k: u32, vty: Type, mem: Mem) -> Parts {
        let Some(Inst::Addr { scale, .. }) = self.f.def_inst(m.ptr) else { unreachable!() };
        let (ty, lanes, bytes) = (vty.scalar(), vty.lanes(), vty.scalar_bytes());
        let each = lanes >> k;
        let mut made: Vec<(i64, Value)> = vec![];
        let mut out = vec![];
        for j in 0..self.p.vf / lanes {
            let from = if self.p.vf >> k == 0 { 0 } else { (j * lanes >> k) as i64 };
            if let Some(x) = made.iter().find(|x| x.0 == from) {
                out.push(x.1);
                continue;
            }
            let at = self.part_addr(m, from * scale as i64);
            let x = if each <= 1 {
                let x = self.load(ty, at, mem, None);
                self.ins(Inst::Splat(vty, x))
            } else if scale != bytes {
                let single: Parts = (0..each)
                    .map(|n| {
                        let at = self.part_addr(m, (from + n as i64) * scale as i64);
                        self.load(ty, at, mem, None)
                    })
                    .collect();
                let all: Parts = (0..lanes).map(|t| single[(t >> k) as usize]).collect();
                self.emit(|e| widen::collect(e, &all))
            } else {
                let quarter = 16 / bytes;
                let x = if each >= quarter {
                    let x = self.load(ty.vec(each), at, mem, None);
                    self.emit(|e| widen::repeat(e, x, lanes))
                } else {
                    let whole = Type::int_of_bytes(each * bytes);
                    let x = self.load(whole, at, mem, None);
                    let x = self.ins(Inst::Splat(whole.vec(lanes / each), x));
                    self.ins(Inst::Cast(CastOp::Bitcast, vty, x))
                };
                let place = |t: u32| if each > quarter { t >> k } else { t / quarter * quarter + (t >> k) % quarter };
                self.emit(|e| e.shuffle(x, x, (0..lanes).map(|t| place(t) as u8).collect()))
            };
            made.push((from, x));
            out.push(x);
        }
        out
    }
    fn taken_apart(&mut self, raw: &[Value], factor: u32, member: u32, group: u32) -> Option<Parts> {
        if !self.apart.contains_key(&group) {
            if !self.p.woven(group, factor) {
                return None;
            }
            let each = raw.chunks(factor as usize).map(|c| self.emit(|e| weave::take_apart(e, c))).collect::<Option<Vec<Parts>>>()?;
            self.apart.insert(group, each);
        }
        Some(self.apart[&group].iter().map(|p| p[member as usize]).collect())
    }
    fn recast(&mut self, x: Value, ty: Type) -> Value {
        if self.f.ty(x) == ty { x } else { self.ins(Inst::Cast(CastOp::Bitcast, ty, x)) }
    }
    fn gather_member(&mut self, raw: &[Value], factor: u32, member: u32, lanes: u32) -> Value {
        let spot = |t: u32| ((member + t * factor) / lanes, (member + t * factor) % lanes);
        let mut acc = raw[0];
        for r in 1..raw.len() as u32 {
            let first = r == 1;
            let mask: Vec<u8> = (0..lanes)
                .map(|t| {
                    let (src, idx) = spot(t);
                    if src == r {
                        (lanes + idx) as u8
                    } else if src > r {
                        0
                    } else if first {
                        idx as u8
                    } else {
                        t as u8
                    }
                })
                .collect();
            acc = self.emit(|e| e.shuffle(acc, raw[r as usize], mask));
        }
        if raw.len() == 1 { raw[0] } else { acc }
    }
    fn lane(&mut self, v: Value, k: u32) -> Value {
        if !self.inside(v) {
            return v;
        }
        if let Some(&x) = self.lanes.get(&(v, k)) {
            return x;
        }
        let r = match self.f.def_inst(v) {
            Some(op) if self.p.single.contains(&v) => self.single(v, op, k),
            Some(Inst::Addr { base, index, scale, disp }) => {
                let b = self.lane(base, k);
                let i = if index.is_some() { self.lane(index, k) } else { index };
                self.ins(Inst::Addr { base: b, index: i, scale, disp })
            }
            _ if let Some((start, step)) = self.p.walks.get(&v) => {
                let s = self.walk(v, start, step);
                if k == 0 { s } else { self.advance(s, &step.scale(k as i64)) }
            }
            _ if !self.p.steps.contains_key(&v) => {
                let parts = self.vec(v);
                let ty = self.f.ty(parts[0]);
                let (part, at, quarter) = (parts[(k / ty.lanes()) as usize], k % ty.lanes(), (16 / ty.scalar_bytes()).min(ty.lanes()));
                let from = if at < quarter { part } else { self.quarter(part, at / quarter, quarter) };
                self.ins(Inst::Extract(from, (at % quarter) as u8))
            }
            _ => {
                let s = self.scalar(v);
                if k == 0 {
                    s
                } else {
                    let step = self.p.steps[&v];
                    let ty = self.f.ty(s);
                    let c = step.wrapping_mul(k as i64);
                    if ty.is_ptr() { self.ins(Inst::Addr { base: s, index: Value::NONE, scale: 1, disp: c as i32 }) } else { self.emit(|e| e.bini(BinOp::Add, s, c)) }
                }
            }
        };
        self.lanes.insert((v, k), r);
        r
    }
    fn walk(&mut self, v: Value, start: &Poly, step: &Poly) -> Value {
        if let Some(&x) = self.scalar.get(&v) {
            return x;
        }
        if matches!(self.f.values[v].def, Def::Param(..)) {
            return self.scalar(v);
        }
        let ty = self.f.ty(v);
        let init = self.hoisted(|g| {
            g.emit(|e| {
                let x = emit_int(e, start);
                if ty.scalar_bits() < 64 { e.cast(CastOp::Trunc, ty, x) } else { x }
            })
        });
        let phi = self.phi(ty, init);
        self.scalar.insert(v, phi);
        let next = self.advance(phi, &step.scale(self.p.vf as i64));
        self.set_next(phi, next);
        phi
    }
    fn quarter(&mut self, x: Value, k: u32, lanes: u32) -> Value {
        if let Some(q) = self.quarters.get(&(x, k)) {
            return *q;
        }
        let q = self.emit(|e| e.shuffle(x, x, (0..lanes).map(|t| (k * lanes + t) as u8).collect()));
        self.quarters.insert((x, k), q);
        q
    }
    fn single(&mut self, v: Value, op: Inst, k: u32) -> Value {
        match op {
            Inst::Load(ty, ..) => {
                let Def::Inst(i, _) = self.f.values[v].def else { unreachable!() };
                let m = self.p.mem[&i];
                let mem = self.mem_flags(&m);
                if self.p.loaded_in_pairs(&m) {
                    let (p, o) = self.part_addr(&m, m.stride * (k & !1) as i64);
                    let both = match self.pairs.get(&(v, k / 2)) {
                        Some(x) => *x,
                        None => self.ins(Inst::Load(Type::I64, p, o, mem)),
                    };
                    self.pairs.insert((v, k / 2), both);
                    return self.emit(|e| {
                        let x = if k % 2 == 0 { both } else { e.bini(BinOp::LShr, both, 32) };
                        e.cast(CastOp::Trunc, ty, x)
                    });
                }
                let (p, o) = self.part_addr(&m, m.stride * k as i64);
                self.ins(Inst::Load(ty, p, o, mem))
            }
            Inst::Cast(o, to, a) => {
                let x = self.lane(a, k);
                self.ins(Inst::Cast(o, to, x))
            }
            Inst::Bin(o, a, b) => {
                let (x, y) = (self.lane(a, k), self.scalar(b));
                self.ins(Inst::Bin(o, x, y))
            }
            op => unreachable!("{op:?} for a single lane"),
        }
    }
    fn inst_vec(&mut self, i: InstId) -> Parts {
        let op = self.f.insts[i].op;
        let ty = self.f.ty(self.f.insts[i].first);
        let (_, lanes) = self.split(ty.scalar_bytes());
        match op {
            Inst::Load(..) => self.load_vec(i),
            Inst::Bin(o @ (BinOp::UDiv | BinOp::SDiv | BinOp::URem | BinOp::SRem), a, b) => {
                let d = self.f.as_iconst(b).expect("only constant divisors have a vector form");
                let most = self.p.dividends.get(&a).copied();
                self.lanewise(&[a], |g, x| super::divide::by_constant(g, o, x[0], d, most))
            }
            Inst::Bin(BinOp::Mul, a, b) | Inst::Ck(CkOp::UMul | CkOp::SMul, a, b) if self.p.halves.contains(&self.f.insts[i].first) => {
                let low = self.splat_const(ty, lanes, u32::MAX as i64);
                let r = self.lanewise(&[a, b], |g, x| {
                    let (x, y) = (g.ins(Inst::Bin(BinOp::And, x[0], low)), g.ins(Inst::Bin(BinOp::And, x[1], low)));
                    g.ins(Inst::Bin(BinOp::Mul, x, y))
                });
                if let (Inst::Ck(o, ..), true) = (op, self.p.flagged.contains(&i)) {
                    let (a, b) = (self.vec(a), self.vec(b));
                    self.flag_overflow(i, o, ty, &a, &b, &r);
                }
                r
            }
            Inst::Bin(_, a, b) | Inst::Ck(_, a, b) if let Some(how) = self.p.products.get(&self.f.insts[i].first) => super::slim::product(self, a, b, *how),
            Inst::Bin(o, a, b) => self.lanewise(&[a, b], |g, x| g.ins(Inst::Bin(o, x[0], x[1]))),
            Inst::Ck(o, a, b) => {
                let r = self.lanewise(&[a, b], |g, x| g.ins(Inst::Bin(o.wrapping(), x[0], x[1])));
                if self.p.flagged.contains(&i) {
                    let (a, b) = (self.vec(a), self.vec(b));
                    self.flag_overflow(i, o, ty, &a, &b, &r);
                }
                r
            }
            Inst::Un(o, a) => self.lanewise(&[a], |g, x| g.ins(Inst::Un(o, x[0]))),
            Inst::Fma(a, b, c) => self.lanewise(&[a, b, c], |g, x| g.ins(Inst::Fma(x[0], x[1], x[2]))),
            Inst::Select(c, a, b) => {
                let (a, b, m) = match self.even_where_changed(c, a, b) {
                    Some(bits) => (b, a, self.even(bits, ty.scalar_bytes())),
                    None => (a, b, self.mask(c, ty.scalar_bytes())),
                };
                let (x, y) = (self.vec(a), self.vec(b));
                (0..x.len()).map(|j| self.ins(Inst::Select(m[j], x[j], y[j]))).collect()
            }
            Inst::Cast(o, to, a) => {
                let from = self.f.ty(a);
                if from == Type::B1 {
                    let w = to.scalar_bytes();
                    let own = self.natural(a);
                    if o == CastOp::Zext && own < w && !self.p.masks && self.inside(a) && !self.masks.contains_key(&(a, w)) {
                        let (ity, (_, per)) = (Type::int_of_bytes(own), self.split(own));
                        let (m, one) = (self.mask(a, own), self.splat_const(ity, per, 1));
                        let bits = m.into_iter().map(|x| self.ins(Inst::Bin(BinOp::And, x, one))).collect();
                        return self.resize_int(bits, to, false);
                    }
                    let m = self.mask(a, w);
                    if o == CastOp::Sext {
                        return m;
                    }
                    let one = self.splat_const(to, lanes, 1);
                    return m.into_iter().map(|x| self.ins(Inst::Bin(BinOp::And, x, one))).collect();
                }
                if o == CastOp::Trunc && to == Type::I8 {
                    return super::cuts::bytes(self, a);
                }
                if o == CastOp::Trunc
                    && let Some(lane) = self.p.slim_lane(to, a)
                {
                    let x = super::slim::vector(self, a, lane);
                    return self.resize_int(x, to, false);
                }
                if let Some(&signed) = self.p.of_i32.get(&self.f.insts[i].first) {
                    let x = match self.p.slim_lane(Type::I32, a) {
                        Some(lane) => super::slim::vector(self, a, lane),
                        None => self.vec(a),
                    };
                    let x = self.resize_int(x, Type::I32, false);
                    return self.emit(|e| widen::convert(e, x, if signed { CastOp::SiToFp } else { CastOp::UiToFp }, to, lanes));
                }
                let x = self.vec(a);
                match o {
                    _ if self.p.small.contains_key(&self.f.insts[i].first) && !self.p.converts_directly() => {
                        let signed = self.p.small[&self.f.insts[i].first];
                        x.into_iter().map(|x| self.emit(|e| super::jam::small_to_float(e, x, signed))).collect()
                    }
                    CastOp::Zext | CastOp::Sext | CastOp::Trunc => {
                        let of_squares = self.p.products.get(&a).is_some_and(|p| p.of_squares);
                        let x = if from.scalar_bytes() < to.scalar_bytes() && self.is_used_once(a) { self.in_halves(x, to.scalar_bytes()) } else { x };
                        self.resize_int(x, to, o == CastOp::Sext && !of_squares)
                    }
                    CastOp::Bitcast => x.into_iter().map(|x| self.ins(Inst::Cast(o, to.vec(lanes), x))).collect(),
                    CastOp::FpToSi | CastOp::FpToUi if to.scalar_bytes() < 4 => {
                        let (_, ints) = self.split(4);
                        self.emit(|e| widen::float_to_narrow_int(e, x, to, ints, o == CastOp::FpToSi))
                    }
                    _ => {
                        let from_lanes = self.f.ty(x[0]).lanes();
                        let common = from_lanes.min(lanes);
                        let x = self.regroup(x, common);
                        let y: Parts = x.into_iter().map(|x| self.ins(Inst::Cast(o, to.vec(common), x))).collect();
                        self.regroup(y, lanes)
                    }
                }
            }
            op => unreachable!("{op:?} in a vector loop"),
        }
    }

    fn flag_overflow(&mut self, i: InstId, o: CkOp, ty: Type, a: &Parts, b: &Parts, r: &Parts) {
        let w = ty.scalar_bytes();
        let (_, lanes) = self.split(w);
        let zero = self.splat_const(ty, lanes, 0);
        let mut bad: Parts = vec![];
        if o.wrapping() == BinOp::Mul {
            let (known, x) = match (self.f.insts[i].op, a, b) {
                (Inst::Ck(_, x, y), a, b) => match (self.f.as_iconst(x), self.f.as_iconst(y)) {
                    (_, Some(k)) => (Some(k), a),
                    (Some(k), _) => (Some(k), b),
                    _ => (None, a),
                },
                _ => unreachable!(),
            };
            bad = match known {
                Some(k) => self.beyond_factor(ty, signed_ck(o), k, x),
                None => self.beyond_product(ty, signed_ck(o), a, b, r),
            };
        }
        for j in bad.len()..r.len() {
            let x = match o {
                CkOp::SAdd | CkOp::SSub => {
                    let l = self.ins(Inst::Bin(BinOp::Xor, a[j], r[j]));
                    let q = if o == CkOp::SAdd { r[j] } else { a[j] };
                    let m = self.ins(Inst::Bin(BinOp::Xor, b[j], q));
                    let both = self.ins(Inst::Bin(BinOp::And, l, m));
                    self.ins(Inst::Cmp(Cc::Slt, both, zero))
                }
                CkOp::UAdd => {
                    let m = self.ins(Inst::Bin(BinOp::UMax, r[j], a[j]));
                    self.ins(Inst::Cmp(Cc::Ne, m, r[j]))
                }
                _ => {
                    let m = self.ins(Inst::Bin(BinOp::UMax, a[j], b[j]));
                    self.ins(Inst::Cmp(Cc::Ne, m, a[j]))
                }
            };
            bad.push(x);
        }
        let home = self.n.home[self.f.insts[i].first];
        if let Some(m) = self.block_mask(home, w) {
            bad = bad.into_iter().zip(m).map(|(x, m)| self.ins(Inst::Bin(BinOp::And, x, m))).collect();
        }
        self.collect_bad(w, bad);
    }
    fn beyond_factor(&mut self, ty: Type, signed: bool, k: i64, x: &Parts) -> Parts {
        let (bits, (_, lanes)) = (ty.scalar_bits(), self.split(ty.scalar_bytes()));
        let (least, most) = if signed { (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) };
        let k = if signed { k as i128 } else { k as i128 & most };
        let (low, high) = match k {
            0 => (least, most),
            _ if k > 0 => (-(-least / k), most / k),
            _ => (-(most / -k), if k == -1 { most } else { least / k }),
        };
        let span = self.splat_const(ty, lanes, (high - low) as i64);
        let low = self.splat_const(ty, lanes, low as i64);
        x.iter()
            .map(|x| {
                let up = if signed { self.ins(Inst::Bin(BinOp::Sub, *x, low)) } else { *x };
                self.ins(Inst::Cmp(Cc::Ugt, up, span))
            })
            .collect()
    }
    fn beyond_product(&mut self, ty: Type, signed: bool, a: &Parts, b: &Parts, r: &Parts) -> Parts {
        let (bits, (_, lanes)) = (ty.scalar_bits(), self.split(ty.scalar_bytes()));
        let zero = self.splat_const(ty, lanes, 0);
        if bits == 64 {
            let half = self.splat_const(ty, lanes, 1 << 31);
            let by = self.splat_const(ty, lanes, 32);
            return (0..r.len())
                .map(|j| {
                    let [x, y] = [a[j], b[j]].map(|x| if signed { self.ins(Inst::Bin(BinOp::Add, x, half)) } else { x });
                    let fits = |x: Value| !signed && matches!(self.f.def_inst(x), Some(Inst::Cast(CastOp::Zext, ..)));
                    let both = match (fits(x), fits(y)) {
                        (true, _) => y,
                        (_, true) => x,
                        _ => self.ins(Inst::Bin(BinOp::Or, x, y)),
                    };
                    let high = self.ins(Inst::Bin(BinOp::LShr, both, by));
                    self.ins(Inst::Cmp(Cc::Ne, high, zero))
                })
                .collect();
        }
        let top = self.splat_const(ty, lanes, bits as i64 - 1);
        (0..r.len())
            .map(|j| {
                let high = self.ins(Inst::Bin(if signed { BinOp::SMulHi } else { BinOp::UMulHi }, a[j], b[j]));
                let sign = if signed { self.ins(Inst::Bin(BinOp::AShr, r[j], top)) } else { zero };
                self.ins(Inst::Cmp(Cc::Ne, high, sign))
            })
            .collect()
    }
    fn collect_bad(&mut self, w: u32, bad: Parts) {
        let e = self.overflow.remove(&w);
        let r = match e {
            None => bad,
            Some(e) => e.into_iter().zip(bad).map(|(x, y)| self.ins(Inst::Bin(BinOp::Or, x, y))).collect(),
        };
        self.overflow.insert(w, r);
    }
    fn folded(&mut self, o: BinOp, parts: &[Value]) -> Value {
        parts[1..].iter().fold(parts[0], |acc, x| self.ins(Inst::Bin(o, acc, *x)))
    }
    fn one_comparison(&mut self, parts: &[Value]) -> Option<Value> {
        let def = |g: &Self, v: Value| match g.f.def_inst(v) {
            Some(Inst::Cmp(c, a, b)) => Some((c, a, b)),
            _ => None,
        };
        if self.p.masks && !self.p.mem.values().any(|m| m.masked) {
            for (cc, each) in [(Cc::Eq, BinOp::UMin), (Cc::Ne, BinOp::Or)] {
                if parts.iter().all(|v| self.tested(*v, cc)) {
                    let tests: Vec<Value> = parts.iter().map(|v| self.difference(*v, cc)).collect();
                    let all = self.folded(each, &tests);
                    let ty = self.f.ty(all);
                    let zero = self.splat_const(ty.scalar(), ty.lanes(), 0);
                    return Some(self.ins(Inst::Cmp(cc, all, zero)));
                }
            }
        }
        let (cc, a, b) = def(self, parts[0])?;
        let ty = self.f.ty(a);
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let greatest = matches!(cc, Cc::Sgt | Cc::Sge | Cc::Ugt | Cc::Uge);
        if matches!(cc, Cc::Eq | Cc::Ne) || ty.is_ptr() || !ty.is_int() || ty.scalar() == Type::B1 || ty.scalar_bytes() == 8 && !self.p.masks {
            return None;
        }
        let pick = |high: bool| match (signed, high) {
            (true, true) => BinOp::SMax,
            (true, false) => BinOp::SMin,
            (false, true) => BinOp::UMax,
            (false, false) => BinOp::UMin,
        };
        let sides: Vec<(Value, Value)> = parts.iter().map(|v| def(self, *v).filter(|d| d.0 == cc).map(|d| (d.1, d.2))).collect::<Option<_>>()?;
        if sides.iter().all(|s| s.1 == b) {
            let left: Vec<Value> = sides.iter().map(|s| s.0).collect();
            let all = self.folded(pick(greatest), &left);
            return Some(self.ins(Inst::Cmp(cc, all, b)));
        }
        if sides.iter().all(|s| s.0 == a) {
            let right: Vec<Value> = sides.iter().map(|s| s.1).collect();
            let all = self.folded(pick(!greatest), &right);
            return Some(self.ins(Inst::Cmp(cc, a, all)));
        }
        None
    }
    fn tested(&self, v: Value, cc: Cc) -> bool {
        match self.f.def_inst(v) {
            Some(Inst::Cmp(c, a, _)) => c == cc && self.f.ty(a).is_int() && self.f.ty(a).scalar() != Type::B1,
            Some(Inst::Bin(o, a, b)) if o == BinOp::Or || o == BinOp::And && cc == Cc::Eq => self.tested(a, cc) && self.tested(b, cc),
            _ => false,
        }
    }
    fn difference(&mut self, v: Value, cc: Cc) -> Value {
        match self.f.def_inst(v) {
            Some(Inst::Cmp(_, a, b)) => self.ins(Inst::Bin(BinOp::Xor, a, b)),
            Some(Inst::Bin(o, a, b)) => {
                let (x, y) = (self.difference(a, cc), self.difference(b, cc));
                self.ins(Inst::Bin(if o == BinOp::Or && cc == Cc::Eq { BinOp::UMin } else { BinOp::Or }, x, y))
            }
            _ => unreachable!(),
        }
    }
    fn any(&mut self, parts: Parts) -> Value {
        let one = if parts.len() > 1 { self.one_comparison(&parts) } else { None };
        let acc = one.unwrap_or_else(|| self.folded(BinOp::Or, &parts));
        let m = self.ins(Inst::Un(UnOp::MoveMask, acc));
        self.emit(|e| {
            let z = e.iconst(e.f.ty(m), 0);
            e.cmp(Cc::Ne, m, z)
        })
    }

    fn reductions(&mut self) {
        for s in &self.p.sums {
            let phi = self.phi(self.f.ty(s.param), s.start);
            self.sums.push((phi, Value::NONE));
        }
        for k in 0..self.p.reds.len() {
            let r = &self.p.reds[k];
            let ty = self.f.ty(r.param);
            let w = ty.scalar_bytes();
            let (count, lanes) = self.split(w);
            if let Some(src) = r.count {
                self.count(k, src);
                continue;
            }
            let id = identity(r.op, ty);
            let init = if carries_its_start(self.f, self.n, self.p, r) { self.splat(r.start, lanes) } else { self.splat_const(ty, lanes, id) };
            let count = if self.folds_masks(r) { 1 } else { count };
            let phis: Parts = (0..count).map(|_| self.phi(ty.vec(lanes), init)).collect();
            self.red_acc[k].phis = phis;
            if r.overflow == Overflow::Magnitude {
                let zero = self.splat_const(ty, lanes, 0);
                let g = self.phi(ty.vec(lanes), zero);
                self.red_acc[k].guard = vec![g];
                if r.signed {
                    let (turns, terms) = (self.turns, r.terms.len() as i64);
                    let room = self.hoisted(|g| {
                        g.emit(|e| {
                            let most = e.bini(BinOp::Mul, turns, terms);
                            let free = e.ins(Inst::Un(UnOp::Clz, most));
                            let free = e.bini(BinOp::Add, free, -2);
                            let one = e.iconst(Type::I64, 1);
                            e.bin(BinOp::Shl, one, free)
                        })
                    });
                    self.red_acc[k].room = Some(room);
                }
            } else if r.overflow == Overflow::AbsSum {
                let (wide, l) = self.split(8);
                let zero = self.splat_const(Type::I64, l, 0);
                self.red_acc[k].guard = (0..wide).map(|_| self.phi(Type::I64.vec(l), zero)).collect();
            }
        }
    }
    fn folds_masks(&self, r: &Red) -> bool {
        self.left.is_none() && super::cost::folds_masks(self.f, r)
    }
    fn whole_mask(&mut self, op: RedOp, mask: Value) -> Value {
        let (lane, lanes) = (self.f.ty(mask).scalar(), self.f.ty(mask).lanes());
        let bits = self.ins(Inst::Un(UnOp::MoveMask, mask));
        self.emit(|e| {
            let ty = e.f.ty(bits);
            let (cc, k) = if op == RedOp::Or { (Cc::Ne, 0) } else { (Cc::Eq, if lanes >= 64 { -1 } else { (1i64 << lanes) - 1 }) };
            let k = if ty == Type::I32 { k as i32 as i64 } else { k };
            let k = e.iconst(ty, k);
            let c = e.cmp(cc, bits, k);
            e.cast(CastOp::Sext, lane, c)
        })
    }
    fn paired(&mut self, op: BinOp, mut parts: Parts) -> Value {
        while parts.len() > 1 {
            parts = parts.chunks(2).map(|c| if let [a, b] = *c { self.ins(Inst::Bin(op, a, b)) } else { c[0] }).collect();
        }
        parts[0]
    }
    fn count(&mut self, k: usize, _src: CountSrc) {
        let w = self.count_width(k);
        if self.p.reds[k].bits.is_some_and(|b| b.shifts()) {
            let r = &self.p.reds[k];
            let phi = self.phi(self.f.ty(r.param), r.start);
            self.red_acc[k].scalar = Some((phi, Value::NONE));
        } else if w < 4 || self.p.reds[k].bits.is_some() {
            let zero = self.hoisted(|g| g.emit(|e| e.iconst(Type::I64, 0)));
            let phi = self.phi(Type::I64, zero);
            self.red_acc[k].scalar = Some((phi, Value::NONE));
        } else {
            let (count, lanes) = self.split(w);
            let ity = Type::int_of_bytes(w);
            let zero = self.splat_const(ity, lanes, 0);
            self.red_acc[k].phis = (0..count).map(|_| self.phi(ity.vec(lanes), zero)).collect();
        }
    }
    fn count_width(&self, k: usize) -> u32 {
        match self.p.reds[k].count.unwrap() {
            CountSrc::Cond(c, _) => self.natural(c),
            CountSrc::Edge(b, _) => {
                let mut x = self.n.cfg.preds[b][0];
                loop {
                    if let Term::Br { cond, then, els, .. } = self.f.blocks[x].term
                        && self.n.loops.contains(self.p.l, then.block)
                        && self.n.loops.contains(self.p.l, els.block)
                    {
                        return self.natural(cond);
                    }
                    if x == self.p.shape.header {
                        return 4;
                    }
                    x = self.n.cfg.idom[x];
                }
            }
        }
    }
    fn gate(&mut self, gate: Option<Gate>, param: Value, bytes: u32) -> Option<Parts> {
        match gate? {
            Gate::Cond(c, when) => self.count_mask(CountSrc::Cond(c, when), param, bytes),
            Gate::Edge(b, k, before) => self.count_mask(CountSrc::Edge(b, k), before, bytes),
        }
    }
    fn count_mask(&mut self, src: CountSrc, param: Value, w: u32) -> Option<Parts> {
        match src {
            CountSrc::Cond(c, when) => {
                let m = self.mask(c, w);
                Some(if when { m } else { self.invert(m) })
            }
            CountSrc::Edge(b, k) => {
                let preds = self.n.cfg.preds[b].to_vec();
                let mut acc: Option<Parts> = None;
                for q in preds {
                    let a = edge_args(self.f, q, b)[k as usize];
                    if a == param {
                        continue;
                    }
                    let m = match (self.edge_mask(q, b, w), chosen(self.f, param, a)) {
                        (m, None) => m?,
                        (m, Some((c, when, _))) => {
                            let c = self.count_mask(CountSrc::Cond(c, when), param, w)?;
                            match m {
                                None => c,
                                Some(m) => m.into_iter().zip(c).map(|(m, c)| self.ins(Inst::Bin(BinOp::And, m, c))).collect(),
                            }
                        }
                    };
                    acc = Some(match acc {
                        None => m,
                        Some(a) => a.into_iter().zip(m).map(|(x, y)| self.ins(Inst::Bin(BinOp::Or, x, y))).collect(),
                    });
                }
                acc
            }
        }
    }
    fn beyond(&mut self, b: Bound) -> (u32, Parts) {
        let ty = self.f.ty(b.index);
        let lanes = self.split(ty.scalar_bytes()).1;
        let limit = self.hoisted(|g| {
            let x = g.emit(|e| {
                let most = e.iconst(e.f.ty(b.limit), (1i64 << ty.scalar_bits()) - 1);
                let least = e.bin(BinOp::UMin, b.limit, most);
                e.cast(CastOp::Trunc, ty, least)
            });
            g.splat(x, lanes)
        });
        let may_meet_the_most = b.cc == Cc::Uge && self.p.leaves_to.is_some();
        let real = may_meet_the_most.then(|| {
            self.hoisted(|g| {
                let own = Type::int_of_bytes(ty.scalar_bytes());
                let x = g.emit(|e| {
                    let most = e.iconst(e.f.ty(b.limit), (1i64 << ty.scalar_bits()) - 1);
                    let fits = e.cmp(Cc::Ule, b.limit, most);
                    e.cast(CastOp::Sext, own, fits)
                });
                g.splat(x, lanes)
            })
        });
        let c = self.vec(b.index).into_iter().map(|x| {
            let c = self.ins(Inst::Cmp(b.cc, x, limit));
            real.map_or(c, |real| self.ins(Inst::Bin(BinOp::And, c, real)))
        }).collect();
        (ty.scalar_bytes(), c)
    }

    fn add_in_order(&mut self) {
        for (k, s) in self.p.sums.iter().enumerate() {
            let ty = self.f.ty(s.param);
            let bytes = ty.scalar_bytes();
            let (_, lanes) = self.split(bytes);
            let nothing = |neg: bool| match (s.op, ty) {
                (BinOp::FMul, Type::F32) => 1f32.to_bits() as i64,
                (BinOp::FMul, _) => 1f64.to_bits() as i64,
                _ if neg => 0,
                (_, Type::F32) => (-0f32).to_bits() as i64,
                _ => (-0f64).to_bits() as i64,
            };
            let mut terms: Vec<Parts> = vec![];
            for x in &s.steps {
                let gate = self.gate(x.gate, s.param, bytes);
                let same = self.splat_const(ty, lanes, nothing(x.neg));
                let term = self.vec(x.term);
                terms.push(
                    (0..term.len())
                        .map(|j| {
                            let left = self.left_mask(Lanes { bytes, count: lanes, from: j as u32 * lanes, factor: 1, down: false });
                            let own = gate.as_ref().map(|g| g[j]);
                            self.both(left, own).map_or(term[j], |m| self.ins(Inst::Select(m, term[j], same)))
                        })
                        .collect(),
                );
            }
            let (phi, _) = self.sums[k];
            let mut acc = phi;
            for at in 0..self.p.vf {
                for (x, parts) in s.steps.iter().zip(&terms) {
                    let v = self.ins(Inst::Extract(parts[(at / lanes) as usize], (at % lanes) as u8));
                    acc = self.ins(Inst::Bin(if x.neg { BinOp::FSub } else { s.op }, acc, v));
                }
            }
            self.set_next(phi, acc);
            self.sums[k] = (phi, acc);
        }
    }

    fn finish_reductions(&mut self, late: bool) {
        for k in 0..self.p.reds.len() {
            let r = self.p.reds[k].clone();
            if r.late != late {
                continue;
            }
            let ty = self.f.ty(r.param);
            if let Some(src) = r.count {
                let w = self.count_width(k);
                let m = self.count_mask(src, r.param, w);
                let (parts, lanes) = self.split(w);
                let m = match (m, self.left) {
                    (m, None) => m,
                    (m, Some(_)) => (0..parts)
                        .map(|j| {
                            let left = self.left_mask(Lanes { bytes: w, count: lanes, from: j * lanes, factor: 1, down: false });
                            self.both(left, m.as_ref().map(|m| m[j as usize]))
                        })
                        .collect(),
                };
                if let Some((phi, _)) = self.red_acc[k].scalar {
                    let mut acc = phi;
                    match m {
                        Some(m) if r.bits.is_some() => acc = self.gather_bits(phi, m, r.bits.unwrap()),
                        Some(m) => {
                            for x in m {
                                let bits = self.ins(Inst::Un(UnOp::MoveMask, x));
                                let n = self.ins(Inst::Un(UnOp::Popcnt, bits));
                                let n = self.emit(|e| if e.f.ty(n) == Type::I64 { n } else { e.cast(CastOp::Zext, Type::I64, n) });
                                acc = self.ins(Inst::Bin(BinOp::Add, acc, n));
                            }
                        }
                        None => {
                            let vf = self.p.vf as i64;
                            acc = self.emit(|e| e.bini(BinOp::Add, acc, vf));
                        }
                    }
                    self.set_next(phi, acc);
                    self.red_acc[k].scalar = Some((phi, acc));
                } else {
                    let phis = self.red_acc[k].phis.clone();
                    let lanes = self.f.ty(phis[0]).lanes();
                    let m = m.unwrap_or_else(|| {
                        let c = self.splat_const(Type::int_of_bytes(w), lanes, -1);
                        vec![c; phis.len()]
                    });
                    let next: Parts = phis.iter().zip(m).map(|(p, m)| self.ins(Inst::Bin(BinOp::Sub, *p, m))).collect();
                    for (p, n) in phis.iter().zip(&next) {
                        self.set_next(*p, *n);
                    }
                    self.red_acc[k].next = next;
                }
                continue;
            }
            let phis = self.red_acc[k].phis.clone();
            let mut next = if let Some(next) = self.added_in_halves(&r, &phis) {
                next
            } else if self.folds_masks(&r) {
                let op = if r.op == RedOp::Or { BinOp::Or } else { BinOp::And };
                let each: Parts = r.terms.iter().flat_map(|(t, _)| self.vec(*t)).collect();
                let each = self.paired(op, each);
                vec![self.ins(Inst::Bin(op, each, phis[0]))]
            } else {
                self.vec(r.next)
            };
            if self.left.is_some() {
                let (bytes, count) = (ty.scalar_bytes(), self.f.ty(phis[0]).lanes());
                for (j, x) in next.iter_mut().enumerate() {
                    let m = self.left_mask(Lanes { bytes, count, from: j as u32 * count, factor: 1, down: false }).unwrap();
                    *x = self.ins(Inst::Select(m, *x, phis[j]));
                }
            }
            for (p, n) in phis.iter().zip(&next) {
                self.set_next(*p, *n);
            }
            self.red_acc[k].next = next;
            match r.overflow {
                Overflow::Magnitude => {
                    let g = self.red_acc[k].guard[0];
                    let mut each: Parts = vec![];
                    let lanes = self.f.ty(g).lanes();
                    for (t, _) in &r.terms {
                        for x in self.vec_left(*t) {
                            each.push(match self.red_acc[k].room {
                                Some(room) => {
                                    let c = self.splat(room, lanes);
                                    self.ins(Inst::Bin(BinOp::Add, x, c))
                                }
                                None => x,
                            });
                        }
                    }
                    let each = if self.p.masks { each.into_iter().reduce(|a, b| self.ins(Inst::Bin(BinOp::Or, a, b))).unwrap() } else { self.paired(BinOp::Or, each) };
                    let acc = self.ins(Inst::Bin(BinOp::Or, each, g));
                    self.set_next(g, acc);
                    self.red_acc[k].guard_next = vec![acc];
                }
                Overflow::AbsSum => {
                    let gs = self.red_acc[k].guard.clone();
                    let mut acc = gs.clone();
                    for (t, _) in &r.terms {
                        let mut x = self.vec_left(*t);
                        if r.signed {
                            x = x.into_iter().map(|x| self.ins(Inst::Un(UnOp::Abs, x))).collect();
                        }
                        let x = self.resize_int(x, Type::I64, false);
                        acc = acc.into_iter().zip(x).map(|(a, x)| self.ins(Inst::Bin(BinOp::Add, a, x))).collect();
                    }
                    for (g, a) in gs.iter().zip(&acc) {
                        self.set_next(*g, *a);
                    }
                    self.red_acc[k].guard_next = acc;
                }
                _ => {}
            }
        }
    }

    fn added_in_halves(&mut self, r: &Red, phis: &[Value]) -> Option<Parts> {
        const MOST: u32 = 1 << 14;
        let exact = matches!(r.overflow, Overflow::Impossible | Overflow::Bounded);
        let plain = r.op == RedOp::Add && self.f.ty(r.param) == Type::I64 && r.adds_in_every_turn();
        if !plain || !exact || self.left.is_some() || phis.len() < 4 || self.p.vf * r.terms.len() as u32 > MOST {
            return None;
        }
        let narrow = |t: &(Value, bool)| match self.f.def_inst(t.0)? {
            Inst::Cast(o @ (CastOp::Sext | CastOp::Zext), _, x) if !t.1 && self.f.ty(x) == Type::I16 && self.inside(x) && !self.p.cuts.contains_key(&t.0) => Some((x, o == CastOp::Sext)),
            _ => None,
        };
        let terms = r.terms.iter().map(narrow).collect::<Option<Vec<_>>>()?;
        let mut each = vec![];
        for (x, signed) in terms {
            match self.half_of_records(x, signed) {
                Some(parts) => each.extend(parts),
                None => {
                    let parts = self.vec(x);
                    each.extend(self.resize_int(parts, Type::I32, signed));
                }
            }
        }
        let sum = self.paired(BinOp::Add, each);
        let wide = self.resize_int(vec![sum], Type::I64, true);
        let mut next = phis.to_vec();
        for (n, x) in next.iter_mut().zip(wide) {
            *n = self.ins(Inst::Bin(BinOp::Add, *n, x));
        }
        Some(next)
    }
    fn half_of_records(&mut self, x: Value, signed: bool) -> Option<Parts> {
        let Def::Inst(i, _) = self.f.values[x].def else { return None };
        let m = *self.p.mem.get(&i)?;
        let Shape::Strided { factor: 2, member, .. } = m.shape else { return None };
        if self.p.grouped || !matches!(self.f.insts[i].op, Inst::Load(..)) {
            return None;
        }
        let (_, lanes) = self.split(4);
        let by = self.splat_const(Type::I32, lanes, 16);
        let low = self.splat_const(Type::I32, lanes, 0xffff);
        let down = if signed { BinOp::AShr } else { BinOp::LShr };
        let raw = self.whole_records(&m);
        let half = |g: &mut Self, x: Value| {
            let x = g.recast(x, Type::I32.vec(lanes));
            if member == 0 && !signed {
                return g.ins(Inst::Bin(BinOp::And, x, low));
            }
            let x = if member == 0 { g.ins(Inst::Bin(BinOp::Shl, x, by)) } else { x };
            g.ins(Inst::Bin(down, x, by))
        };
        Some(raw.into_iter().map(|x| half(self, x)).collect())
    }
    fn doubled(&mut self, v: Value) -> Value {
        if let Some(&x) = self.scalar.get(&v) {
            return x;
        }
        let Def::Param(b, k) = self.f.values[v].def else { unreachable!() };
        let init = edge_args(self.f, self.p.shape.pre, b)[k as usize];
        let ty = self.f.ty(v);
        let phi = self.phi(ty, init);
        self.scalar.insert(v, phi);
        let vf = self.p.vf;
        let next = self.emit(|e| if vf < ty.scalar_bits() { e.bini(BinOp::Shl, phi, vf as i64) } else { e.iconst(ty, 0) });
        self.set_next(phi, next);
        phi
    }

    fn push_bits(&mut self, phi: Value, all: Value, place: Place) -> Value {
        let ty = self.f.ty(phi);
        let (vf, w) = (self.p.vf.min(64) as i64, ty.scalar_bits() as i64);
        self.emit(|e| {
            let beyond = if place == Place::Above && vf > w { e.bini(BinOp::LShr, all, vf - w) } else { all };
            let new = if ty == Type::I64 { beyond } else { e.cast(CastOp::Trunc, ty, beyond) };
            if vf >= w {
                return new;
            }
            let (kept, new) = if place == Place::Below { (e.bini(BinOp::Shl, phi, vf), new) } else { (e.bini(BinOp::LShr, phi, vf), e.bini(BinOp::Shl, new, w - vf)) };
            e.bin(BinOp::Or, kept, new)
        })
    }

    fn gather_bits(&mut self, phi: Value, mut m: Parts, bits: Bits) -> Value {
        let lanes = self.f.ty(m[0]).lanes() as i64;
        if bits.down != self.p.mirrored {
            m = m.into_iter().rev().map(|x| self.backwards(x)).collect();
        }
        if !matches!(bits.place, Place::At(_)) && self.p.vf > 64 {
            let kept = 64 / lanes as usize;
            m = if bits.place == Place::Above { m.split_off(m.len() - kept) } else { m[..kept].to_vec() };
        }
        let below = if bits.down { self.p.vf as i64 - 1 } else { 0 };
        let mut all: Option<Value> = None;
        for (j, x) in m.into_iter().enumerate() {
            let set = self.ins(Inst::Un(UnOp::MoveMask, x));
            all = Some(self.emit(|e| {
                let set = if e.f.ty(set) == Type::I64 { set } else { e.cast(CastOp::Zext, Type::I64, set) };
                let set = if j == 0 { set } else { e.bini(BinOp::Shl, set, j as i64 * lanes) };
                all.map_or(set, |a| e.bin(BinOp::Or, a, set))
            }));
        }
        let at = match bits.place {
            Place::At(at) => self.scalar(at),
            Place::Times(q) => {
                let q = self.doubled(q);
                return self.emit(|e| {
                    let q = if e.f.ty(q) == Type::I64 { q } else { e.cast(CastOp::Zext, Type::I64, q) };
                    let set = e.bin(BinOp::Mul, all.unwrap(), q);
                    e.bin(BinOp::Or, phi, set)
                });
            }
            place => return self.push_bits(phi, all.unwrap(), place),
        };
        self.emit(|e| {
            let at = if e.f.ty(at) == Type::I64 { at } else { e.cast(CastOp::Zext, Type::I64, at) };
            let at = e.bini(BinOp::Add, at, -below);
            let set = e.bin(if below == 0 { BinOp::Shl } else { BinOp::Rotl }, all.unwrap(), at);
            e.bin(BinOp::Or, phi, set)
        })
    }

    fn store_all(&mut self) {
        let stores = self.p.stores.clone();
        let mut done: Vec<u32> = vec![];
        for &i in &stores {
            let m = self.p.mem[&i];
            let v = m.store.unwrap();
            let mem = self.mem_flags(&m);
            let size = m.ty.bytes();
            if let Shape::Strided { factor, group, .. } = m.shape {
                let last = stores.iter().rev().find(|j| matches!(self.p.mem[j].shape, Shape::Strided { group: g, .. } if g == group)).unwrap();
                if *last != i || done.contains(&group) {
                    continue;
                }
                done.push(group);
                self.store_group(&stores, group, factor);
                continue;
            }
            let parts = self.stored(v);
            let lanes = self.f.ty(parts[0]).lanes();
            let mask = if m.masked { None } else { self.block_mask(m.block, size) };
            for (j, x) in parts.into_iter().enumerate() {
                let j = j as u32;
                let (shift, mut x) = match m.shape {
                    Shape::Reverse => (-(self.down_to(j, lanes) * size as i64), self.reversed(x)),
                    _ => ((j * lanes * size) as i64, x),
                };
                let only = self.access_mask(&m, j, lanes);
                let (p, o) = self.part_addr(&m, shift);
                if let Some(k) = &mask {
                    let ty = self.f.ty(x);
                    let old = self.ins(Inst::Load(ty, p, o, speculative(m.mem)));
                    x = self.ins(Inst::Select(k[j as usize], x, old));
                }
                self.ins_store(x, p, o, mem, only);
            }
        }
    }
    fn stored(&mut self, v: Value) -> Parts {
        if self.f.ty(v) == Type::B1 {
            let (_, lanes) = self.split(1);
            let m = self.mask(v, 1);
            let one = self.splat_const(Type::I8, lanes, 1);
            return m.into_iter().map(|x| self.ins(Inst::Bin(BinOp::And, x, one))).collect();
        }
        self.vec(v)
    }
    fn ins_store(&mut self, x: Value, p: Value, o: i32, mem: Mem, mask: Option<Value>) {
        let op = match mask {
            Some(k) => Inst::MaskStore(x, k, p, o, mem),
            None => Inst::Store(x, p, o, mem),
        };
        let i = self.f.make_inst(op, &[], self.span);
        self.body.push(i);
    }
    fn store_group(&mut self, stores: &[InstId], group: u32, factor: u32) {
        let mut members: Vec<Vec<MemOp>> = vec![vec![]; factor as usize];
        for i in stores {
            let m = self.p.mem[i];
            if let Shape::Strided { group: g, member, .. } = m.shape
                && g == group
            {
                members[member as usize].push(m);
            }
        }
        let first = members[0][0];
        let size = first.ty.bytes();
        let ity = Type::int_of_bytes(size);
        let vals: Vec<Parts> = members
            .iter()
            .map(|m| {
                let mut p = match self.p.kept.get(&m[0].inst) {
                    Some(old) => match self.f.values[*old].def {
                        Def::Inst(i, _) if self.f.ty(*old) == Type::B1 => self.load_vec(i),
                        _ => self.vec(*old),
                    },
                    None => self.stored(m[0].store.unwrap()),
                };
                for x in &m[!self.p.kept.contains_key(&m[0].inst) as usize..] {
                    let new = self.stored(x.store.unwrap());
                    p = match self.block_mask(x.block, size) {
                        Some(k) => (0..p.len()).map(|j| self.ins(Inst::Select(k[j], new[j], p[j]))).collect(),
                        None => new,
                    };
                }
                let l = self.f.ty(p[0]).lanes();
                p.into_iter().map(|x| self.recast(x, ity.vec(l))).collect()
            })
            .collect();
        let lanes = self.f.ty(vals[0][0]).lanes();
        let mem = self.mem_flags(&first);
        for j in 0..vals[0].len() {
            let row: Parts = vals.iter().map(|v| v[j]).collect();
            if vals[0].len() == 1 && self.p.narrows(factor, size, lanes) {
                let mut rows = row;
                while rows.len() > 1 {
                    let half = rows.len() / 2;
                    let n = self.f.ty(rows[0]).lanes();
                    rows = (0..half).map(|k| self.emit(|e| e.shuffle(rows[k], rows[k + half], (0..2 * n).map(|t| (t / 2 + (t % 2) * n) as u8).collect()))).collect();
                }
                let (p, o) = self.part_addr(&first, 0);
                self.ins_store(rows[0], p, o, mem, None);
                continue;
            }
            if self.p.weaves(factor)
                && let Some(joined) = self.emit(|e| weave::join(e, &row))
            {
                for (out, x) in joined.into_iter().enumerate() {
                    let from = (j as u32 * factor + out as u32) * lanes;
                    let mask = self.left_mask(Lanes { bytes: size, count: lanes, from, factor, down: false });
                    let (p, o) = self.part_addr(&first, (from * size) as i64);
                    self.ins_store(x, p, o, mem, mask);
                }
                continue;
            }
            for out in 0..factor {
                let spot = |t: u32| ((out * lanes + t) % factor, (out * lanes + t) / factor);
                let mut acc = vals[0][j];
                for r in 1..factor {
                    let mask: Vec<u8> = (0..lanes)
                        .map(|t| {
                            let (who, idx) = spot(t);
                            if who == r {
                                (lanes + idx) as u8
                            } else if who > r {
                                0
                            } else if r == 1 {
                                idx as u8
                            } else {
                                t as u8
                            }
                        })
                        .collect();
                    acc = self.emit(|e| e.shuffle(acc, vals[r as usize][j], mask));
                }
                let from = (j as u32 * factor + out) * lanes;
                let mask = self.left_mask(Lanes { bytes: size, count: lanes, from, factor, down: false });
                let (p, o) = self.part_addr(&first, (from * size) as i64);
                self.ins_store(acc, p, o, mem, mask);
            }
        }
    }
}

fn inclusive(f: &Function, cc: Cc, k: Value) -> Option<(Cc, i64)> {
    let c = f.as_iconst(k)?;
    let bits = f.ty(k).scalar_bits();
    let c = c as u64 & (u64::MAX >> (64 - bits));
    match cc {
        Cc::Ult if c > 0 => Some((Cc::Ule, (c - 1) as i64)),
        Cc::Ugt if c < u64::MAX >> (64 - bits) => Some((Cc::Uge, (c + 1) as i64)),
        _ => None,
    }
}

fn list(f: &mut Function, v: &[Value]) -> List<Value> {
    f.vals.extend(v.iter().copied())
}

pub fn build(f: &mut Function, n: &Nest, p: &Plan, follows: Option<Block>) -> Done {
    let sh = &p.shape;
    let span = f.blocks[sh.latch].term_span;
    let h = sh.header;
    let vf = p.vf;
    let vpre = f.add_block();
    let vhead = f.add_block();
    let middle = f.add_block();
    let spre = f.add_block();
    let entry_args = edge_args(f, sh.pre, h).to_vec();
    let tys: Vec<Type> = f.blocks[h].params.iter().map(|x| f.ty(*x)).collect();
    let sparams: Vec<Value> = tys.iter().map(|t| f.add_param(spre, *t)).collect();
    f.blocks[spre].term = Term::Jump(Target { block: h, args: list(f, &sparams) });
    f.blocks[spre].term_span = span;
    assume_resumed(f, spre, p.resumed, span);

    let mut e = Emit::new(f, span);
    let trip = emit_trip(&mut e, &p.trip);
    let mut count = trip;
    for l in &p.limits {
        let t = emit_trip(&mut e, l);
        let t = e.bini(BinOp::Add, t, -1);
        count = e.bin(BinOp::UMin, count, t);
    }
    if let Some(c) = p.clamp
        && p.trip.known.is_none_or(|k| k > c)
    {
        let c = e.iconst(Type::I64, c as i64);
        count = e.bin(BinOp::UMin, count, c);
    }
    if p.leave_one {
        let less = e.bini(BinOp::Add, trip, -1);
        count = if count == trip { less } else { e.bin(BinOp::UMin, count, less) };
    }
    if p.gap && !p.limits.is_empty() {
        let one = e.iconst(Type::I64, 1);
        let some = e.bin(BinOp::UMax, count, one);
        count = e.bini(BinOp::Add, some, -1);
    }
    let whole = if p.masked.is_some() { trip } else { e.bini(BinOp::And, count, -(vf as i64)) };
    let mut ok = if p.masked.is_some() {
        let most = p.clamp.unwrap_or(u64::MAX - 1).min(u64::MAX - 1);
        let before = e.bini(BinOp::Add, trip, -1);
        let most = e.iconst(Type::I64, most as i64);
        e.cmp(Cc::Ult, before, most)
    } else {
        let lim = e.iconst(Type::I64, vf as i64);
        e.cmp(Cc::Uge, count, lim)
    };
    for &(v, signed) in &p.start_checks {
        let ty = e.f.ty(v);
        let bits = ty.scalar_bits();
        let c = if signed {
            let b = e.bini(BinOp::Add, v, 1i64 << (bits - 2));
            let top = e.iconst(ty, 1i64 << (bits - 1));
            e.cmp(Cc::Ult, b, top)
        } else {
            let top = e.iconst(ty, 1i64 << (bits - 1));
            e.cmp(Cc::Ult, v, top)
        };
        ok = e.and(ok, c);
    }
    let long = (!p.conflicts.is_empty() && follows.is_none() && e.f.as_iconst(ok).is_none()).then_some(ok);
    let before = std::mem::take(&mut e.out);
    for Conflict { spans: (a, b), may_be_the_same } in &p.conflicts {
        let mut ends = |s: &Span32| {
            let extent = e.bini(BinOp::Mul, count, s.stride);
            let (base, first, end) = emit_start(&mut e, &s.base, s.lo, s.hi);
            let far = e.bin(BinOp::Add, base, extent);
            let (lo, hi) = if s.stride >= 0 { ((base, first), (far, end - s.stride)) } else { ((far, first - s.stride), (base, end)) };
            (e.bini(BinOp::Add, lo.0, lo.1), e.bini(BinOp::Add, hi.0, hi.1))
        };
        let (a, b) = (ends(a), ends(b));
        let mut c = emit_apart(&mut e, a, b);
        if *may_be_the_same {
            let same = e.cmp(Cc::Eq, a.0, b.0);
            c = e.ins(Inst::Bin(BinOp::Or, c, same));
        }
        ok = if long == Some(ok) { c } else { e.and(ok, c) };
    }
    let checks = std::mem::replace(&mut e.out, before);
    e.append_to(sh.pre);

    let first_domain = f.alias.iter().map(|c| c.domain + 1).max().unwrap_or(0);
    let mut g = Gen {
        f,
        n,
        p,
        slim: FxHashMap::default(),
        pre: vec![],
        body: vec![],
        in_pre: false,
        span,
        header: vhead,
        phis: vec![],
        scalar: FxHashMap::default(),
        parts: FxHashMap::default(),
        masks: FxHashMap::default(),
        evens: FxHashMap::default(),
        apart: FxHashMap::default(),
        block_masks: FxHashMap::default(),
        edge_masks: FxHashMap::default(),
        group_loads: FxHashMap::default(),
        neighbours: FxHashMap::default(),
        quarters: FxHashMap::default(),
        bits_loaded: FxHashMap::default(),
        ivs: FxHashMap::default(),
        red_acc: vec![Acc::default(); p.reds.len()],
        sums: vec![],
        rec_phi: FxHashMap::default(),
        overflow: FxHashMap::default(),
        lanes: FxHashMap::default(),
        pairs: FxHashMap::default(),
        left: None,
        turns: whole,
        left_masks: FxHashMap::default(),
        first_domain,
        known_apart: FxHashMap::default(),
    };
    let once = p.masked.is_some_and(|most| most <= vf as u64);
    let remaining = (p.masked.is_some() && !once).then(|| g.phi(Type::I64, trip));
    if p.masked.is_some() {
        g.left = Some(match remaining {
            Some(r) => g.emit(|e| {
                let most = e.iconst(Type::I64, vf as i64);
                e.bin(BinOp::UMin, r, most)
            }),
            None => trip,
        });
    }
    g.reductions();
    for (k, hd) in p.headers.iter().enumerate() {
        if let Header::Doubled = hd {
            g.doubled(g.f.blocks[h].params[k]);
        }
        if let Header::Rec(_) = hd {
            let v = g.f.blocks[h].params[k];
            let ty = g.f.ty(v);
            let (_, lanes) = g.split(ty.scalar_bytes());
            let init = g.splat(entry_args[k], lanes);
            let phi = g.phi(ty.vec(lanes), init);
            g.rec_phi.insert(v, phi);
        }
    }

    let mut bail: Vec<(u32, Parts)> = vec![];
    for b in &p.bails {
        let (w, c) = match b.bound {
            Some(x) => g.beyond(x),
            None => {
                let w = g.natural(b.cond);
                let c = g.mask(b.cond, w);
                (w, if b.when { c } else { g.invert(c) })
            }
        };
        let c = match g.block_mask(b.block, w) {
            None => c,
            Some(m) => c.into_iter().zip(m).map(|(x, m)| g.ins(Inst::Bin(BinOp::And, x, m))).collect(),
        };
        bail.push((w, c));
    }
    for &i in &p.stores {
        let m = p.mem[&i];
        if !p.late.contains(&i) {
            g.stored(m.store.unwrap());
        }
        g.block_mask(m.block, m.ty.bytes());
        g.scalar(m.ptr);
    }
    for &i in &p.flagged {
        let v = g.f.insts[i].first;
        g.vec(v);
    }
    g.add_in_order();
    g.finish_reductions(false);
    for (k, hd) in p.headers.iter().enumerate() {
        if let Header::Rec(next) = hd {
            let v = g.f.blocks[h].params[k];
            let last = *g.vec(*next).last().unwrap();
            if p.scans.get(next).is_some_and(|s| s.param == v) {
                continue;
            }
            let phi = g.rec_phi[&v];
            g.set_next(phi, last);
        }
    }
    let mut lasts: FxHashMap<Value, Value> = FxHashMap::default();
    if !p.leave_one {
        for (_, o) in &p.live_out {
            if let LiveOut::Last(v) = o {
                let x = *g.vec(*v).last().unwrap();
                lasts.insert(*v, x);
            }
        }
    }

    let mut late: Vec<(u32, Parts)> = vec![];
    let mut widths: Vec<u32> = g.overflow.keys().copied().collect();
    widths.sort();
    for w in widths {
        let bad = g.overflow.remove(&w).unwrap();
        if p.deferred {
            let mut acc = bad[0];
            for x in &bad[1..] {
                acc = g.ins(Inst::Bin(BinOp::Or, acc, *x));
            }
            let lanes = g.f.ty(acc).lanes();
            let zero = g.splat_const(Type::int_of_bytes(w), lanes, 0);
            let ty = g.f.ty(acc);
            let phi = g.phi(ty, zero);
            let n = g.ins(Inst::Bin(BinOp::Or, phi, acc));
            g.set_next(phi, n);
            late.push((w, vec![n]));
        } else {
            bail.push((w, bad));
        }
    }

    let mut latch = vhead;
    if !bail.is_empty() {
        for (k, hd) in p.headers.iter().enumerate() {
            if let Header::Iv(_) = hd {
                let v = g.f.blocks[h].params[k];
                g.scalar(v);
            }
        }
        let mut c: Option<Value> = None;
        let mut by: FxHashMap<u32, Parts> = FxHashMap::default();
        let mut order: Vec<u32> = vec![];
        for (w, x) in bail {
            match by.get_mut(&w) {
                None => {
                    by.insert(w, x);
                    order.push(w);
                }
                Some(a) => {
                    let joined: Parts = a.clone().into_iter().zip(x).map(|(p, q)| g.ins(Inst::Bin(BinOp::Or, p, q))).collect();
                    by.insert(w, joined);
                }
            }
        }
        for w in order {
            let x = g.any(by.remove(&w).unwrap());
            c = Some(match c {
                None => x,
                Some(c) => g.ins(Inst::Bin(BinOp::Or, c, x)),
            });
        }
        let insts = std::mem::take(&mut g.body);
        g.f.blocks[vhead].insts = insts;
        let t = if let Some(to) = p.leaves_to {
            let args = g.f.vals[to.args].to_vec();
            Target { block: to.block, args: list(g.f, &args) }
        } else {
            let out = g.f.add_block();
            let vals = resume(&mut g, &entry_args, whole, false);
            let insts = std::mem::take(&mut g.body);
            g.f.blocks[out].insts = insts;
            let args = list(g.f, &vals);
            g.f.blocks[out].term = Term::Jump(Target { block: spre, args });
            g.f.blocks[out].term_span = span;
            Target { block: out, args: List::EMPTY }
        };
        let rest = g.f.add_block();
        let r = Target { block: rest, args: List::EMPTY };
        g.f.blocks[vhead].term = Term::Br { cond: c.unwrap(), then: t, els: r, hint: Hint::Unlikely };
        g.f.blocks[vhead].term_span = span;
        latch = rest;
    }
    for i in p.stores.iter().filter(|i| p.late.contains(i)) {
        g.stored(p.mem[i].store.unwrap());
    }
    g.finish_reductions(true);
    g.store_all();

    let iv = p.headers.iter().enumerate().find_map(|(k, hd)| {
        let v = g.f.blocks[h].params[k];
        match hd {
            Header::Iv(s) if s.as_const().is_some_and(|d| d.unsigned_abs() == 1) && g.f.ty(v) == Type::I64 => g.scalar.get(&v).map(|x| (*x, entry_args[k], s.as_const().unwrap())),
            _ => None,
        }
    });
    let (next, end) = match iv {
        _ if p.masked.is_some() => {
            let none = g.hoisted(|g| g.emit(|e| e.iconst(Type::I64, 0)));
            let next = remaining.map_or(none, |r| {
                let next = g.emit(|e| {
                    let by = e.iconst(Type::I64, vf as i64);
                    e.bin(BinOp::USubSat, r, by)
                });
                g.set_next(r, next);
                next
            });
            (next, none)
        }
        Some((phi, start, d)) => {
            let next = g.phis.iter().find(|x| x.param == phi).unwrap().next;
            let end = g.hoisted(|g| g.emit(|e| if d == 1 { e.bin(BinOp::Add, start, whole) } else { e.bin(BinOp::Sub, start, whole) }));
            (next, end)
        }
        None => {
            let zero = g.hoisted(|g| g.emit(|e| e.iconst(Type::I64, 0)));
            let k = g.phi(Type::I64, zero);
            let next = g.emit(|e| e.bini(BinOp::Add, k, vf as i64));
            g.set_next(k, next);
            (next, whole)
        }
    };
    let earlier: Vec<Block> = (latch != vhead).then_some(vhead).into_iter().collect();
    let counters = g.sink_steps(&earlier);
    g.body.extend(counters);
    let more = g.emit(|e| e.ins(Inst::Cmp(Cc::Ne, next, end)));
    let nexts: Vec<Value> = g.phis.iter().map(|x| x.next).collect();
    let inits: Vec<Value> = g.phis.iter().map(|x| x.init).collect();
    let body = std::mem::take(&mut g.body);
    g.f.blocks[latch].insts = body;
    let back = Target { block: vhead, args: list(g.f, &nexts) };
    let out = Target { block: middle, args: List::EMPTY };
    g.f.blocks[latch].term = if once { Term::Jump(out) } else { Term::Br { cond: more, then: back, els: out, hint: Hint::None } };
    g.f.blocks[latch].term_span = span;

    let vals = resume(&mut g, &entry_args, whole, true);
    let mut good: Option<Value> = None;
    let mut require = |g: &mut Gen, c: Value| {
        good = Some(match good {
            None => c,
            Some(x) => g.ins(Inst::Bin(BinOp::And, x, c)),
        });
    };
    for (_, x) in late {
        let any = g.any(x);
        let c = g.emit(|e| {
            let z = e.iconst(Type::B1, 0);
            e.cmp(Cc::Eq, any, z)
        });
        require(&mut g, c);
    }
    for (k, r) in p.reds.iter().enumerate() {
        let ty = g.f.ty(r.param);
        match r.overflow {
            Overflow::Magnitude => {
                let x = g.red_acc[k].guard_next[0];
                let s = g.ins(Inst::Reduce(RedOp::Or, x));
                let (room, turns) = (g.red_acc[k].room, g.turns);
                let c = g.emit(|e| match room {
                    Some(room) => {
                        let top = e.bini(BinOp::Shl, room, 1);
                        e.cmp(Cc::Ult, s, top)
                    }
                    None => {
                        let most = e.bini(BinOp::Mul, turns, r.terms.len() as i64);
                        let (over, all) = (e.bin(BinOp::UMulHi, s, most), e.bin(BinOp::Mul, s, most));
                        let zero = e.iconst(Type::I64, 0);
                        let (none, low) = (e.cmp(Cc::Eq, over, zero), e.cmp(Cc::Sge, all, zero));
                        e.and(none, low)
                    }
                });
                require(&mut g, c);
            }
            Overflow::AbsSum => {
                let mut parts = g.red_acc[k].guard_next.clone();
                while parts.len() > 1 {
                    let b = parts.pop().unwrap();
                    parts[0] = g.ins(Inst::Bin(BinOp::Add, parts[0], b));
                }
                let s = g.ins(Inst::Reduce(RedOp::Add, parts[0]));
                let c = g.emit(|e| {
                    let st = e.cast(if r.signed { CastOp::Sext } else { CastOp::Zext }, Type::I64, r.start);
                    let st = if r.signed { e.ins(Inst::Un(UnOp::Abs, st)) } else { st };
                    let total = e.bin(BinOp::Add, s, st);
                    let top = e.iconst(Type::I64, (1i64 << (ty.scalar_bits() - r.signed as u32)) - 1);
                    e.cmp(Cc::Ule, total, top)
                });
                require(&mut g, c);
            }
            _ => {}
        }
    }
    let mut finals: Vec<Value> = vec![];
    if !p.leave_one {
        for (k, o) in &p.live_out {
            debug_assert_eq!(*k, finals.len());
            let v = match o {
                LiveOut::Invariant(v) => *v,
                LiveOut::Reduced(r) => vals[p.reds[*r].index],
                LiveOut::Summed(r) => vals[p.sums[*r].index],
                LiveOut::Last(v) => {
                    let x = lasts[v];
                    let l = g.f.ty(x).lanes();
                    g.ins(Inst::Extract(x, l as u8 - 1))
                }
                LiveOut::Affine(base, d, ty) => g.emit(|e| {
                    let b = if ty.is_ptr() { emit_ptr(e, base) } else { emit_int(e, base) };
                    let k = e.bini(BinOp::Add, trip, -1);
                    let k = e.bini(BinOp::Mul, k, *d);
                    if ty.is_ptr() { e.ins(Inst::Addr { base: b, index: k, scale: 1, disp: 0 }) } else { e.bin(BinOp::Add, b, k) }
                }),
            };
            finals.push(v);
        }
    }
    let all = (!p.leave_one && p.masked.is_none()).then(|| g.emit(|e| e.cmp(Cc::Eq, whole, trip)));
    let body = std::mem::take(&mut g.body);
    g.f.blocks[middle].insts = body;
    let mut rest = Target { block: spre, args: list(g.f, &vals) };
    let redo = Target { block: spre, args: list(g.f, &entry_args) };
    let again = follows.filter(|_| latch == vhead).and_then(|_| last_turn(&mut g, &entry_args, trip));
    let mut tail = middle;
    if let Some(c) = good {
        let next = g.f.add_block();
        g.f.blocks[middle].term = Term::Br { cond: c, then: Target { block: next, args: List::EMPTY }, els: redo, hint: Hint::Likely };
        g.f.blocks[middle].term_span = span;
        tail = next;
    }
    if let Some((block, args, _)) = &again {
        rest = Target { block: *block, args: list(g.f, args) };
    }
    g.f.blocks[tail].term = match (all, p.latch_exit) {
        (Some(c), Some(x)) => {
            let done = Target { block: x, args: list(g.f, &finals) };
            Term::Br { cond: c, then: done, els: rest, hint: Hint::None }
        }
        (None, Some(x)) if p.masked.is_some() => Term::Jump(Target { block: x, args: list(g.f, &finals) }),
        _ => Term::Jump(rest),
    };
    g.f.blocks[tail].term_span = span;
    let pre = std::mem::take(&mut g.pre);
    let start = Target { block: vhead, args: list(g.f, &inits) };
    g.f.blocks[if again.is_some() { sh.pre } else { vpre }].insts.extend(pre);
    g.f.blocks[vpre].term = Term::Jump(start);
    g.f.blocks[vpre].term_span = span;
    let mut skip = Target { block: spre, args: list(f, &entry_args) };
    if let (Some((block, args, before)), Some(wide)) = (again, follows) {
        f.blocks[sh.pre].insts.extend(before);
        let again = Target { block, args: list(f, &args) };
        skip = arrive(f, n, sh.pre, wide, again, skip);
    }
    let go = Target { block: vpre, args: List::EMPTY };
    let on = |f: &Function, ok: Value, go: Target, skip: Target| match f.as_iconst(ok) {
        Some(1) => Term::Jump(go),
        Some(_) => Term::Jump(skip),
        None => Term::Br { cond: ok, then: go, els: skip, hint: Hint::None },
    };
    let mut first = sh.pre;
    if let Some(long) = long {
        first = f.add_block();
        let short = Target { block: spre, args: list(f, &entry_args) };
        f.blocks[sh.pre].term = on(f, long, Target { block: first, args: List::EMPTY }, short);
        f.blocks[first].term_span = span;
    }
    f.blocks[first].insts.extend(checks);
    f.blocks[first].term = on(f, ok, go, skip);
    Done { scalar_header: h, vector_header: vhead }
}

fn last_turn(g: &mut Gen, entry: &[Value], trip: Value) -> Option<(Block, Vec<Value>, Vec<InstId>)> {
    let (p, vhead, span) = (g.p, g.header, g.span);
    let origin = |g: &Gen, x: Value| (0..p.headers.len()).find(|k| g.scalar.get(&g.f.blocks[p.shape.header].params[*k]) == Some(&x));
    let phis: Vec<(Value, Option<usize>)> = g.phis.iter().map(|x| (x.param, origin(g, x.param))).collect();
    let reads = g.pre.iter().any(|i| g.f.insts[*i].op.reads_mem() || g.f.insts[*i].op.has_effect());
    if reads || phis.iter().any(|(x, k)| k.is_none() && g.f.ty(*x) != Type::I64) {
        return None;
    }
    let held = std::mem::take(&mut g.body);
    let args = g.emit(|e| {
        let first = e.bini(BinOp::Add, trip, -(p.vf as i64));
        let place = |e: &mut Emit, k: usize| {
            let Header::Iv(step) = p.headers[k] else { unreachable!() };
            let by = e.bini(BinOp::Mul, first, step.as_const().unwrap());
            let ty = e.f.ty(entry[k]);
            if ty.is_ptr() {
                return e.ins(Inst::Addr { base: entry[k], index: by, scale: 1, disp: 0 });
            }
            let by = if ty.scalar_bits() < 64 { e.cast(CastOp::Trunc, ty, by) } else { by };
            e.bin(BinOp::Add, entry[k], by)
        };
        phis.iter().map(|(_, k)| k.map_or(first, |k| place(e, k))).collect::<Vec<_>>()
    });
    let before = std::mem::replace(&mut g.body, held);
    let once = g.f.add_block();
    let mut map = Subst::default();
    for (x, _) in &phis {
        let ty = g.f.ty(*x);
        let y = g.f.add_param(once, ty);
        map.insert(*x, y);
    }
    for i in g.f.blocks[vhead].insts.clone() {
        let mut op = g.f.insts[i].op;
        visit_direct(&mut op, |x| *x = get(&map, *x));
        let v = g.f.insts[i].first;
        let ty = v.is_some().then(|| g.f.ty(v));
        let c = g.f.make_inst(op, ty.as_slice(), g.f.spans[i]);
        g.f.blocks[once].insts.push(c);
        if v.is_some() {
            map.insert(v, g.f.insts[c].first);
        }
    }
    g.f.blocks[once].term = Term::Jump(Target { block: p.latch_exit?, args: List::EMPTY });
    g.f.blocks[once].term_span = span;
    Some((once, args, before))
}

fn arrive(f: &mut Function, n: &Nest, pre: Block, wide: Block, again: Target, scalar: Target) -> Target {
    let ran = f.add_param(pre, Type::B1);
    let span = f.blocks[pre].term_span;
    let mut preds = n.cfg.preds[pre].to_vec();
    preds.sort();
    preds.dedup();
    for q in preds {
        let mut e = Emit::new(f, span);
        let c = e.iconst(Type::B1, n.cfg.dominates(wide, q) as i64);
        e.append_to(q);
        push_args(f, q, pre, &[c]);
    }
    let split = f.add_block();
    f.blocks[split].term = Term::Br { cond: ran, then: again, els: scalar, hint: Hint::None };
    f.blocks[split].term_span = span;
    Target { block: split, args: List::EMPTY }
}

fn resume(g: &mut Gen, entry: &[Value], whole: Value, end: bool) -> Vec<Value> {
    let p = g.p;
    let h = p.shape.header;
    let mut out = vec![];
    for k in 0..p.headers.len() {
        let v = g.f.blocks[h].params[k];
        let ty = g.f.ty(v);
        out.push(match p.headers[k] {
            Header::Iv(step) => {
                if let Some(&phi) = g.scalar.get(&v) {
                    if end { g.phis.iter().find(|x| x.param == phi).unwrap().next } else { phi }
                } else {
                    debug_assert!(end, "induction variables are materialized before an early exit");
                    let start = entry[k];
                    g.emit(|e| {
                        let s = emit_int(e, &step);
                        let by = e.bin(BinOp::Mul, whole, s);
                        if ty.is_ptr() {
                            e.ins(Inst::Addr { base: start, index: by, scale: 1, disp: 0 })
                        } else {
                            let by = if ty.scalar_bits() < 64 { e.cast(CastOp::Trunc, ty, by) } else { by };
                            e.bin(BinOp::Add, start, by)
                        }
                    })
                }
            }
            Header::Sum(k) => if end { g.sums[k].1 } else { g.sums[k].0 },
            Header::Doubled => {
                let phi = g.doubled(v);
                if end { g.phis.iter().find(|x| x.param == phi).unwrap().next } else { phi }
            }
            Header::Red(r) => {
                let red = &p.reds[r];
                if red.count.is_some() {
                    let total = match g.red_acc[r].scalar {
                        Some((phi, next)) => if end { next } else { phi },
                        None => {
                            let parts = if end { g.red_acc[r].next.clone() } else { g.red_acc[r].phis.clone() };
                            let x = sum_parts(g, RedOp::Add, parts);
                            g.emit(|e| e.cast(CastOp::Zext, Type::I64, x))
                        }
                    };
                    if red.bits.is_some_and(|b| b.shifts()) {
                        out.push(total);
                        continue;
                    }
                    g.emit(|e| {
                        let t = if ty.scalar_bits() < 64 { e.cast(CastOp::Trunc, ty, total) } else { total };
                        e.bin(if red.bits.is_some() { bin_of(red.op) } else { BinOp::Add }, red.start, t)
                    })
                } else {
                    let parts = if end { g.red_acc[r].next.clone() } else { g.red_acc[r].phis.clone() };
                    let x = if g.folds_masks(red) { g.whole_mask(red.op, parts[0]) } else { sum_parts(g, red.op, parts) };
                    if carries_its_start(g.f, g.n, p, red) { x } else { g.emit(|e| e.bin(bin_of(red.op), red.start, x)) }
                }
            }
            Header::Rec(next) => {
                let x = if end { *g.vec(next).last().unwrap() } else { g.rec_phi[&v] };
                let l = g.f.ty(x).lanes();
                g.ins(Inst::Extract(x, l as u8 - 1))
            }
        });
    }
    out
}

fn carries_its_start(f: &Function, n: &Nest, p: &Plan, r: &Red) -> bool {
    matches!(r.op, RedOp::SMin | RedOp::SMax | RedOp::UMin | RedOp::UMax) && (n.loops.loops[p.l].parent.is_none() || f.as_iconst(r.start).is_some())
}

fn sum_parts(g: &mut Gen, op: RedOp, mut parts: Parts) -> Value {
    while parts.len() > 1 {
        parts = parts.chunks(2).map(|c| if c.len() == 2 { g.ins(Inst::Bin(bin_of(op), c[0], c[1])) } else { c[0] }).collect();
    }
    g.ins(Inst::Reduce(op, parts[0]))
}
