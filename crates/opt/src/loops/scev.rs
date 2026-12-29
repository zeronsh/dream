use super::edit::{Emit, wrap};
use super::known::Callees;
use super::poly::*;
use dream_base::{BitSet, FxHashMap, FxHashSet, IndexVec};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::claims::{Asked, Claims};
use dream_ir::*;
use std::cell::RefCell;
use std::rc::Rc;

#[derive(Clone, Debug)]
pub struct LoopShape {
    pub header: Block,
    pub pre: Block,
    pub latch: Block,
    pub exits: Vec<(Block, Block)>,
    pub innermost: bool,
}

pub struct Nest {
    pub cfg: Rc<Cfg>,
    pub loops: Rc<Loops>,
    pub shape: IndexVec<LoopId, Option<LoopShape>>,
    pub home: IndexVec<Value, Block>,
    pub facts: Vec<(Block, Value)>,
    pub valid: Vec<(Block, Value, Value, u32)>,
    held: Held,
    pub cold: BitSet,
    claims: Asked,
    pub assumes: bool,
    pub callees: Rc<Callees>,
    trips: RefCell<FxHashMap<(LoopId, Block), Option<Trip>>>,
    entry: RefCell<FxHashMap<LoopId, Rc<Vec<Fact>>>>,
}

#[derive(Default)]
struct Held {
    by_count: FxHashMap<Value, Vec<u32>>,
    by_sum: FxHashMap<(Value, i64), Vec<u32>>,
    by_root: FxHashMap<Value, Vec<u32>>,
    by_place: FxHashMap<Fac, Vec<u32>>,
    made_counts: Vec<u32>,
    made_places: Vec<u32>,
    turning_counts: Vec<u32>,
    turning_places: Vec<u32>,
}

enum Root {
    Plain(FacKind, i64),
    Turning(FacKind, i64),
    Made,
}

impl Held {
    fn of(f: &Function, loops: &Loops, valid: &[(Block, Value, Value, u32)]) -> Held {
        let mut held = Held::default();
        for (at, &(_, ptr, count, _)) in valid.iter().enumerate() {
            let at = at as u32;
            held.by_count.entry(count).or_default().push(at);
            let root = root_of(f, loops, count);
            if let Root::Plain(FacKind::Val(v), more) | Root::Turning(FacKind::Val(v), more) = root {
                held.by_sum.entry((v, more)).or_default().push(at);
                held.by_root.entry(v).or_default().push(at);
            }
            match root {
                Root::Plain(FacKind::Val(_), _) => {}
                _ if f.as_iconst(count).is_some() => {}
                Root::Turning(..) => held.turning_counts.push(at),
                _ => held.made_counts.push(at),
            }
            let root = root_of(f, loops, ptr);
            if let Root::Plain(k, _) | Root::Turning(k, _) = root {
                held.by_place.entry(Fac::new(k)).or_default().push(at);
            }
            match root {
                Root::Plain(..) => {}
                Root::Turning(..) => held.turning_places.push(at),
                Root::Made => held.made_places.push(at),
            }
        }
        held
    }
}

fn root_of(f: &Function, loops: &Loops, mut v: Value) -> Root {
    const LINKS: usize = 32;
    let mut more = 0i64;
    for _ in 0..LINKS {
        match f.values[v].def {
            Def::Param(b, _) if loops.of[b].some().is_some_and(|l| loops.loops[l].header == b) => return Root::Turning(FacKind::Val(v), more),
            Def::Param(..) => return Root::Plain(FacKind::Val(v), more),
            Def::Inst(i, 0) => match f.insts[i].op {
                Inst::Load(..) | Inst::Call(..) => return Root::Plain(FacKind::Val(v), more),
                Inst::SlotAddr(s, _) => return Root::Plain(FacKind::Slot(s), more),
                Inst::GlobalAddr(g, _) => return Root::Plain(FacKind::Global(g), more),
                Inst::Addr { base, .. } if f.ty(base).is_ptr() => v = base,
                Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::SAdd | CkOp::UAdd, a, b) if f.ty(v) == Type::I64 && f.as_iconst(b).is_some() => {
                    more = more.wrapping_add(f.as_iconst(b).unwrap());
                    v = a;
                }
                _ => return Root::Made,
            },
            Def::Inst(..) => return Root::Plain(FacKind::Val(v), more),
        }
    }
    Root::Made
}

impl Nest {
    pub fn compute(f: &Function) -> Nest {
        let cfg = Rc::new(Cfg::compute(f));
        let loops = Rc::new(Loops::compute(f, &cfg));
        Nest::with(f, cfg, loops, Rc::default())
    }
    pub fn with(f: &Function, cfg: Rc<Cfg>, loops: Rc<Loops>, callees: Rc<Callees>) -> Nest {
        let mut home = IndexVec::from_elem(Block::NONE, f.values.len());
        let mut facts = vec![];
        let mut valid = vec![];
        let mut assumes = false;
        for &b in &cfg.rpo {
            for &p in &f.blocks[b].params {
                home[p] = b;
            }
            for &i in &f.blocks[b].insts {
                let n = &f.insts[i];
                for r in n.results() {
                    home[r] = b;
                }
                if let Inst::Assume(c) | Inst::Check(c, _) = n.op {
                    facts.push((b, c));
                }
                assumes |= matches!(n.op, Inst::Assume(_));
                if let Inst::Valid(p, count, size) = n.op {
                    valid.push((b, p, count, size));
                }
            }
        }
        let mut shape = IndexVec::new();
        for (id, l) in loops.loops.iter_enumerated() {
            shape.push(Self::shape_of(f, &cfg, &loops, id, l.header));
        }
        for l in loops.loops.iter() {
            if l.parent.is_some()
                && let Some(s) = &mut shape[l.parent]
            {
                s.innermost = false;
            }
        }
        for &b in cfg.rpo.iter().filter(|b| loops.of[**b].is_some() && cfg.closes_a_loop_with_several_entries(**b)) {
            let mut l = loops.of[b];
            while l.is_some() {
                shape[l] = None;
                l = loops.loops[l].parent;
            }
        }
        let cold = cold_blocks(f, &cfg);
        let held = Held::of(f, &loops, &valid);
        Nest { cfg, loops, shape, home, facts, valid, held, cold, claims: Asked::default(), assumes, callees, trips: RefCell::default(), entry: RefCell::default() }
    }
    pub fn size(&self, f: &Function, l: LoopId) -> usize {
        self.claims(f).size(f, &self.loops.loops[l].blocks)
    }
    pub fn is_larger(&self, f: &Function, l: LoopId, most: usize) -> bool {
        self.claims.leave_more_than(most, f, &self.loops.loops[l].blocks)
    }
    pub fn claims(&self, f: &Function) -> &Claims {
        self.claims.about(f)
    }
    pub fn valid_with<'a>(&self, counts: impl Iterator<Item = &'a Value>) -> Vec<(Block, Value, Value, u32)> {
        let mut at: Vec<u32> = counts.filter_map(|v| self.held.by_count.get(v)).flatten().copied().collect();
        at.sort_unstable();
        at.dedup();
        at.into_iter().map(|k| self.valid[k as usize]).collect()
    }
    fn size_of_count(&self, v: Value, at: Block) -> Option<u32> {
        self.largest(self.held.by_count.get(&v)?, at)
    }
    fn size_of_sum(&self, v: Value, more: i64, at: Block) -> Option<u32> {
        self.largest(self.held.by_sum.get(&(v, more))?, at)
    }
    fn largest(&self, among: &[u32], at: Block) -> Option<u32> {
        among.iter().map(|&k| &self.valid[k as usize]).filter(|x| self.cfg.dominates(x.0, at)).map(|x| x.3).max()
    }
    fn shape_of(f: &Function, cfg: &Cfg, loops: &Loops, id: LoopId, header: Block) -> Option<LoopShape> {
        let ps = &cfg.preds[header];
        if ps.len() != 2 {
            return None;
        }
        let (pre, latch) = if loops.contains(id, ps[0]) { (ps[1], ps[0]) } else { (ps[0], ps[1]) };
        if loops.contains(id, pre) || !loops.contains(id, latch) || !matches!(f.blocks[pre].term, Term::Jump(_)) {
            return None;
        }
        let mut exits = vec![];
        for &b in &loops.loops[id].blocks {
            f.successors(b, |t| {
                if !loops.contains(id, t.block) {
                    exits.push((b, t.block));
                }
            });
        }
        if exits.iter().any(|(_, e)| cfg.preds[*e].iter().any(|p| !loops.contains(id, *p))) {
            return None;
        }
        Some(LoopShape { header, pre, latch, exits, innermost: true })
    }
    pub fn facts_moved(&mut self) {
        self.entry.get_mut().clear();
    }
    pub fn defined_in(&self, l: LoopId, v: Value) -> bool {
        match self.home.get(v) {
            Some(&b) if b.is_some() => self.loops.contains(l, b),
            _ => false,
        }
    }
    pub fn invariant(&self, l: LoopId, p: &Poly) -> bool {
        p.all_factors(|x| match x.kind() {
            FacKind::Iter(i) => i != l && !self.within(i, l),
            _ => x.value().is_none_or(|v| !self.defined_in(l, v)),
        })
    }
    pub fn within(&self, mut inner: LoopId, outer: LoopId) -> bool {
        while inner.is_some() {
            if inner == outer {
                return true;
            }
            inner = self.loops.loops[inner].parent;
        }
        false
    }
}

pub fn cold_blocks(f: &Function, cfg: &Cfg) -> BitSet {
    let mut cold = BitSet::new(f.blocks.len());
    for &b in &cfg.rpo {
        let dead_end = matches!(f.blocks[b].term, Term::Trap(_) | Term::Unreachable);
        let d = cfg.idom[b];
        let inherited = d != b && cold.contains(d.0 as usize);
        let unlikely = cfg.preds[b].len() == 1
            && match f.blocks[cfg.preds[b][0]].term {
                Term::Br { then, els, hint, .. } => then.block == b && hint == Hint::Unlikely || els.block == b && hint == Hint::Likely,
                _ => false,
            };
        if f.attrs.cold || f.blocks[b].cold || dead_end || inherited || unlikely {
            cold.insert(b.0 as usize);
        }
    }
    for &b in cfg.rpo.iter().rev() {
        let (mut any, mut all) = (false, true);
        f.successors(b, |t| {
            any = true;
            all &= cold.contains(t.block.0 as usize);
        });
        if any && all && b != Function::ENTRY {
            cold.insert(b.0 as usize);
        }
    }
    cold
}

pub fn edge_args<'f>(f: &'f Function, from: Block, to: Block) -> &'f [Value] {
    let mut l = dream_base::List::EMPTY;
    f.successors(from, |t| {
        if t.block == to {
            l = t.args;
        }
    });
    &f.vals[l]
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Fact {
    pub cc: Cc,
    pub a: Value,
    pub b: Value,
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Trip {
    pub num: Poly,
    pub den: u64,
    pub clamp: Option<(Cc, Poly, Poly)>,
    pub known: Option<u64>,
}

type Range = (i128, i128);
const MOST_FACTS: usize = 64;

pub fn full(ty: Type, signed: bool) -> Range {
    let b = ty.scalar_bits();
    if signed && b > 1 { (-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1) } else { (0, (1i128 << b) - 1) }
}

pub struct Scev<'a> {
    pub f: &'a Function,
    pub n: &'a Nest,
    memo: FxHashMap<Value, Poly>,
    log: Vec<Value>,
    depth: u32,
    pending: u32,
    exact: FxHashMap<(Value, bool), bool>,
    ranges: FxHashMap<(Value, bool), Range>,
    reasons: FxHashMap<(LoopId, bool, bool), Rc<Reasons>>,
    known_at: FxHashMap<Block, Rc<Vec<Fact>>>,
    open: u32,
    only: Option<LoopId>,
    deeper: bool,
    splitting: bool,
    merging: u32,
    halving: bool,
    pub small: Option<Small>,
    turns: Option<(LoopId, i128)>,
}

struct Reasons {
    edges: Vec<(Poly, Poly, bool)>,
    spans: Vec<(Poly, i64, Poly, bool)>,
}

pub struct Small {
    pub among: Rc<FxHashSet<Value>>,
    pub limit: i128,
    pub used: Vec<Value>,
}

impl<'a> Scev<'a> {
    pub fn new(f: &'a Function, n: &'a Nest) -> Scev<'a> {
        Scev { f, n, memo: FxHashMap::default(), log: vec![], depth: 0, pending: 0, exact: FxHashMap::default(), ranges: FxHashMap::default(), reasons: FxHashMap::default(), known_at: FxHashMap::default(), open: 0, only: None, deeper: false, splitting: false, merging: 0, halving: false, small: None, turns: None }
    }
    pub fn assume_turns(&mut self, l: LoopId, most: Option<u64>) {
        self.turns = most.map(|k| (l, k as i128 - 1));
        self.exact.clear();
        self.ranges.clear();
        self.reasons.clear();
    }
    pub fn focus(&mut self, l: LoopId) {
        self.memo.clear();
        self.log.clear();
        self.assume_turns(l, None);
        self.only = Some(l);
        self.deeper = false;
    }
    pub fn focus_nest(&mut self, l: LoopId) {
        self.focus(l);
        self.deeper = true;
    }
    fn recurs(&self, l: LoopId) -> bool {
        self.only.is_none_or(|o| o == l || self.deeper && self.n.within(l, o))
    }
    fn atom(v: Value) -> Poly {
        Poly::atom(FacKind::Val(v))
    }
    fn symbol(&self, v: Value) -> bool {
        self.small.as_ref().is_some_and(|x| x.among.contains(&v))
    }
    pub fn poly(&mut self, v: Value) -> Poly {
        if let Some(p) = self.memo.get(&v) {
            return *p;
        }
        if self.depth > 64 || self.symbol(v) {
            return Self::atom(v);
        }
        self.depth += 1;
        let r = match self.f.values[v].def {
            Def::Param(b, k) => self.param(v, b, k),
            Def::Inst(i, 0) => self.inst(self.f.insts[i].op),
            _ => None,
        };
        self.depth -= 1;
        let r = r.map(|p| p.wrapped(self.f.ty(v).scalar_bits())).unwrap_or(Self::atom(v));
        self.memo.insert(v, r);
        self.log.push(v);
        r
    }
    fn param(&mut self, v: Value, b: Block, k: u32) -> Option<Poly> {
        if self.f.ty(v).is_float() || self.f.ty(v).is_vector() {
            return None;
        }
        let l = self.n.loops.of.get(b).copied()?.some()?;
        let s = self.n.shape[l].as_ref()?;
        if s.header != b || !self.recurs(l) {
            return None;
        }
        let start = edge_args(self.f, s.pre, b)[k as usize];
        let next = edge_args(self.f, s.latch, b)[k as usize];
        let mark = self.log.len();
        self.memo.insert(v, Self::atom(v));
        self.pending += 1;
        let np = self.poly(next);
        self.pending -= 1;
        for x in self.log.drain(mark..) {
            self.memo.remove(&x);
        }
        self.memo.remove(&v);
        let d = np.sub(&Self::atom(v))?;
        if !self.n.invariant(l, &d) {
            return None;
        }
        let it = Poly::atom(FacKind::Iter(l)).mul(&d)?;
        self.poly(start).add(&it)
    }
    fn inst(&mut self, op: Inst) -> Option<Poly> {
        match op {
            Inst::Iconst(ty, c) if !ty.is_ptr() => Some(Poly::konst(c)),
            Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::SAdd | CkOp::UAdd, a, b) if !self.f.ty(a).is_vector() => {
                let (a, b) = (self.poly(a), self.poly(b));
                a.add(&b)
            }
            Inst::Bin(BinOp::Sub, a, b) | Inst::Ck(CkOp::SSub | CkOp::USub, a, b) if !self.f.ty(a).is_vector() => {
                let (a, b) = (self.poly(a), self.poly(b));
                a.sub(&b)
            }
            Inst::Bin(BinOp::Mul, a, b) | Inst::Ck(CkOp::SMul | CkOp::UMul, a, b) if !self.f.ty(a).is_vector() => {
                let (a, b) = (self.poly(a), self.poly(b));
                a.mul(&b)
            }
            Inst::Bin(BinOp::Shl, a, b) if !self.f.ty(a).is_vector() => {
                let k = self.f.as_iconst(b)? & (self.f.ty(a).scalar_bits() as i64 - 1);
                Some(self.poly(a).scale(1i64 << k))
            }
            Inst::Un(UnOp::Neg, a) if !self.f.ty(a).is_vector() => Some(self.poly(a).scale(-1)),
            Inst::Addr { base, index, scale, disp } => {
                let b = self.poly(base);
                let b = if index.is_some() {
                    let at = self.poly(index);
                    let whose = |p: &Poly| !p.all_factors(|x| !x.is_ptr(self.f));
                    if whose(&at) && !whose(&b) {
                        return None;
                    }
                    b.add_scaled(&at, scale as i64)?
                } else {
                    b
                };
                Some(b.plus(disp as i64))
            }
            Inst::SlotAddr(s, d) => Some(Poly::atom(FacKind::Slot(s)).plus(d as i64)),
            Inst::GlobalAddr(g, d) => Some(Poly::atom(FacKind::Global(g)).plus(d as i64)),
            Inst::Cast(CastOp::PtrToInt, _, a) => Some(self.ext(a, false)),
            Inst::Cast(CastOp::IntToPtr, Type::PTR, a) => {
                let p = self.poly(a);
                p.all_factors(|x| !x.is_ptr(self.f)).then_some(p)
            }
            Inst::Cast(CastOp::Trunc, ty, a) if ty != Type::B1 && !ty.is_vector() => Some(self.poly(a)),
            Inst::Cast(CastOp::Zext, ty, a) if ty == Type::I64 => Some(self.ext(a, false)),
            Inst::Cast(CastOp::Sext, ty, a) if ty == Type::I64 => Some(self.ext(a, true)),
            _ => None,
        }
    }
    pub fn ext(&mut self, v: Value, signed: bool) -> Poly {
        let ty = self.f.ty(v);
        if ty.scalar_bits() == 64 {
            return self.poly(v);
        }
        let opaque = Poly::atom(if signed { FacKind::Sext(v) } else { FacKind::Zext(v) });
        if ty == Type::B1 || self.depth > 64 {
            return opaque;
        }
        self.depth += 1;
        let r = self.ext_inner(v, signed, ty);
        self.depth -= 1;
        r.unwrap_or(opaque)
    }
    fn ext_inner(&mut self, v: Value, signed: bool, ty: Type) -> Option<Poly> {
        match self.f.values[v].def {
            Def::Param(b, k) => {
                let l = self.n.loops.of.get(b).copied()?.some()?;
                let s = self.n.shape[l].as_ref()?;
                if s.header != b || !self.recurs(l) {
                    return None;
                }
                let start = edge_args(self.f, s.pre, b)[k as usize];
                let (rest, d) = self.poly(v).split_iter(l)?;
                let d = d.as_const()?;
                if !self.n.invariant(l, &rest) || !self.is_exact(v, signed) {
                    return None;
                }
                self.ext(start, signed).add_scaled(&Poly::atom(FacKind::Iter(l)), d)
            }
            Def::Inst(i, _) => match self.f.insts[i].op {
                Inst::Iconst(_, c) => Some(Poly::konst(if signed { c } else { zext(ty, c) as i64 })),
                Inst::Cast(CastOp::Zext, _, a) => Some(self.ext(a, false)),
                Inst::Cast(CastOp::Sext, _, a) if signed => Some(self.ext(a, true)),
                op @ (Inst::Ck(_, a, b) | Inst::Bin(BinOp::Add | BinOp::Sub, a, b)) => {
                    let (w, ck) = match op {
                        Inst::Ck(o, ..) => (o.wrapping(), signed == matches!(o, CkOp::SAdd | CkOp::SSub | CkOp::SMul)),
                        Inst::Bin(o, ..) => (o, false),
                        _ => return None,
                    };
                    let all = full(ty, signed);
                    let (r, t) = (self.range(a, signed), self.range(b, signed));
                    let fits = match w {
                        BinOp::Add => r.0 + t.0 >= all.0 && r.1 + t.1 <= all.1,
                        BinOp::Sub => r.0 - t.1 >= all.0 && r.1 - t.0 <= all.1,
                        _ => false,
                    };
                    if !ck && !fits {
                        let c = self.f.as_iconst(b)?;
                        let c = if w == BinOp::Add { c } else { c.wrapping_neg() } as i128;
                        if signed || w == BinOp::Mul || r.0 + c < all.0 || r.1 + c > all.1 {
                            return None;
                        }
                        return Some(self.ext(a, signed).plus(c as i64));
                    }
                    let (x, y) = (self.ext(a, signed), self.ext(b, signed));
                    match w {
                        BinOp::Add => x.add(&y),
                        BinOp::Sub => x.sub(&y),
                        _ => x.mul(&y),
                    }
                }
                _ => None,
            },
        }
    }
    pub fn range(&mut self, v: Value, signed: bool) -> Range {
        let ty = self.f.ty(v);
        if ty == Type::B1 && signed {
            let (lo, hi) = self.range(v, false);
            return (-hi, -lo);
        }
        let all = full(ty, signed);
        if let Some(r) = self.ranges.get(&(v, signed)) {
            return *r;
        }
        if self.symbol(v)
            && let Some(x) = &mut self.small
        {
            if !x.used.contains(&v) {
                x.used.push(v);
            }
            return (0, x.limit - 1);
        }
        if self.depth > 24 {
            return all;
        }
        self.depth += 1;
        let r = self.range_inner(v, signed, ty).unwrap_or(all);
        self.depth -= 1;
        let mut r = (r.0.max(all.0), r.1.min(all.1));
        if let Some(most) = self.most_in_memory(v).filter(|_| ty == Type::I64) {
            r = (r.0.max(0), r.1.min(most));
        }
        if self.pending == 0 {
            self.ranges.insert((v, signed), r);
        }
        r
    }
    fn most_in_memory(&self, v: Value) -> Option<i128> {
        let pre = self.n.shape[self.only?].as_ref()?.pre;
        self.n.size_of_count(v, pre).filter(|size| *size > 0).map(|size| i64::MAX as i128 / size as i128)
    }
    fn range_inner(&mut self, v: Value, signed: bool, ty: Type) -> Option<Range> {
        let all = full(ty, signed);
        let nonneg = |hi: i128| if signed && hi > all.1 { None } else { Some((0, hi)) };
        match self.f.values[v].def {
            Def::Param(b, k) => {
                let of = self.n.loops.of.get(b).copied()?;
                if ty.is_int() && of.some().is_none_or(|l| self.n.loops.loops[l].header != b) {
                    return self.merged(b, k, signed);
                }
                let l = of.some()?;
                let s = self.n.shape[l].clone()?;
                if s.header != b {
                    return None;
                }
                let start = edge_args(self.f, s.pre, b)[k as usize];
                if let Some((few, most)) = self.turns
                    && few == l
                    && let Some(d) = self.step(v, l)
                {
                    let (r, far) = (self.range(start, signed), d as i128 * most);
                    let r = (r.0 + far.min(0), r.1 + far.max(0));
                    if r.0 >= all.0 && r.1 <= all.1 {
                        return Some(r);
                    }
                }
                if !self.is_exact(v, signed) {
                    return None;
                }
                let d = self.step(v, l)?;
                let r = self.range(start, signed);
                let mut out = if d >= 0 { (r.0, all.1) } else { (all.0, r.1) };
                if let Some((cc, on_next, n)) = self.latch_bound(l, v)
                    && self.f.ty(n) == ty
                    && let compared_signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge)
                    && let nr = self.range(n, compared_signed)
                    && let largest = full(ty, true).1
                    && let stays_positive = (!compared_signed || r.1.max(nr.1) + d as i128 <= largest)
                    && (signed == compared_signed || d > 0 && r.0 >= 0 && nr.0 >= 0 && nr.1 <= largest && stays_positive)
                {
                    let slack = if on_next { 0 } else { d as i128 };
                    match cc {
                        Cc::Ult | Cc::Slt if d > 0 => out.1 = out.1.min(r.1.max(nr.1 - 1 + slack)),
                        Cc::Ule | Cc::Sle if d > 0 => out.1 = out.1.min(r.1.max(nr.1 + slack)),
                        Cc::Ugt | Cc::Sgt if d < 0 => out.0 = out.0.max(r.0.min(nr.0 + 1 + slack)),
                        Cc::Uge | Cc::Sge if d < 0 => out.0 = out.0.max(r.0.min(nr.0 + slack)),
                        _ => {}
                    }
                }
                Some(out)
            }
            Def::Inst(i, 0) => match self.f.insts[i].op {
                Inst::Iconst(_, c) => {
                    let c = if signed { c as i128 } else { zext(ty, c) as i128 };
                    Some((c, c))
                }
                Inst::Cast(CastOp::Zext, _, a) => {
                    let r = self.range(a, false);
                    Some(r)
                }
                Inst::Cast(CastOp::Sext, _, a) => {
                    let r = self.range(a, true);
                    (signed || r.0 >= 0).then_some(r)
                }
                Inst::Bin(BinOp::And, a, b) => {
                    let (x, y) = (self.range(a, false), self.range(b, false));
                    let rounded = self.f.as_iconst(b).filter(|k| (k.wrapping_neg() as u64).is_power_of_two()).map_or(x.1, |k| x.1 & (k as u64 as i128));
                    nonneg(rounded.min(y.1))
                }
                Inst::Bin(BinOp::Or | BinOp::Xor, a, b) => {
                    let (x, y) = (self.range(a, signed), self.range(b, signed));
                    let top = x.1.max(y.1);
                    (x.0 >= 0 && y.0 >= 0).then(|| (0, (1i128 << (128 - top.leading_zeros())) - 1))
                }
                Inst::Select(_, a, b) => {
                    let (x, y) = (self.range(a, signed), self.range(b, signed));
                    Some((x.0.min(y.0), x.1.max(y.1)))
                }
                Inst::Bin(BinOp::Mul, a, b) | Inst::Ck(CkOp::SMul | CkOp::UMul, a, b) => {
                    let (x, y) = (self.range(a, signed), self.range(b, signed));
                    let ck = matches!(self.f.insts[i].op, Inst::Ck(o, ..) if signed == (o == CkOp::SMul));
                    let all_products = [x.0.checked_mul(y.0)?, x.0.checked_mul(y.1)?, x.1.checked_mul(y.0)?, x.1.checked_mul(y.1)?];
                    let r = (*all_products.iter().min().unwrap(), *all_products.iter().max().unwrap());
                    (ck || r.0 >= all.0 && r.1 <= all.1).then_some(r)
                }
                Inst::Bin(BinOp::Shl, a, b) => {
                    let k = self.f.as_iconst(b)? & (ty.scalar_bits() as i64 - 1);
                    let x = self.range(a, signed);
                    let r = (x.0.checked_mul(1 << k)?, x.1.checked_mul(1 << k)?);
                    (r.0 >= all.0 && r.1 <= all.1).then_some(r)
                }
                Inst::Bin(BinOp::AShr, a, b) if signed => {
                    let k = self.f.as_iconst(b)? & (ty.scalar_bits() as i64 - 1);
                    let x = self.range(a, true);
                    Some((x.0 >> k, x.1 >> k))
                }
                Inst::Bin(BinOp::UMax, a, b) if !signed => {
                    let (x, y) = (self.range(a, false), self.range(b, false));
                    Some((x.0.max(y.0), x.1.max(y.1)))
                }
                Inst::Bin(BinOp::LShr, a, b) => {
                    let k = self.f.as_iconst(b)? & (ty.scalar_bits() as i64 - 1);
                    let x = self.range(a, false);
                    nonneg(x.1 >> k)
                }
                Inst::Bin(BinOp::UDiv, a, b) => {
                    let (x, y) = (self.range(a, false), self.range(b, false));
                    nonneg(x.1 / y.0.max(1))
                }
                Inst::Bin(BinOp::URem, a, b) => {
                    let (x, y) = (self.range(a, false), self.range(b, false));
                    nonneg(x.1.min((y.1 - 1).max(0)))
                }
                Inst::Bin(BinOp::UMin, a, b) => {
                    let (x, y) = (self.range(a, false), self.range(b, false));
                    nonneg(x.1.min(y.1))
                }
                Inst::Bin(BinOp::SMin, a, b) if signed => {
                    let (x, y) = (self.range(a, true), self.range(b, true));
                    Some((x.0.min(y.0), x.1.min(y.1)))
                }
                Inst::Bin(BinOp::SMax, a, b) if signed => {
                    let (x, y) = (self.range(a, true), self.range(b, true));
                    Some((x.0.max(y.0), x.1.max(y.1)))
                }
                Inst::Bin(BinOp::Add | BinOp::Sub, a, b) | Inst::Ck(CkOp::SAdd | CkOp::SSub | CkOp::UAdd | CkOp::USub, a, b) => {
                    let (x, y) = (self.range(a, signed), self.range(b, signed));
                    let (add, ck) = match self.f.insts[i].op {
                        Inst::Ck(o, ..) => (o.wrapping() == BinOp::Add, signed == matches!(o, CkOp::SAdd | CkOp::SSub)),
                        Inst::Bin(o, ..) => (o == BinOp::Add, false),
                        _ => return None,
                    };
                    let r = if add { (x.0 + y.0, x.1 + y.1) } else { (x.0 - y.1, x.1 - y.0) };
                    if !ck
                        && !signed
                        && let Some(c) = self.f.as_iconst(b).filter(|c| *c < 0)
                    {
                        let c = if add { c as i128 } else { -(c as i128) };
                        let r = (x.0 + c, x.1 + c);
                        return (r.0 >= all.0 && r.1 <= all.1).then_some(r);
                    }
                    (ck || r.0 >= all.0 && r.1 <= all.1).then_some(r)
                }
                Inst::Un(UnOp::Popcnt | UnOp::Clz | UnOp::Ctz, _) => nonneg(ty.scalar_bits() as i128),
                Inst::Un(UnOp::Abs, a) => {
                    let x = self.range(a, true);
                    nonneg(x.1.max(-x.0)).map(|r| (if x.0 > 0 { x.0 } else { 0 }, r.1))
                }
                _ => None,
            },
            _ => None,
        }
    }
    pub fn latch_bound(&mut self, l: LoopId, p: Value) -> Option<(Cc, bool, Value)> {
        let s = self.n.shape[l].as_ref()?;
        let Def::Param(b, k) = self.f.values[p].def else { return None };
        if b != s.header {
            return None;
        }
        let next = edge_args(self.f, s.latch, b)[k as usize];
        let Term::Br { cond, then, .. } = self.f.blocks[s.latch].term else { return None };
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let cc = if then.block == s.header { cc } else { cc.negate() };
        for (cc, x, y) in [(cc, x, y), (cc.swap(), y, x)] {
            if (x == next || x == p) && !self.n.defined_in(l, y) {
                return Some((cc, x == next, y));
            }
        }
        None
    }
    fn stays_beyond(&self, s: &LoopShape, next: Value, falls: bool) -> Option<Option<Value>> {
        let Term::Br { cond, then, els, .. } = self.f.blocks[s.latch].term else { return None };
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let cc = if then.block == s.header { cc } else { cc.negate() };
        let (low, high) = match cc {
            Cc::Ult => (x, y),
            Cc::Ugt => (y, x),
            _ => return None,
        };
        let other = if falls && high == next {
            low
        } else if !falls && low == next {
            high
        } else {
            return None;
        };
        let turned = edge_args(self.f, s.latch, s.header).iter().position(|v| *v == other);
        (then.block != els.block).then(|| turned.map(|k| edge_args(self.f, s.pre, s.header)[k]))
    }
    fn step(&mut self, p: Value, l: LoopId) -> Option<i64> {
        let Def::Param(b, k) = self.f.values[p].def else { return None };
        let next = edge_args(self.f, self.n.shape[l].as_ref()?.latch, b)[k as usize];
        match self.f.def_inst(next) {
            Some(Inst::Bin(BinOp::Add, a, c) | Inst::Ck(CkOp::SAdd | CkOp::UAdd, a, c)) if a == p && self.f.as_iconst(c).is_some() => return self.f.as_iconst(c),
            Some(Inst::Bin(BinOp::Sub, a, c) | Inst::Ck(CkOp::SSub | CkOp::USub, a, c)) if a == p && self.f.as_iconst(c).is_some() => return self.f.as_iconst(c).map(i64::wrapping_neg),
            _ => {}
        }
        let (rest, d) = self.poly(p).split_iter(l)?;
        d.as_const().filter(|_| self.n.invariant(l, &rest))
    }
    pub fn most_turns_in_a_slot(&mut self, l: LoopId) -> Option<u64> {
        self.turns_in_slots(l, |_, _, _| true)
    }
    pub fn turns_that_end_with_a_slot(&mut self, l: LoopId) -> Option<u64> {
        self.turns_in_slots(l, |n, b, i| is_always_reached(n, l, b, i))
    }
    fn turns_in_slots(&mut self, l: LoopId, counts: impl Fn(&Self, Block, usize) -> bool) -> Option<u64> {
        let (f, n) = (self.f, self.n);
        let shape = n.shape[l].as_ref()?;
        let always = n.loops.loops[l].blocks.iter().filter(|b| n.loops.of[**b] == l && n.cfg.dominates(**b, shape.latch));
        always
            .flat_map(|b| f.blocks[*b].insts.iter().enumerate().map(move |(at, i)| (*b, at, *i)))
            .filter_map(|(b, at, i)| {
                let (ty, p, m) = match f.insts[i].op {
                    Inst::Load(ty, p, _, m) => (ty, p, m),
                    Inst::Store(v, p, _, m) => (f.ty(v), p, m),
                    _ => return None,
                };
                let (start, step) = self.poly(p).wrapped(f.pointer().scalar_bits()).split_iter(l).filter(|_| !m.has(Mem::AHEAD))?;
                let step = step.as_const().filter(|d| *d != 0 && n.invariant(l, &start))?.unsigned_abs();
                let mut objects = start.terms().iter().filter(|t| t.a.is_ptr(f) || t.b.is_ptr(f));
                let object = objects.next().filter(|t| t.k == 1 && t.b == Fac::ONE)?;
                let FacKind::Slot(slot) = object.a.kind() else { return None };
                if objects.next().is_some() || !counts(self, b, at) {
                    return None;
                }
                let size = f.slots[slot].size as u64;
                Some(size.checked_sub(ty.bytes() as u64)? / step + 1)
            })
            .min()
    }
    pub fn most_turns(&mut self, l: LoopId, from: Block, wanted: u64) -> Option<u64> {
        let s = self.n.shape[l].clone()?;
        if !self.n.cfg.dominates(from, s.latch) || self.n.loops.of[from] != l {
            return None;
        }
        let Term::Br { cond, then, els, .. } = self.f.blocks[from].term else { return None };
        let stay = self.n.loops.contains(l, then.block);
        if stay == self.n.loops.contains(l, els.block) {
            return None;
        }
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let cc = match if stay { cc } else { cc.negate() } {
            Cc::Ne if self.f.as_iconst(y) == Some(0) => Cc::Ugt,
            cc => cc,
        };
        let (cc, x, y) = if matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge) { (cc.swap(), y, x) } else { (cc, x, y) };
        let (signed, equal) = match cc {
            Cc::Ult => (false, 0),
            Cc::Ule => (false, 1),
            Cc::Slt => (true, 0),
            Cc::Sle => (true, 1),
            _ => return None,
        };
        if !self.f.ty(x).is_int() || self.f.ty(x).is_vector() {
            return None;
        }
        let (first, next) = (edge_args(self.f, s.pre, s.header), edge_args(self.f, s.latch, s.header));
        let params = &self.f.blocks[s.header].params;
        let place = |v: Value| match params.iter().position(|p| *p == v) {
            Some(k) => Some((k, false)),
            None => next.iter().position(|n| *n == v).map(|k| (k, true)),
        };
        let mut follow = |v: Value| -> Option<(Value, i128, Option<bool>)> {
            let p = self.poly(v);
            if self.n.invariant(l, &p) {
                return Some((v, 0, None));
            }
            let (k, is_next) = place(v)?;
            let step = self.step(params[k], l)?;
            (self.is_exact(params[k], signed)).then_some((first[k], step as i128, Some(is_next)))
        };
        let ((low, up, a), (high, down, b)) = (follow(x)?, follow(y)?);
        let is_next = match (a, b) {
            (Some(a), Some(b)) if a != b => return None,
            (Some(a), _) | (_, Some(a)) => a,
            _ => return None,
        };
        let closer = up - down;
        if closer <= 0 || is_next && from != s.latch {
            return None;
        }
        let (low, top) = (self.range(low, signed).0, self.range(high, signed).1);
        let mut passes = ((top - low + equal).max(0) + closer - 1) / closer;
        let last = wanted as i128 - !is_next as i128;
        if passes > last {
            passes = last;
            let high = self.ext(high, signed);
            let limit = |passes: i128| i64::try_from(low + passes * closer - equal).ok().filter(|l| *l >= 0).map(Poly::konst);
            let holds = |s: &mut Self, passes: i128| limit(passes).is_some_and(|l2| s.prove(l, if signed { Cc::Sle } else { Cc::Ule }, &high, &l2));
            if !holds(self, passes) {
                return None;
            }
            let mut fewer = 0;
            while passes - fewer > 1 {
                let half = fewer + (passes - fewer) / 2;
                if holds(self, half) {
                    passes = half;
                } else {
                    fewer = half;
                }
            }
        }
        u64::try_from(if is_next { passes.max(1) } else { passes + 1 }).ok()
    }
    pub fn is_exact(&mut self, p: Value, signed: bool) -> bool {
        if let Some(&r) = self.exact.get(&(p, signed)) {
            return r;
        }
        self.exact.insert((p, signed), false);
        self.open += 1;
        let r = self.exact_inner(p, signed).unwrap_or(false);
        self.open -= 1;
        if self.pending > 0 {
            self.exact.remove(&(p, signed));
        } else {
            self.exact.insert((p, signed), r);
        }
        r
    }
    fn exact_inner(&mut self, p: Value, signed: bool) -> Option<bool> {
        let Def::Param(b, k) = self.f.values[p].def else { return None };
        let l = self.n.loops.of[b];
        let s = self.n.shape[l].clone()?;
        let ty = self.f.ty(p);
        let d = self.step(p, l)? as i128;
        if d == 0 {
            return Some(true);
        }
        let next = edge_args(self.f, s.latch, b)[k as usize];
        let start = edge_args(self.f, s.pre, b)[k as usize];
        match self.f.def_inst(next) {
            Some(Inst::Ck(op, a, c)) if a == p && signed == matches!(op, CkOp::SAdd | CkOp::SSub) && self.f.as_iconst(c).is_some_and(|c| if signed { c as i128 != full(ty, true).0 } else { c >= 0 }) => return Some(true),
            Some(Inst::Ck(CkOp::SAdd, a, c)) if a == p && !signed && self.f.as_iconst(c).is_some_and(|c| c >= 0) => return Some(self.range(start, true).0 >= 0),
            _ => {}
        }
        if d == -1
            && !signed
            && let Some(below) = self.stays_beyond(&s, next, true)
        {
            let (first, below) = (self.ext(start, false), below.map_or(Poly::konst(0), |v| self.ext(v, false)));
            if self.range(start, false).0 > 0 || self.prove(l, Cc::Ne, &first, &Poly::konst(0)) || self.prove(l, Cc::Ult, &below, &first) {
                return Some(true);
            }
        }
        let all = full(ty, signed);
        if d == 1
            && !signed
            && let Some(above) = self.stays_beyond(&s, next, false)
        {
            let first = self.ext(start, false);
            if self.range(start, false).1 < all.1 || above.is_some_and(|v| {
                let above = self.ext(v, false);
                self.prove(l, Cc::Ult, &first, &above)
            }) {
                return Some(true);
            }
        }
        let (cc, on_next, n) = self.latch_bound(l, p)?;
        let start_r = self.range(start, signed);
        let nr = self.range(n, signed);
        let csigned = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        if cc == Cc::Ne {
            if d.unsigned_abs() != 1 {
                return Some(false);
            }
            let (np, sp) = (self.ext(n, signed), self.ext(start, signed));
            let sp = if on_next { sp } else { sp.plus(-d as i64) };
            let toward = match (signed, d > 0) {
                (true, true) => Cc::Sle,
                (false, true) => Cc::Ule,
                (true, false) => Cc::Sge,
                (false, false) => Cc::Uge,
            };
            return Some(self.prove(l, toward, &sp, &np) && self.prove(l, Cc::Ne, &sp, &np));
        }
        if csigned != signed {
            if d < 0 || self.range(start, true).0 < 0 {
                return None;
            }
            if !signed {
                return Some(self.is_exact(p, true));
            }
            let least = if cc == Cc::Ule && !on_next { d } else { d - 1 };
            if nr.0 < 0 || nr.1 > all.1 - least || !self.is_exact(p, false) {
                return None;
            }
            let (np, sp) = (self.ext(n, false), self.ext(start, false));
            return Some(!on_next || start_r.1 <= all.1 - d || self.prove(l, Cc::Ult, &sp, &np));
        }
        let within = |lim: i128, r: Range| if d > 0 { r.1 <= lim } else { r.0 >= lim };
        let last = if d > 0 { all.1 - d } else { all.0 - d };
        let bound: Range = match cc {
            Cc::Ult | Cc::Slt if d > 0 => (nr.0, nr.1 - 1),
            Cc::Ule | Cc::Sle if d > 0 => nr,
            Cc::Ugt | Cc::Sgt if d < 0 => (nr.0 + 1, nr.1),
            Cc::Uge | Cc::Sge if d < 0 => nr,
            _ => return None,
        };
        if !within(last, bound) {
            return None;
        }
        if !on_next || within(last, start_r) {
            return Some(true);
        }
        let (np, sp) = (self.ext(n, signed), self.ext(start, signed));
        Some(self.prove(l, cc, &sp, &np))
    }

    pub fn entry_facts(&mut self, l: LoopId) -> Rc<Vec<Fact>> {
        if let Some(r) = self.n.entry.borrow().get(&l) {
            return r.clone();
        }
        let mut out = vec![];
        if let Some(s) = &self.n.shape[l] {
            self.facts_at(s.pre, &mut out);
        }
        let r = Rc::new(out);
        self.n.entry.borrow_mut().insert(l, r.clone());
        r
    }
    pub fn known_where_starts(&self, b: Block) -> Vec<Fact> {
        let mut out = vec![];
        self.facts_with(b, false, &mut out);
        out
    }
    pub fn facts_at(&self, at: Block, out: &mut Vec<Fact>) {
        self.facts_with(at, true, out);
    }
    fn facts_with(&self, at: Block, own: bool, out: &mut Vec<Fact>) {
        let cfg = &self.n.cfg;
        let mut x = at;
        for _ in 0..48 {
            let d = cfg.idom[x];
            if cfg.preds[x].len() == 1 && d != x {
                if let Term::Br { cond, then, els, .. } = self.f.blocks[d].term
                    && then.block != els.block
                {
                    self.learn(cond, then.block == x, out, 0);
                }
            }
            if d == x {
                break;
            }
            x = d;
        }
        for &(b, c) in self.n.facts.iter().rev().take(256) {
            if cfg.dominates(b, at) && (own || b != at) {
                self.learn(c, true, out, 0);
            }
        }
    }
    pub fn learn(&self, c: Value, truth: bool, out: &mut Vec<Fact>, depth: u32) {
        if out.len() >= MOST_FACTS || depth > 6 {
            return;
        }
        match self.f.def_inst(c) {
            Some(Inst::Cmp(cc, a, b)) if !self.f.ty(a).is_vector() => out.push(Fact { cc: if truth { cc } else { cc.negate() }, a, b }),
            Some(Inst::Bin(BinOp::And, a, b)) if truth => {
                self.learn(a, true, out, depth + 1);
                self.learn(b, true, out, depth + 1);
            }
            Some(Inst::Bin(BinOp::Or, a, b)) if !truth => {
                self.learn(a, false, out, depth + 1);
                self.learn(b, false, out, depth + 1);
            }
            Some(Inst::Un(UnOp::Not, a)) => self.learn(a, !truth, out, depth + 1),
            Some(Inst::Bin(BinOp::Xor, a, b)) if self.f.as_iconst(b) == Some(1) => self.learn(a, !truth, out, depth + 1),
            _ => {}
        }
    }
    fn factor_range(&mut self, x: Fac, signed: bool) -> Option<Range> {
        Some(match x.kind() {
            FacKind::One => (1, 1),
            FacKind::Val(v) if self.f.ty(v).scalar_bits() == 64 => self.range(v, signed),
            FacKind::Zext(v) => self.range(v, false),
            FacKind::Sext(v) => self.range(v, true),
            _ => return None,
        })
    }
    fn factor_met(&mut self, x: Fac, signed: bool, facts: &[Fact]) -> Option<Range> {
        let mut r = self.factor_range(x, signed)?;
        if let FacKind::Val(v) = x.kind() {
            for y in facts.iter().filter(|y| y.a == v && matches!(y.cc, Cc::Ult | Cc::Ule)) {
                let top = self.range(y.b, false).1;
                if top <= i64::MAX as i128 {
                    r = (r.0.max(0), r.1.min(top));
                }
            }
        }
        Some(r)
    }
    pub fn poly_range(&mut self, p: &Poly, signed: bool) -> Range {
        if let Some(c) = p.as_const() {
            let c = if signed { c as i128 } else { c as u64 as i128 };
            return (c, c);
        }
        let all = full(Type::I64, signed);
        self.poly_bounds(p, signed, &[]).filter(|r| r.0 >= all.0 && r.1 <= all.1).unwrap_or(all)
    }
    pub fn never_meet(&mut self, a: (&Poly, u64), b: (&Poly, u64), moves: u64) -> bool {
        const FAR: i128 = 1 << 30;
        let Some(d) = b.0.sub(a.0).map(|d| d.wrapped(self.f.pointer().scalar_bits())) else { return false };
        let Some((least, most)) = self.bounds_of_turns(&d) else { return false };
        let (least, most) = (least - moves as i128, most + moves as i128);
        least >= a.1 as i128 && most + b.1 as i128 <= FAR || most <= -(b.1 as i128) && least - a.1 as i128 >= -FAR
    }
    fn bounds_of_turns(&mut self, p: &Poly) -> Option<Range> {
        const MANY: u64 = 1 << 20;
        let mut r = (p.c as i128, p.c as i128);
        for m in p.terms() {
            let mut each = [(0, 0); 2];
            for (x, r) in [m.a, m.b].into_iter().zip(&mut each) {
                *r = match x.kind() {
                    FacKind::Iter(l) => {
                        let exits = self.n.shape[l].as_ref()?.exits.clone();
                        (0, exits.iter().filter_map(|e| self.most_turns(l, e.0, MANY)).min()? as i128 - 1)
                    }
                    FacKind::Val(v) if self.f.ty(v).is_ptr() => return None,
                    _ => self.factor_range(x, true)?,
                };
            }
            let [x, y] = each;
            let k = m.k as i128;
            let mut ends = [0; 4];
            for (e, (x, y)) in ends.iter_mut().zip([(x.0, y.0), (x.0, y.1), (x.1, y.0), (x.1, y.1)]) {
                *e = x.checked_mul(y)?.checked_mul(k)?;
            }
            r = (r.0.checked_add(*ends.iter().min()?)?, r.1.checked_add(*ends.iter().max()?)?);
        }
        Some(r)
    }
    fn poly_bounds(&mut self, p: &Poly, signed: bool, facts: &[Fact]) -> Option<Range> {
        let mut r = (p.c as i128, p.c as i128);
        for m in p.terms() {
            let (x, y) = (self.factor_met(m.a, signed, facts)?, self.factor_met(m.b, signed, facts)?);
            let ends = [x.0.checked_mul(y.0)?, x.0.checked_mul(y.1)?, x.1.checked_mul(y.0)?, x.1.checked_mul(y.1)?];
            let k = m.k as i128;
            let (u, w) = (ends.iter().min()?.checked_mul(k)?, ends.iter().max()?.checked_mul(k)?);
            r = (r.0.checked_add(u.min(w))?, r.1.checked_add(u.max(w))?);
        }
        Some(r)
    }
    fn around(&self, x: &Fact, signed: bool) -> Option<(Value, i64, i64)> {
        let ty = self.f.ty(x.a);
        let (v, c) = match self.f.def_inst(x.a) {
            Some(Inst::Bin(BinOp::Add, v, c)) if self.f.as_iconst(c).is_some() => (v, self.f.as_iconst(c)?),
            _ => (x.a, 0),
        };
        let (most, least) = (zext(ty, -1), 1u64 << (ty.scalar_bits() - 1));
        let limit = zext(ty, self.f.as_iconst(x.b)?);
        let below = |end: u64| (limit != end).then(|| zext(ty, limit.wrapping_sub(1) as i64));
        let above = |end: u64| (limit != end).then(|| zext(ty, limit.wrapping_add(1) as i64));
        let (first, last) = match x.cc {
            Cc::Eq => (limit, limit),
            Cc::Ne => return None,
            Cc::Ule => (0, limit),
            Cc::Ult => (0, below(0)?),
            Cc::Uge => (limit, most),
            Cc::Ugt => (above(most)?, most),
            Cc::Sle => (least, limit),
            Cc::Slt => (least, below(least)?),
            Cc::Sge => (limit, least - 1),
            Cc::Sgt => (above(least - 1)?, least - 1),
        };
        let place = |k: u64| {
            let k = zext(ty, (k as i64).wrapping_sub(c)) as i64;
            let unused = 64 - ty.scalar_bits();
            if signed { k << unused >> unused } else { k }
        };
        let (low, high) = (place(first), place(last));
        let ordered = if signed { low <= high } else { low as u64 <= high as u64 };
        ordered.then_some((v, low, high))
    }
    fn merged(&mut self, b: Block, k: u32, signed: bool) -> Option<Range> {
        const WAYS: usize = 16;
        const DEEP: u32 = 2;
        let n = self.n;
        let preds = &n.cfg.preds[b];
        if self.merging >= DEEP || preds.is_empty() || preds.len() > WAYS {
            return None;
        }
        let mut out: Option<Range> = None;
        for &p in preds {
            let mut facts = vec![];
            match self.f.blocks[p].term {
                Term::Jump(_) => {}
                Term::Br { cond, then, els, .. } if then.block != els.block => self.learn(cond, then.block == b, &mut facts, 0),
                _ => return None,
            }
            let arg = edge_args(self.f, p, b)[k as usize];
            self.merging += 1;
            let mut r = self.range(arg, signed);
            self.merging -= 1;
            if self.f.as_iconst(arg).is_none() {
                let known = self.known_at(p);
                let room = MOST_FACTS.saturating_sub(facts.len());
                for x in facts.iter().chain(known.iter().take(room)) {
                    if self.speaks_of(x, arg)
                        && let Some((v, low, high)) = self.around(x, signed)
                        && v == arg
                    {
                        let (low, high) = if signed { (low as i128, high as i128) } else { (low as u64 as i128, high as u64 as i128) };
                        r = (r.0.max(low), r.1.min(high));
                    }
                }
            }
            out = Some(out.map_or(r, |o| (o.0.min(r.0), o.1.max(r.1))));
        }
        out.filter(|r| r.0 <= r.1)
    }
    pub fn known_at(&mut self, b: Block) -> Rc<Vec<Fact>> {
        if let Some(k) = self.known_at.get(&b) {
            return k.clone();
        }
        let mut out = vec![];
        self.facts_at(b, &mut out);
        let k = Rc::new(out);
        self.known_at.insert(b, k.clone());
        k
    }
    fn speaks_of(&self, x: &Fact, v: Value) -> bool {
        x.a == v || matches!(self.f.def_inst(x.a), Some(Inst::Bin(BinOp::Add, y, _)) if y == v)
    }
    fn reasons(&mut self, l: LoopId, signed: bool) -> Rc<Reasons> {
        if let Some(r) = self.reasons.get(&(l, signed, self.splitting)) {
            return r.clone();
        }
        let settled = self.pending == 0 && self.open == 0;
        let facts = self.entry_facts(l);
        let (mut edges, mut spans) = (vec![], vec![]);
        let n = self.n;
        if let Some(shape) = &n.shape[l] {
            let turning = if self.only.is_none() || self.deeper { &n.held.turning_counts[..] } else { &[] };
            let made = n.held.made_counts.iter().chain(turning).map(|&k| n.valid[k as usize]);
            for (_, _, count, size) in made.filter(|v| n.cfg.dominates(v.0, shape.pre)) {
                let count = self.poly(count);
                edges.push((count, Poly::konst(i64::MAX / size as i64), false));
                edges.push((Poly::konst(0), count, false));
            }
        }
        for x in facts.iter() {
            let ty = self.f.ty(x.a);
            let wide = ty.scalar_bits() == 64;
            if !wide && !ty.is_int() || ty == Type::B1 {
                continue;
            }
            if let Some((v, low, high)) = self.around(x, signed).filter(|w| w.0 != x.a) {
                let p = if wide { self.poly(v) } else { self.ext(v, signed) };
                edges.push((Poly::konst(low), p, false));
                edges.push((p, Poly::konst(high), false));
            }
            let (p, q) = if wide { (self.poly(x.a), self.poly(x.b)) } else { (self.ext(x.a, signed), self.ext(x.b, signed)) };
            let mut compared = signed;
            let (p, q, s) = match x.cc {
                Cc::Eq => {
                    edges.push((q, p, false));
                    (p, q, false)
                }
                Cc::Ult | Cc::Slt => {
                    compared = x.cc == Cc::Slt;
                    (p, q, true)
                }
                Cc::Ule | Cc::Sle => {
                    compared = x.cc == Cc::Sle;
                    (p, q, false)
                }
                Cc::Ugt | Cc::Sgt => {
                    compared = x.cc == Cc::Sgt;
                    (q, p, true)
                }
                Cc::Uge | Cc::Sge => {
                    compared = x.cc == Cc::Sge;
                    (q, p, false)
                }
                Cc::Ne => {
                    for (p, q) in [(p, q), (q, p)] {
                        if self.poly_range(&p, signed).1 <= self.poly_range(&q, signed).0 {
                            edges.push((p, q, true));
                        }
                    }
                    continue;
                }
            };
            if compared != signed {
                if !wide && (self.range(x.a, true).0 < 0 || self.range(x.b, true).0 < 0) {
                    continue;
                }
                let top = self.poly_range(&q, compared);
                let low = self.poly_range(&p, compared);
                let ok = if signed { top.1 <= i64::MAX as i128 } else { low.0 >= 0 };
                if !ok {
                    continue;
                }
            }
            if !signed
                && !self.splitting
                && q.terms().iter().any(|t| t.k < 0)
                && let Some((neg, pos)) = signs(&q)
            {
                self.splitting = true;
                let exact = self.prove(l, Cc::Ule, &neg, &pos);
                self.splitting = false;
                if exact {
                    match p.as_const() {
                        Some(c) if c >= 0 => spans.push((neg, c, pos, s)),
                        _ => edges.extend(p.add(&neg).into_iter().flat_map(|sum| [(sum, pos, s), (neg, sum, false)])),
                    }
                }
            }
            edges.push((p, q, s));
        }
        let r = Rc::new(Reasons { edges, spans });
        if settled {
            self.reasons.insert((l, signed, self.splitting), r.clone());
        }
        r
    }
    fn a_step_below(&mut self, l: LoopId, a: &Poly, b: &Poly, signed: bool) -> bool {
        let step = b.beyond(a).filter(|d| *d > 0);
        step.is_some_and(|d| self.prove(l, if signed { Cc::Sle } else { Cc::Ule }, &Poly::konst(d), b))
    }
    pub fn prove(&mut self, l: LoopId, cc: Cc, a: &Poly, b: &Poly) -> bool {
        if let (Some(x), Some(y)) = (a.as_const(), b.as_const()) {
            return cc.holds(x, y);
        }
        match cc {
            Cc::Eq => return a == b,
            Cc::Ne => {
                if let Some(d) = a.beyond(b) {
                    return d != 0;
                }
                let apart = a.sub(b);
                let facts = self.entry_facts(l);
                let direct = facts.iter().any(|x| {
                    if x.cc != Cc::Ne || self.f.ty(x.a).scalar_bits() != 64 {
                        return false;
                    }
                    let (p, q) = (self.poly(x.a), self.poly(x.b));
                    p == *a && q == *b || p == *b && q == *a || apart.is_some() && (p.sub(&q) == apart || q.sub(&p) == apart)
                });
                return direct
                    || self.prove(l, Cc::Ult, a, b)
                    || self.prove(l, Cc::Ugt, a, b)
                    || self.prove(l, Cc::Slt, a, b)
                    || self.prove(l, Cc::Sgt, a, b);
            }
            Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge => return self.prove(l, cc.swap(), b, a),
            _ => {}
        }
        let signed = matches!(cc, Cc::Slt | Cc::Sle);
        let strict = matches!(cc, Cc::Slt | Cc::Ult);
        if a == b {
            return !strict;
        }
        let ra = self.poly_range(a, signed);
        let rb = self.poly_range(b, signed);
        if ra.1 < rb.0 || !strict && ra.1 <= rb.0 {
            return true;
        }
        if self.a_step_below(l, a, b, signed) {
            return true;
        }
        if !signed && a.as_const() == Some(!strict as i64) && self.never_none(l, b) {
            return true;
        }
        if strict
            && let Some(d) = b.sub(a)
            && self.never_none(l, &d)
            && self.prove(l, if signed { Cc::Sle } else { Cc::Ule }, a, b)
        {
            return true;
        }
        if let Some(c) = a.as_const().filter(|c| *c >= 0)
            && b.c < 0
            && let Some(more) = c.checked_sub(b.c)
            && self.prove(l, cc, &Poly::konst(more), &b.plus(b.c.wrapping_neg()))
        {
            return true;
        }
        let reasons = self.reasons(l, signed);
        let Reasons { edges, spans } = &*reasons;
        let mut seen: Vec<(Poly, bool)> = vec![(*a, false)];
        let mut at = 0;
        let pre = self.n.shape[l].as_ref().map(|s| s.pre);
        let (n, zero) = (self.n, Poly::konst(0));
        let size_of = |p: &Poly| p.single().and_then(|v| n.size_of_sum(v, p.c, pre?));
        let none_below = |p: &Poly| p.as_const().is_some_and(|c| if signed { c <= 0 } else { c == 0 });
        while at < seen.len() && seen.len() < 40 {
            let (x, s) = seen[at];
            at += 1;
            if x == *b && (s || !strict) {
                return true;
            }
            let rx = self.poly_range(&x, signed);
            if at > 1 && (rx.1 < rb.0 || rx.1 <= rb.0 && (s || !strict) || a.as_const().is_none() && self.a_step_below(l, &x, b, signed)) {
                return true;
            }
            let mut next: Vec<(Poly, bool)> = vec![];
            if let Some(size) = size_of(&x) {
                next.push((Poly::konst(i64::MAX / size as i64), s));
            }
            if none_below(&x) {
                let s = s || x != zero;
                let froms = edges.iter().flat_map(|e| [Some(e.0), e.2.then(|| e.0.plus(1))]).flatten();
                let ends = [*b, b.plus(b.c.wrapping_neg())].into_iter().chain(froms).chain(spans.iter().map(|e| e.0));
                next.extend(ends.filter(|p| size_of(p).is_some()).map(|p| (p, s)));
            }
            for (p, q, es) in edges {
                if *p == x {
                    next.push((*q, s || *es));
                } else if *es && x.beyond(p) == Some(1) {
                    next.push((*q, s));
                } else if let (Some(pc), Some(xc)) = (p.as_const(), x.as_const()) {
                    if (if signed { Cc::Sle } else { Cc::Ule }).holds(xc, pc) {
                        next.push((*q, s || *es || xc != pc));
                    }
                }
            }
            for (from, reach, to, es) in spans {
                if let Some(d) = x.beyond(from)
                    && d >= 0
                    && d <= *reach + *es as i64
                {
                    next.push((*to, s || d < *reach || *es && d == *reach));
                }
            }
            if let [m] = x.terms()
                && x.c == 0
                && m.k == 1
                && m.b == Fac::ONE
                && let FacKind::Val(v) = m.a.kind()
                && !self.f.ty(v).is_ptr()
                && self.f.ty(v).scalar_bits() == 64
            {
                match self.f.def_inst(v) {
                    Some(Inst::Bin(BinOp::UMin, p, q)) if !signed => {
                        next.push((self.poly(p), s));
                        next.push((self.poly(q), s));
                    }
                    Some(Inst::Bin(BinOp::SMin, p, q)) if signed => {
                        next.push((self.poly(p), s));
                        next.push((self.poly(q), s));
                    }
                    Some(Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::URem | BinOp::And | BinOp::USubSat, p, _)) if !signed => next.push((self.poly(p), s)),
                    _ => {}
                }
            }
            if !signed
                && !self.halving
                && x.terms().iter().any(|t| t.k < 0)
                && let Some((neg, pos)) = signs(&x)
            {
                self.halving = true;
                if self.prove(l, Cc::Ule, &neg, &pos) {
                    next.push((pos, s));
                }
                self.halving = false;
            }
            for y in next {
                if !seen.iter().any(|z| z.0 == y.0 && (z.1 || !y.1)) {
                    seen.push(y);
                }
            }
        }
        let (least, most) = if signed { (BinOp::SMin, BinOp::SMax) } else { (BinOp::UMin, BinOp::UMax) };
        if let Some((p, q)) = self.operands(b, least) {
            return self.prove(l, cc, a, &p) && self.prove(l, cc, a, &q);
        }
        if let Some((p, q)) = self.operands(a, most) {
            return self.prove(l, cc, &p, b) && self.prove(l, cc, &q, b);
        }
        !strict && b.c == -1 && self.prove(l, if signed { Cc::Slt } else { Cc::Ult }, a, &b.plus(1))
    }
    fn operands(&mut self, x: &Poly, op: BinOp) -> Option<(Poly, Poly)> {
        let [m] = x.terms() else { return None };
        let FacKind::Val(v) = m.a.kind() else { return None };
        match self.f.def_inst(v) {
            Some(Inst::Bin(o, p, q)) if o == op && x.c == 0 && m.k == 1 && m.b == Fac::ONE && self.f.ty(v) == Type::I64 => Some((self.poly(p), self.poly(q))),
            _ => None,
        }
    }

    pub fn mapped(&mut self, l: LoopId, lo: &Poly, hi: &Poly, run: Option<(u64, &Trip)>, bytes: u32) -> Option<Value> {
        let (n, Some(shape)) = (self.n, &self.n.shape[l]) else { return None };
        let mut near = n.held.made_places.clone();
        if self.only.is_none() || self.deeper {
            near.extend(&n.held.turning_places);
        }
        for x in lo.terms().iter().flat_map(|t| [t.a, t.b]) {
            near.extend(n.held.by_place.get(&x).into_iter().flatten());
        }
        near.sort_unstable();
        near.dedup();
        let hit = near.iter().map(|&k| &n.valid[k as usize]).find(|&&(b, ptr, count, size)| {
            if !n.cfg.dominates(b, shape.pre) {
                return false;
            }
            let start = self.poly(ptr);
            let (Some(lo), Some(hi)) = (lo.sub(&start), hi.sub(&start)) else { return false };
            let stride = run.map_or(0, |r| r.0);
            let unit = lo.terms().iter().chain(hi.terms()).map(|t| t.k.unsigned_abs()).fold(gcd(size as u64, stride), gcd) as i64;
            let within = |c: i64| c.rem_euclid(unit);
            if unit <= 0 || within(lo.c) != within(hi.c) {
                return false;
            }
            let place = |p: &Poly| divide(&p.plus(-within(p.c)), unit);
            let units = (within(lo.c) + bytes as i64 + unit - 1) / unit;
            let (first, last) = (place(&lo), place(&hi));
            let end = self.poly(count).scale(size as i64 / unit);
            let fits = |s: &mut Self, p: &Poly| s.below(l, p, &end);
            if !fits(self, &last.plus(units)) || !fits(self, &first) && !(self.starts_low(l, &first, units) && self.apart(l, &first, &last)) {
                return false;
            }
            let Some((_, trip)) = run else { return true };
            let apart = stride / unit as u64;
            let short = match trip.known {
                Some(k) => k as u128 * apart as u128 <= 1 << 62,
                None => apart <= 1 || apart < 1 << 16 && trip.den == 1 && trip.clamp.is_none() && fits(self, &trip.num),
            };
            short && (self.prove(l, Cc::Ule, &first.plus(units), &last.plus(units)) || units == 1 && (self.prove(l, Cc::Ult, &first, &last.plus(1)) || self.prove(l, Cc::Ule, &first, &last) && self.prove(l, Cc::Ult, &last, &end)) || self.apart(l, &first, &last))
        });
        hit.map(|v| v.1)
    }
    fn never_none(&mut self, l: LoopId, p: &Poly) -> bool {
        let none = p.scale(-1);
        self.entry_facts(l).iter().filter(|x| x.cc == Cc::Ne && self.f.ty(x.a).is_int()).any(|x| {
            let exact = [false, true].into_iter().any(|signed| {
                let (a, b) = (self.ext(x.a, signed), self.ext(x.b, signed));
                a.sub(&b).is_some_and(|d| d == *p || d == none)
            });
            exact || self.differs_below(p, self.f.ty(x.a).scalar_bits(), x.a, x.b)
        })
    }
    fn differs_below(&mut self, p: &Poly, bits: u32, a: Value, b: Value) -> bool {
        if bits == 64 {
            return false;
        }
        let Some(d) = self.poly(a).sub(&self.poly(b)) else { return false };
        self.cut(p, bits).is_some_and(|p| [1, -1].into_iter().any(|k| p.add_scaled(&d, k).is_some_and(|x| x.wrapped(bits).as_const() == Some(0))))
    }
    fn cut(&mut self, p: &Poly, bits: u32) -> Option<Poly> {
        let mut low = Poly::konst(p.c);
        for t in p.terms() {
            let [a, b] = [t.a, t.b].map(|x| match x.kind() {
                FacKind::One => Poly::konst(1),
                FacKind::Zext(v) | FacKind::Sext(v) if self.f.ty(v).scalar_bits() >= bits => self.poly(v),
                kind => Poly::atom(kind),
            });
            low = low.add_scaled(&a.mul(&b)?, t.k)?;
        }
        Some(low)
    }
    fn starts_low(&mut self, l: LoopId, first: &Poly, units: i64) -> bool {
        self.met_range(l, first).is_some_and(|r| r.0 >= 0 && r.1 <= i64::MAX as i128 - units as i128)
    }
    fn apart(&mut self, l: LoopId, first: &Poly, last: &Poly) -> bool {
        let Some((neg, pos)) = last.sub(first).as_ref().and_then(signs) else { return false };
        self.starts_low(l, &neg, 0) && self.prove(l, Cc::Sle, &neg, &pos)
    }
    fn met_range(&mut self, l: LoopId, p: &Poly) -> Option<Range> {
        let facts = self.entry_facts(l);
        self.poly_bounds(p, true, &facts)
    }
    fn below(&mut self, l: LoopId, a: &Poly, end: &Poly) -> bool {
        self.prove(l, Cc::Ule, a, end) || (self.poly_range(a, true).0 >= 0 || self.prove(l, Cc::Sle, &Poly::konst(0), a)) && self.prove(l, Cc::Sle, a, end)
    }

    pub fn resumption(&mut self, l: LoopId) -> Option<(usize, Cc, Value)> {
        let s = self.n.shape[l].clone()?;
        (0..self.f.blocks[s.header].params.len()).find_map(|k| {
            let p = self.f.blocks[s.header].params[k];
            let (cc, on_next, n) = self.latch_bound(l, p)?;
            let start = edge_args(self.f, s.pre, s.header)[k];
            if !on_next || self.f.ty(p) != Type::I64 {
                return None;
            }
            let (a, b) = (self.poly(start), self.poly(n));
            self.prove(l, cc, &a, &b).then_some((k, cc, n))
        })
    }
    pub fn exit_trip(&mut self, l: LoopId, from: Block) -> Option<Trip> {
        if self.only != Some(l) || self.deeper || self.small.is_some() {
            return self.find_trip(l, from);
        }
        if let Some(t) = self.n.trips.borrow().get(&(l, from)) {
            return *t;
        }
        let t = self.find_trip(l, from);
        self.n.trips.borrow_mut().insert((l, from), t);
        t
    }
    fn find_trip(&mut self, l: LoopId, from: Block) -> Option<Trip> {
        let s = self.n.shape[l].clone()?;
        if !self.n.cfg.dominates(from, s.latch) || self.n.loops.of[from] != l {
            return None;
        }
        let Term::Br { cond, then, .. } = self.f.blocks[from].term else { return None };
        let stay = self.n.loops.contains(l, then.block);
        self.cond_trip(l, cond, stay)
    }
    pub fn cond_trip(&mut self, l: LoopId, cond: Value, stay: bool) -> Option<Trip> {
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let cc = if stay { cc } else { cc.negate() };
        self.cmp_trip(l, cc, x, y, false)
    }
    pub fn cond_limit(&mut self, l: LoopId, cond: Value, stay: bool) -> Option<Trip> {
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let cc = if stay { cc } else { cc.negate() };
        self.cmp_trip(l, cc, x, y, true)
    }
    fn cmp_trip(&mut self, l: LoopId, cc: Cc, x: Value, y: Value, may_be_all: bool) -> Option<Trip> {
        let ty = self.f.ty(x);
        if ty == Type::B1 || !(ty.is_int() || ty.is_ptr()) || ty.is_vector() {
            return None;
        }
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let (px, py) = (self.ext(x, signed), self.ext(y, signed));
        let (mut cc, mut t, mut n) = (cc, px, py);
        let (xi, yi) = (self.n.invariant(l, &px), self.n.invariant(l, &py));
        if xi && !yi {
            (cc, t, n) = (cc.swap(), py, px);
        } else if !yi {
            return None;
        } else if xi {
            return None;
        }
        let recurring = if xi { y } else { x };
        let (t0, d) = t.split_iter(l)?;
        if !self.n.invariant(l, &t0) {
            return None;
        }
        let d = d.as_const()?;
        if d == 0 || d == i64::MIN {
            return None;
        }
        let (nowrap, prior) = self.is_checked_step(recurring, signed);
        self.trip_from(l, cc, t0, d, n, nowrap, prior, may_be_all)
    }
    pub fn is_checked_step(&mut self, v: Value, signed: bool) -> (bool, bool) {
        match self.f.values[v].def {
            Def::Param(..) => (self.f.ty(v).is_int() && self.is_exact(v, signed), false),
            Def::Inst(..) => match self.f.def_inst(v) {
                Some(Inst::Ck(op, a, c)) => {
                    let Some(c) = self.f.as_iconst(c) else { return (false, false) };
                    let least = full(self.f.ty(a), true).0;
                    let by = match op {
                        CkOp::SAdd | CkOp::SSub if signed && c as i128 != least => Some(if op == CkOp::SAdd { c } else { -c }),
                        CkOp::UAdd | CkOp::USub if !signed && c >= 0 => Some(if op == CkOp::UAdd { c } else { -c }),
                        CkOp::SMul if signed => None,
                        CkOp::UMul if !signed && c >= 0 => None,
                        _ => return (false, false),
                    };
                    let Def::Param(b, _) = self.f.values[a].def else { return (false, false) };
                    let step = self.step(a, self.n.loops.of[b]);
                    let is_exact = self.is_exact(a, signed);
                    (is_exact, is_exact && by.is_some() && by == step)
                }
                _ => (false, false),
            },
        }
    }
    fn differs(&mut self, l: LoopId, p: &Poly, from: i64) -> bool {
        self.prove(l, Cc::Ne, &p.plus(p.c.wrapping_neg()), &Poly::konst(from.wrapping_sub(p.c)))
    }
    fn most(&mut self, l: LoopId, p: &Poly, signed: bool) -> i128 {
        let top = self.poly_range(p, signed).1;
        let half = i64::MAX as i128;
        let n = self.n;
        let Some(shape) = n.shape[l].as_ref().filter(|_| !signed && top > half) else { return top };
        let same = p.single().and_then(|v| n.held.by_root.get(&v));
        let turning = if self.only.is_none() || self.deeper { &n.held.turning_counts[..] } else { &[] };
        let mut near: Vec<u32> = n.held.made_counts.iter().chain(turning).chain(same.into_iter().flatten()).copied().collect();
        near.sort_unstable();
        near.dedup();
        for &(_, _, count, size) in near.iter().map(|&k| &n.valid[k as usize]).filter(|v| n.cfg.dominates(v.0, shape.pre)) {
            if let Some(more) = p.beyond(&self.poly(count)).filter(|d| *d >= 0) {
                return half / size as i128 + more as i128;
            }
        }
        top
    }
    #[allow(clippy::too_many_arguments)]
    fn trip_from(&mut self, l: LoopId, cc: Cc, t0: Poly, d: i64, n: Poly, nowrap: bool, prior_exact: bool, may_be_all: bool) -> Option<Trip> {
        let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
        let all = full(Type::I64, signed);
        let one = |known| Trip { num: Poly::konst(1), den: 1, clamp: None, known };
        let until = |diff: i64, d: i64| match (diff.checked_rem(d), diff.checked_div(d)) {
            (Some(0), Some(turns)) if (0..i64::MAX).contains(&turns) => Some(Trip { num: Poly::konst(turns + 1), ..one(Some(turns as u64 + 1)) }),
            _ => None,
        };
        if let (Some(a), Some(b)) = (t0.as_const(), n.as_const()) {
            let mut k = 0u64;
            let mut t = a;
            if cc == Cc::Ne {
                return until(b.wrapping_sub(a), d);
            }
            while k < 4 {
                k += 1;
                if !cc.holds(t, b) {
                    return Some(Trip { num: Poly::konst(k as i64), ..one(Some(k)) });
                }
                t = t.wrapping_add(d);
            }
        }
        let mut top = if d > 1 || d > 0 && matches!(cc, Cc::Ule | Cc::Sle) { self.most(l, &n, signed) } else { all.1 };
        let (cc, n) = match cc {
            Cc::Ule | Cc::Sle if d > 0 => {
                if top >= all.1 {
                    return None;
                }
                top += 1;
                (if signed { Cc::Slt } else { Cc::Ult }, n.plus(1))
            }
            Cc::Uge | Cc::Sge if d < 0 => {
                if self.poly_range(&n, signed).0 <= all.0 {
                    return None;
                }
                (if signed { Cc::Sgt } else { Cc::Ugt }, n.plus(-1))
            }
            _ => (cc, n),
        };
        let step = d.unsigned_abs();
        let num = match cc {
            Cc::Ne => {
                if let Some(t) = n.sub(&t0).and_then(|diff| until(diff.as_const()?, d)) {
                    return Some(t);
                }
                if step != 1 {
                    return None;
                }
                let num = n.sub(&t0)?.scale(d).plus(1);
                let prior = t0.plus(-d);
                if !self.prove(l, Cc::Ne, &prior, &n) {
                    return None;
                }
                let known = num.as_const().map(|c| c as u64);
                return Some(Trip { num, den: 1, clamp: None, known });
            }
            Cc::Ult | Cc::Slt if d > 0 => {
                if step > 1 && !nowrap && top > all.1 - (step as i128 - 1) {
                    return None;
                }
                n.sub(&t0)?
            }
            Cc::Ugt | Cc::Sgt if d < 0 => {
                if step > 1 && !nowrap && self.poly_range(&n, signed).0 < all.0 + (step as i128 - 1) {
                    return None;
                }
                t0.sub(&n)?
            }
            _ => return None,
        };
        if num.as_const().is_some_and(|c| (c as u64).checked_add(step).is_none()) {
            return None;
        }
        let prior = t0.plus(-d);
        let r = self.poly_range(&t0, signed);
        let back_ok = if d > 0 { r.0 - d as i128 >= all.0 } else { r.1 - d as i128 <= all.1 };
        let guarded = back_ok && self.prove(l, cc, &prior, &n);
        let tail = if d > 0 { top <= all.1 - (step as i128 - 1) } else { self.poly_range(&n, signed).0 >= all.0 + (step as i128 - 1) };
        let guarded = guarded || (step == 1 || prior_exact || tail) && self.prove(l, cc, &prior, &n);
        if guarded {
            let num = num.plus(step as i64);
            let known = num.as_const().and_then(|c| Some((c as u64).checked_sub(1)? / step + 1));
            return Some(Trip { num, den: step, clamp: None, known });
        }
        if step == 1 {
            let limit = self.poly_range(&n, signed);
            let most = if d > 0 { limit.1 - r.0 } else { r.1 - limit.0 };
            if !may_be_all && most >= u64::MAX as i128 {
                let (low, high) = if d > 0 { (&t0, &n) } else { (&n, &t0) };
                if !self.differs(l, high, all.1 as i64) && !self.differs(l, low, all.0 as i64) {
                    return None;
                }
            }
            if self.prove(l, cc, &t0, &n) {
                if num.as_const() == Some(-1) {
                    return None;
                }
                let known = num.as_const().map(|c| c as u64 + 1);
                return Some(Trip { num: num.plus(1), den: 1, clamp: None, known });
            }
        }
        Some(Trip { num, den: step, clamp: Some((cc, t0, n)), known: None })
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if a == 0 { b } else { gcd(b % a, a) }
}
fn divide(q: &Poly, k: i64) -> Poly {
    q.map_coefficients(|c| c / k)
}
fn signs(q: &Poly) -> Option<(Poly, Poly)> {
    if q.c == i64::MIN || q.terms().iter().any(|t| t.k == i64::MIN) {
        return None;
    }
    Some((q.map_coefficients(|c| (-c).max(0)), q.map_coefficients(|c| c.max(0))))
}


pub fn zext(ty: Type, c: i64) -> u64 {
    match ty.scalar_bits() {
        64 => c as u64,
        b => c as u64 & ((1u64 << b) - 1),
    }
}

pub fn emit_poly(e: &mut Emit, p: &Poly) -> Value {
    emit_terms(e, p, true)
}
fn emit_terms(e: &mut Emit, p: &Poly, as_address: bool) -> Value {
    let mut base = None;
    let mut acc: Option<Value> = None;
    let alone = as_address && p.terms().iter().filter(|m| m.a.is_ptr(e.f) || m.b.is_ptr(e.f)).count() == 1;
    for m in p.terms() {
        if alone && m.b == Fac::ONE && m.k == 1 && m.a.is_ptr(e.f) {
            base = Some(emit_fac(e, m.a));
            continue;
        }
        let mut x = emit_fac64(e, m.a);
        if m.b != Fac::ONE {
            let y = emit_fac64(e, m.b);
            x = e.bin(BinOp::Mul, x, y);
        }
        let neg = m.k < 0 && acc.is_some();
        let k = if neg { m.k.wrapping_neg() } else { m.k };
        if k != 1 {
            x = if k > 0 && (k as u64).is_power_of_two() { e.bini(BinOp::Shl, x, k.trailing_zeros() as i64) } else { e.bini(BinOp::Mul, x, k) };
        }
        acc = Some(match acc {
            None => x,
            Some(a) => e.bin(if neg { BinOp::Sub } else { BinOp::Add }, a, x),
        });
    }
    match base {
        None => match acc {
            None => e.iconst(Type::I64, p.c),
            Some(a) if p.c == 0 => a,
            Some(a) => e.bini(BinOp::Add, a, p.c),
        },
        Some(b) => {
            let (disp, acc) = match i32::try_from(p.c) {
                Ok(d) => (d, acc),
                Err(_) => {
                    let c = e.iconst(Type::I64, p.c);
                    (0, Some(match acc {
                        None => c,
                        Some(a) => e.bin(BinOp::Add, a, c),
                    }))
                }
            };
            match acc {
                None if disp == 0 => b,
                _ => e.ins(Inst::Addr { base: b, index: acc.unwrap_or(Value::NONE), scale: 1, disp }),
            }
        }
    }
}
pub fn emit_int(e: &mut Emit, p: &Poly) -> Value {
    let v = emit_terms(e, p, !e.f.attrs.narrow);
    e.cast(CastOp::PtrToInt, Type::I64, v)
}
pub fn emit_start(e: &mut Emit, p: &Poly, lo: i64, hi: i64) -> (Value, i64, i64) {
    if !e.f.attrs.narrow {
        return (emit_int(e, p), lo, hi);
    }
    let first = emit_int(e, &p.plus(lo));
    (e.bini(BinOp::And, first, u32::MAX as i64), 0, hi - lo)
}
pub fn emit_apart(e: &mut Emit, (alo, ahi): (Value, Value), (blo, bhi): (Value, Value)) -> Value {
    let x = e.cmp(Cc::Sle, ahi, blo);
    let y = e.cmp(Cc::Sle, bhi, alo);
    let apart = e.ins(Inst::Bin(BinOp::Or, x, y));
    if !e.f.attrs.narrow {
        return apart;
    }
    let lows = e.bin(BinOp::Or, alo, blo);
    let highs = e.bin(BinOp::Or, ahi, bhi);
    let all = e.bin(BinOp::Or, lows, highs);
    let end = e.iconst(Type::I64, 1 << 32);
    let addresses = e.cmp(Cc::Ult, all, end);
    e.and(apart, addresses)
}
pub fn emit_ptr(e: &mut Emit, p: &Poly) -> Value {
    let v = emit_poly(e, p);
    e.cast(CastOp::IntToPtr, e.f.pointer(), v)
}
fn emit_fac(e: &mut Emit, x: Fac) -> Value {
    match x.kind() {
        FacKind::Val(v) => v,
        FacKind::Zext(v) if e.f.ty(v).is_ptr() => e.cast(CastOp::PtrToInt, Type::I64, v),
        FacKind::Zext(v) => e.cast(CastOp::Zext, Type::I64, v),
        FacKind::Sext(v) => e.cast(CastOp::Sext, Type::I64, v),
        FacKind::Slot(s) => e.ins(Inst::SlotAddr(s, 0)),
        FacKind::Global(g) => e.ins(Inst::GlobalAddr(g, 0)),
        FacKind::One => e.iconst(Type::I64, 1),
        FacKind::Iter(_) => unreachable!("iteration numbers have no value outside their loop"),
    }
}
pub fn emit_fac64(e: &mut Emit, x: Fac) -> Value {
    let v = emit_fac(e, x);
    let ty = e.f.ty(v);
    if ty.is_ptr() {
        e.cast(CastOp::PtrToInt, Type::I64, v)
    } else if ty.scalar_bits() < 64 {
        e.cast(CastOp::Zext, Type::I64, v)
    } else {
        v
    }
}
pub fn emit_trip(e: &mut Emit, t: &Trip) -> Value {
    if let Some(k) = t.known {
        return e.iconst(Type::I64, k as i64);
    }
    let num = emit_int(e, &t.num);
    let ceil = |e: &mut Emit, num: Value| {
        if t.den == 1 {
            return num;
        }
        let m = e.bini(BinOp::Add, num, -1);
        let q = if t.den.is_power_of_two() { e.bini(BinOp::LShr, m, t.den.trailing_zeros() as i64) } else { e.bini(BinOp::UDiv, m, t.den as i64) };
        e.bini(BinOp::Add, q, 1)
    };
    match &t.clamp {
        None => ceil(e, num),
        Some((cc, a, b)) => {
            let (a, b) = (emit_int(e, a), emit_int(e, b));
            let c = e.cmp(*cc, a, b);
            let n = ceil(e, num);
            let zero = e.iconst(Type::I64, 0);
            let s = e.select(c, n, zero);
            e.bini(BinOp::Add, s, 1)
        }
    }
}
pub fn iconst_of(ty: Type, c: i64) -> Inst {
    Inst::Iconst(ty, wrap(ty, c))
}

fn is_always_reached(s: &Scev, l: LoopId, block: Block, at: usize) -> bool {
    let (f, n) = (s.f, s.n);
    let goes_on = |i: &InstId| match f.insts[*i].op {
        Inst::Load(.., m) | Inst::Store(.., m) => !m.has(Mem::VOLATILE),
        Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => true,
        op => op.is_pure() && !op.may_trap(),
    };
    let before = n.loops.loops[l].blocks.iter().filter(|b| !n.cfg.dominates(block, **b));
    let stays = |b: &Block| n.loops.of[*b] == l && matches!(f.blocks[*b].term, Term::Jump(_) | Term::Br { .. }) && f.blocks[*b].insts.iter().all(goes_on);
    before.clone().all(stays) && f.blocks[block].insts[..at].iter().all(goes_on) && n.shape[l].as_ref().is_some_and(|x| x.exits.iter().all(|e| n.cfg.dominates(block, e.0)))
}
