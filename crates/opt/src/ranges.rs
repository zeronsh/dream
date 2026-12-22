use crate::facts::{Fact, transfer};
use crate::fan::Fans;
use crate::fold;
use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use dream_base::{BitSet, FxHashMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

pub const RANGES: Pass = Pass { name: "ranges", run };
pub const RANGES_LATE: Pass = Pass { name: "ranges-late", run: |b| if has_facts(&b.f) { run(b) } else { Change::None } };

const MAX_PASSES: usize = 12;
const UP: bool = true;
const MAX_STEPS: u8 = 3;
const GIVE_UP: usize = 64;
const MAX_BOUNDS: usize = 4;
const DEPTH: u32 = 6;
const BUDGET: u32 = 48;

const FALLS: u8 = 1;
const RISES: u8 = 4;
const MIXED: u8 = 16;

fn has_facts(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Assume(_))))
}

fn run(body: &mut Body) -> Change {
    let f = &body.f;
    let (mut traps, mut compares) = (false, false);
    for bd in f.blocks.iter() {
        for &i in &bd.insts {
            traps |= matches!(f.insts[i].op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_));
            compares |= matches!(f.insts[i].op, Inst::Cmp(..));
        }
    }
    if !traps && !compares {
        return Change::None;
    }
    let cfg = body.cfg();
    let sequence = preorder(&cfg);
    let mut seq = vec![u32::MAX; body.f.blocks.len()];
    sequence.iter().enumerate().for_each(|(k, b)| seq[b.0 as usize] = k as u32);
    let backward = |b: Block, p: Block| seq[p.0 as usize] >= seq[b.0 as usize];
    let cyclic = sequence.iter().any(|b| cfg.preds[*b].iter().any(|p| backward(*b, *p)));
    if !traps && !cyclic || sequence.iter().any(|b| cfg.preds[*b].iter().any(|p| backward(*b, *p) && !cfg.dominates(*b, *p))) {
        return Change::None;
    }
    let loops = body.loops();
    let n = body.f.values.len();
    let nb = body.f.blocks.len();
    let mut home = vec![Function::ENTRY; if cyclic { n } else { 0 }];
    if cyclic {
        for &b in &sequence {
            for &i in &body.f.blocks[b].insts {
                body.f.insts[i].results().for_each(|v| home[v.0 as usize] = b);
            }
        }
    }
    let mut r = Ranges {
        fans: Fans::of(&body.f, &sequence),
        f: &mut body.f,
        cfg: &cfg,
        seq,
        home,
        at: vec![Fact::EMPTY; n],
        forward: vec![Fact::EMPTY; n],
        back: vec![Fact::EMPTY; n],
        header: vec![Fact::EMPTY; n],
        init: vec![Value::NONE; n],
        trend: vec![0; n],
        bounds: vec![],
        bound_heads: vec![NIL; if cyclic { nb } else { 0 }],
        reached: BitSet::new(nb),
        looped: BitSet::new(nb),
        region: BitSet::new(nb),
        undo: vec![],
        links: vec![],
        heads: vec![NIL; if cyclic || traps { n * 4 } else { 0 }],
        head_undo: vec![],
        budget: 0,
        settled: true,
        apply: true,
        pinned: false,
        repl: FxHashMap::default(),
        consts: FxHashMap::default(),
        front: vec![],
        uses: vec![],
        changed: false,
        cfg_changed: false,
        steps: Steps::default(),
        grown: vec![0; n],
    };
    r.parameters();
    r.sweep(&sequence, &loops);
    r.finish()
}

fn preorder(cfg: &Cfg) -> Vec<Block> {
    let children = cfg.dom_children();
    let mut out = Vec::with_capacity(cfg.rpo.len());
    let mut work = vec![Function::ENTRY];
    while let Some(b) = work.pop() {
        out.push(b);
        work.extend(children[b].iter().rev());
    }
    out
}

const NIL: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Link {
    other: Value,
    slack: i128,
    next: u32,
}

#[derive(Clone, Copy)]
struct Bound {
    next: u32,
    index: u32,
    limit: Value,
    slack: i128,
    signed: bool,
    holds: bool,
}

struct Ranges<'a> {
    f: &'a mut Function,
    cfg: &'a Cfg,
    fans: Fans,
    seq: Vec<u32>,
    home: Vec<Block>,
    at: Vec<Fact>,
    forward: Vec<Fact>,
    back: Vec<Fact>,
    header: Vec<Fact>,
    init: Vec<Value>,
    trend: Vec<u8>,
    bounds: Vec<Bound>,
    bound_heads: Vec<u32>,
    reached: BitSet,
    looped: BitSet,
    region: BitSet,
    undo: Vec<(Value, Fact)>,
    links: Vec<Link>,
    heads: Vec<u32>,
    head_undo: Vec<(u32, u32)>,
    budget: u32,
    settled: bool,
    apply: bool,
    pinned: bool,
    repl: FxHashMap<Value, Value>,
    consts: FxHashMap<(Type, u64), Value>,
    front: Vec<InstId>,
    uses: Vec<u8>,
    changed: bool,
    cfg_changed: bool,
    steps: Steps,
    grown: Vec<u8>,
}

#[derive(Default)]
struct Steps {
    list: Vec<(Value, bool, i64)>,
}

impl Steps {
    fn of(f: &Function, blocks: &[Block]) -> Steps {
        let mut list = vec![];
        for i in blocks.iter().flat_map(|b| &f.blocks[*b].insts) {
            let Inst::Cmp(cc, x, k) = f.insts[*i].op else { continue };
            if let Some(k) = f.as_iconst(k) {
                let (v, more) = match f.def_inst(x) {
                    Some(Inst::Bin(BinOp::Add, v, c) | Inst::Ck(CkOp::SAdd | CkOp::UAdd, v, c)) if f.as_iconst(c).is_some() => (v, f.as_iconst(c).unwrap_or(0)),
                    _ => (x, 0),
                };
                let k = k.saturating_sub(more);
                let (up, down) = match cc {
                    Cc::Eq | Cc::Ne => (0, 0),
                    Cc::Ult | Cc::Slt | Cc::Uge | Cc::Sge => (0, -1),
                    Cc::Ule | Cc::Sle | Cc::Ugt | Cc::Sgt => (1, 0),
                };
                list.push((v, UP, k.saturating_add(up)));
                list.push((v, !UP, k.saturating_add(down)));
            }
        }
        list.sort_unstable();
        list.dedup();
        Steps { list }
    }
    fn widen(&self, v: Value, old: &Fact, new: &Fact, ty: Type) -> Fact {
        let list = &self.list[self.list.partition_point(|x| x.0 < v)..self.list.partition_point(|x| x.0 <= v)];
        let (top, mask) = (Fact::top(ty), fold::mask(ty.scalar_bits()));
        let signed = |up| list.iter().filter(move |x| x.1 == up).map(|x| x.2);
        let unsigned = |up| signed(up).map(|k| k as u64 & mask);
        let mut w = old.join(new);
        if w.umin < old.umin {
            w.umin = unsigned(!UP).filter(|k| *k <= w.umin).max().unwrap_or(top.umin);
        }
        if w.umax > old.umax {
            w.umax = unsigned(UP).filter(|k| *k >= w.umax).min().unwrap_or(top.umax);
        }
        if w.smin < old.smin {
            w.smin = signed(!UP).filter(|k| *k <= w.smin).max().map_or(top.smin, |k| k.max(top.smin));
        }
        if w.smax > old.smax {
            w.smax = signed(UP).filter(|k| *k >= w.smax).min().map_or(top.smax, |k| k.min(top.smax));
        }
        widen_bits(&mut w, old, &top);
        w.tighten(ty)
    }
}

#[derive(Clone, Copy)]
struct Mark(usize, usize, usize);

fn widen(old: &Fact, new: &Fact, ty: Type) -> Fact {
    let top = Fact::top(ty);
    let mut w = old.join(new);
    if w.umin < old.umin {
        w.umin = top.umin;
    }
    if w.umax > old.umax {
        w.umax = top.umax;
    }
    if w.smin < old.smin {
        w.smin = top.smin;
    }
    if w.smax > old.smax {
        w.smax = top.smax;
    }
    widen_bits(&mut w, old, &top);
    w.tighten(ty)
}

fn widen_bits(w: &mut Fact, old: &Fact, top: &Fact) {
    let lost = (old.zeros & !w.zeros) | (old.ones & !w.ones);
    w.ones &= lost.wrapping_sub(1) & !lost;
    if w.zeros != old.zeros {
        w.zeros = top.zeros | (!w.zeros & w.zeros.wrapping_add(1)).wrapping_sub(1);
    }
}

impl Ranges<'_> {
    fn parameters(&mut self) {
        for k in 0..self.f.sig.params.len() {
            let (p, v) = (self.f.sig.params[k], self.f.blocks[Function::ENTRY].params[k]);
            let mut fact = Fact::top(p.ty);
            if p.ty.is_ptr() {
                fact.zeros |= fold::mask(p.pointer_align_log2());
                fact.umin = (p.has(Param::NONNULL) || p.deref > 0) as u64;
            }
            self.forward[v.0 as usize] = if Fact::tracks(p.ty) { fact.tighten(p.ty) } else { fact };
        }
    }

    fn mark(&self) -> Mark {
        Mark(self.undo.len(), self.head_undo.len(), self.links.len())
    }
    fn rewind(&mut self, m: Mark) {
        for (v, f) in self.undo.drain(m.0..).rev() {
            self.at[v.0 as usize] = f;
        }
        for (h, l) in self.head_undo.drain(m.1..).rev() {
            self.heads[h as usize] = l;
        }
        self.links.truncate(m.2);
    }

    fn sweep(&mut self, sequence: &[Block], loops: &Loops) {
        self.reached.insert(0);
        let mut open = vec![];
        for &b in sequence {
            self.leave_scopes(&mut open, b);
            if !self.reached.contains(b.0 as usize) {
                if self.f.blocks[b].term != Term::Unreachable {
                    self.f.blocks[b].insts.clear();
                    self.f.blocks[b].term = Term::Unreachable;
                    self.cfg_changed = true;
                }
                continue;
            }
            let outermost = loops.of[b].some().is_some_and(|l| loops.loops[l].header == b && loops.loops[l].depth == 1);
            if outermost && !self.settle(&loops.loops[loops.of[b]].blocks) {
                return;
            }
            open.push((b, self.mark()));
            self.block(b, 0);
        }
    }

    fn settle(&mut self, blocks: &[Block]) -> bool {
        let mut blocks = blocks.to_vec();
        blocks.sort_unstable_by_key(|b| self.seq[b.0 as usize]);
        self.region = BitSet::new(self.f.blocks.len());
        blocks.iter().for_each(|b| {
            self.region.insert(b.0 as usize);
        });
        self.apply = false;
        let start = self.mark();
        let mut open = vec![];
        for pass in 0..GIVE_UP {
            self.settled = true;
            self.pinned = pass >= MAX_PASSES;
            if pass == 1 {
                self.steps = Steps::of(self.f, &blocks);
            }
            for &b in &blocks {
                self.leave_scopes(&mut open, b);
                if self.reached.contains(b.0 as usize) {
                    open.push((b, self.mark()));
                    self.block(b, pass);
                }
            }
            self.rewind(start);
            open.clear();
            for &b in &blocks[1..] {
                self.reached.remove(b.0 as usize);
                for p in &self.f.blocks[b].params {
                    self.forward[p.0 as usize] = Fact::EMPTY;
                }
            }
            if self.settled {
                self.apply = true;
                return true;
            }
        }
        false
    }

    fn leave_scopes(&mut self, open: &mut Vec<(Block, Mark)>, b: Block) {
        while let Some(&(top, m)) = open.last() {
            if self.cfg.dominates(top, b) {
                break;
            }
            self.rewind(m);
            open.pop();
        }
    }

    fn block(&mut self, b: Block, pass: usize) {
        let here = self.seq[b.0 as usize];
        let header = b != Function::ENTRY && self.cfg.preds[b].iter().any(|p| self.seq[p.0 as usize] >= here);
        for k in 0..self.f.blocks[b].params.len() {
            let p = self.f.blocks[b].params[k];
            let (i, ty) = (p.0 as usize, self.f.ty(p));
            if !Fact::tracks(ty) {
                continue;
            }
            let mut fact = self.forward[i];
            if header {
                fact = fact.join(&std::mem::replace(&mut self.back[i], Fact::EMPTY));
                if !self.apply {
                    let old = self.header[i];
                    if !old.is_empty() {
                        fact = if self.pinned && old.join(&fact) != old { Fact::top(ty) } else {
                            match self.grown[i] {
                                _ if pass < 2 => old.join(&fact),
                                0..=MAX_STEPS => self.steps.widen(p, &old, &fact, ty),
                                _ => widen(&old, &fact, ty),
                            }
                        };
                        self.grown[i] += (fact != old) as u8;
                    } else if pass == 0 {
                        self.trend[i] |= if ty.is_int() && ty.scalar_bits() >= 32 && self.init[i].is_some() && self.trend[i] == 0 { FALLS | FALLS << 1 | RISES | RISES << 1 } else { 0 };
                    }
                    if fact != old {
                        self.settled = false;
                        self.header[i] = fact;
                    }
                }
            }
            self.at[i] = if fact.is_empty() { Fact::top(ty) } else { fact };
        }
        if let Some(p) = self.entered_from(b) {
            match self.f.blocks[p].term {
                Term::Br { cond, then, els, .. } if then.block != els.block => {
                    self.learn(cond, then.block == b);
                }
                Term::Switch { val, .. } => {
                    if let Some(k) = self.fans.only_case(self.f, p, b) {
                        let ty = self.f.ty(val);
                        self.refine(val, Cc::Eq, &Fact::constant(ty, k as u64));
                    }
                }
                _ => {}
            }
        }
        if header {
            self.bounded(b);
        }
        for k in 0..self.f.blocks[b].insts.len() {
            let i = self.f.blocks[b].insts[k];
            if !self.inst(i) {
                if self.apply && !(k + 1 == self.f.blocks[b].insts.len() && self.f.blocks[b].term == Term::Unreachable) {
                    self.f.blocks[b].insts.truncate(k + 1);
                    self.f.blocks[b].term = Term::Unreachable;
                    self.cfg_changed = true;
                }
                return;
            }
        }
        self.leave(b, pass);
    }

    fn bounded(&mut self, b: Block) {
        let mut next = self.bound_heads[b.0 as usize];
        while next != NIL {
            let (k, bound) = (next as usize, self.bounds[next as usize]);
            next = bound.next;
            let p = self.f.blocks[b].params[bound.index as usize];
            let init = self.init[p.0 as usize];
            if bound.holds && !self.apply && (init.is_none() || self.trend[p.0 as usize] == MIXED || !self.prove(init, bound.limit, bound.slack, bound.signed)) {
                self.bounds[k].holds = false;
                self.settled = false;
            }
        }
        next = self.bound_heads[b.0 as usize];
        while next != NIL {
            let bound = self.bounds[next as usize];
            next = bound.next;
            if bound.holds {
                self.link(self.f.blocks[b].params[bound.index as usize], bound.limit, bound.slack, bound.signed);
            }
        }
    }

    fn entered_from(&self, b: Block) -> Option<Block> {
        let mut outside = self.cfg.preds[b].iter().filter(|p| !self.cfg.dominates(b, **p));
        let p = *outside.next()?;
        outside.next().is_none().then_some(p)
    }

    fn fact(&self, v: Value) -> Fact {
        self.at[v.0 as usize]
    }
    fn set(&mut self, v: Value, f: Fact) {
        self.undo.push((v, self.at[v.0 as usize]));
        self.at[v.0 as usize] = f;
    }

    fn inst(&mut self, i: InstId) -> bool {
        let node = self.f.insts[i];
        let op = node.op;
        for (k, r) in node.results().enumerate() {
            let ty = self.f.ty(r);
            if Fact::tracks(ty) {
                let fact = if k == 1 && !matches!(op, Inst::Ovf(..)) { Fact::top(ty) } else { transfer(self.f, &op, ty, |v| self.at[v.0 as usize]) };
                self.at[r.0 as usize] = if fact.is_empty() { Fact::top(ty) } else { fact };
            }
        }
        if let Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::UAdd | CkOp::SAdd, a, b) = op {
            if let Some((high, strict)) = self.midpoint(a, b).or_else(|| self.midpoint(b, a)) {
                let cc = if strict { Cc::Ult } else { Cc::Ule };
                let most = self.fact(high);
                if self.refine(node.first, cc, &most) {
                    self.relate(cc, node.first, high);
                }
                if self.apply && matches!(op, Inst::Ck(CkOp::UAdd, ..)) || self.apply && matches!(op, Inst::Ck(..)) && most.nonnegative() {
                    self.f.insts[i].op = Inst::Bin(BinOp::Add, a, b);
                    self.changed = true;
                    return true;
                }
            }
        }
        match op {
            Inst::Check(c, _) | Inst::Assume(c) => match self.truth(c) {
                Some(true) => {
                    if self.apply {
                        self.f.insts[i].op = Inst::Nop;
                        self.changed = true;
                    }
                    true
                }
                Some(false) => {
                    if self.apply && self.fact(c).as_const().is_none() {
                        let no = self.constant(Type::B1, 0);
                        self.f.map_operands(i, |_| no);
                        self.changed = true;
                    }
                    false
                }
                None => self.learn(c, true),
            },
            Inst::Valid(_, n, size) => self.refine(n, Cc::Ule, &Fact::constant(Type::I64, i64::MAX as u64 / size as u64)),
            Inst::Ck(o, a, b) if self.apply => {
                let ty = self.f.ty(a);
                let safe = Fact::overflows(o, ty, &self.fact(a), &self.fact(b)) == Some(false) || o == CkOp::USub && self.prove(b, a, 0, false);
                if safe {
                    self.f.insts[i].op = Inst::Bin(o.wrapping(), a, b);
                    self.changed = true;
                }
                true
            }
            _ if self.apply && node.count == 1 && op.is_pure() && !is_leaf(&op) => {
                self.rewrite(i, op, node.first);
                true
            }
            _ => true,
        }
    }

    fn rewrite(&mut self, i: InstId, op: Inst, r: Value) {
        let ty = self.f.ty(r);
        if !Fact::tracks(ty) {
            return;
        }
        if let (Some(k), false) = (self.fact(r).as_const(), ty.is_ptr()) {
            let c = self.constant(ty, k);
            self.repl.insert(r, c);
            return;
        }
        let whole = |s: &Self, v: Value| s.fact(v).nonnegative();
        let new = match op {
            Inst::Bin(BinOp::SDiv, a, b) if whole(self, a) && whole(self, b) => Inst::Bin(BinOp::UDiv, a, b),
            Inst::Bin(BinOp::SRem, a, b) if whole(self, a) && whole(self, b) => Inst::Bin(BinOp::URem, a, b),
            Inst::Bin(BinOp::AShr, a, b) if whole(self, a) => Inst::Bin(BinOp::LShr, a, b),
            Inst::Bin(BinOp::URem, a, b) if self.prove(a, b, -1, false) => {
                self.repl.insert(r, a);
                return;
            }
            Inst::Bin(BinOp::UDiv, a, b) if self.prove(a, b, -1, false) => {
                let none = self.constant(ty, 0);
                self.repl.insert(r, none);
                return;
            }
            Inst::Bin(BinOp::And, a, b) if self.fact(b).as_const().is_some_and(|c| !c & !self.fact(a).zeros & fold::mask(ty.scalar_bits()) == 0) => {
                self.repl.insert(r, a);
                return;
            }
            Inst::Bin(BinOp::UAddSat, a, b) if Fact::overflows(CkOp::UAdd, ty, &self.fact(a), &self.fact(b)) == Some(false) => Inst::Bin(BinOp::Add, a, b),
            Inst::Bin(BinOp::USubSat, a, b) if self.prove(b, a, 0, false) => Inst::Bin(BinOp::Sub, a, b),
            Inst::Cast(CastOp::Sext, to, a) if whole(self, a) && self.f.ty(a) != Type::B1 => Inst::Cast(CastOp::Zext, to, a),
            Inst::Bin(o @ (BinOp::UMin | BinOp::UMax | BinOp::SMin | BinOp::SMax), a, b) => {
                let signed = matches!(o, BinOp::SMin | BinOp::SMax);
                let least = matches!(o, BinOp::UMin | BinOp::SMin);
                if self.prove(a, b, 0, signed) {
                    self.repl.insert(r, if least { a } else { b });
                } else if self.prove(b, a, 0, signed) {
                    self.repl.insert(r, if least { b } else { a });
                }
                return;
            }
            Inst::Cmp(cc @ (Cc::Ult | Cc::Ule | Cc::Ugt | Cc::Uge), x, c) => match self.before_the_step(x, c) {
                Some((y, c)) => Inst::Cmp(cc, y, c),
                None => return,
            },
            _ => return,
        };
        self.f.insts[i].op = new;
        self.changed = true;
    }

    fn before_the_step(&mut self, x: Value, c: Value) -> Option<(Value, Value)> {
        let ty = self.f.ty(x);
        let Some(Inst::Bin(BinOp::Add, y, k)) = self.f.def_inst(x) else { return None };
        let (k, c) = (self.f.as_iconst(k)?, self.f.as_iconst(c)? as u64 & fold::mask(ty.scalar_bits()));
        let most = fold::mask(ty.scalar_bits());
        let c = if k < 0 {
            c.checked_add(k.unsigned_abs()).filter(|c| *c <= most && self.fact(y).umin >= k.unsigned_abs())?
        } else {
            c.checked_sub(k as u64).filter(|_| self.fact(y).umax.checked_add(k as u64).is_some_and(|m| m <= most))?
        };
        if self.uses.is_empty() {
            self.uses = vec![0; self.f.values.len()];
            let uses = &mut self.uses;
            let mut count = |v: Value| uses[v.0 as usize] = uses[v.0 as usize].saturating_add(1);
            for b in &self.cfg.rpo {
                self.f.blocks[*b].insts.iter().for_each(|i| self.f.operands(&self.f.insts[*i].op, &mut count));
                self.f.term_operands(&self.f.blocks[*b].term, &mut count);
            }
        }
        (self.uses.get(x.0 as usize) == Some(&1)).then(|| (y, self.constant(ty, c)))
    }

    fn leave(&mut self, b: Block, pass: usize) {
        match self.f.blocks[b].term {
            Term::Jump(t) => self.edge(b, t, false, pass),
            Term::Br { cond, then, els, .. } => {
                let known = self.truth(cond);
                if let (true, Some(k), true) = (self.apply, known, self.f.as_iconst(cond).is_none()) {
                    self.f.blocks[b].term = Term::Jump(if k { then } else { els });
                    self.cfg_changed = true;
                }
                for (t, side) in [(then, true), (els, false)] {
                    if known == Some(!side) {
                        continue;
                    }
                    if t.args.is_empty() {
                        self.edge(b, t, false, pass);
                        continue;
                    }
                    let m = self.mark();
                    if self.learn(cond, side) {
                        self.edge(b, t, false, pass);
                    }
                    self.rewind(m);
                }
            }
            Term::Switch { val, cases, default } => {
                let ty = self.f.ty(val);
                for k in cases.range() {
                    let (c, t) = self.f.cases.raw[k];
                    let is = Fact::constant(ty, c as u64);
                    if Fact::compare(Cc::Eq, &self.fact(val), &is) == Some(false) {
                        continue;
                    }
                    let m = self.mark();
                    self.refine(val, Cc::Eq, &is);
                    self.edge(b, t, false, pass);
                    self.rewind(m);
                }
                self.edge(b, default, false, pass);
            }
            Term::Invoke { ok, err, .. } => {
                self.edge(b, ok, true, pass);
                self.edge(b, err, true, pass);
            }
            _ => {}
        }
    }

    fn edge(&mut self, from: Block, t: Target, call: bool, pass: usize) {
        let b = t.block;
        if !self.apply && !self.region.contains(b.0 as usize) {
            return;
        }
        let again = self.seq[from.0 as usize] >= self.seq[b.0 as usize];
        if again {
            if self.looped.insert(b.0 as usize) && !self.apply {
                self.settled = false;
            }
        } else {
            self.reached.insert(b.0 as usize);
        }
        let n = self.f.blocks[b].params.len();
        let lead = n - t.args.len();
        let mut next = if self.apply || !again { NIL } else { self.bound_heads[b.0 as usize] };
        while next != NIL {
            let (k, bound) = (next as usize, self.bounds[next as usize]);
            next = bound.next;
            if bound.holds {
                let kept = bound.index as usize >= lead && {
                    let a = self.f.vals[t.args][bound.index as usize - lead];
                    a == self.f.blocks[b].params[bound.index as usize] || self.prove(a, bound.limit, bound.slack, bound.signed)
                };
                if !kept {
                    self.bounds[k].holds = false;
                    self.settled = false;
                }
            }
        }
        for k in 0..n {
            let p = self.f.blocks[b].params[k];
            let (i, ty) = (p.0 as usize, self.f.ty(p));
            if !Fact::tracks(ty) {
                continue;
            }
            if k < lead {
                debug_assert!(call);
                let into = if again { &mut self.back } else { &mut self.forward };
                into[i] = Fact::top(ty);
                self.mix(i);
                continue;
            }
            let a = self.f.vals[t.args][k - lead];
            let fact = self.fact(a);
            let into = if again { &mut self.back } else { &mut self.forward };
            into[i] = into[i].join(&fact);
            if !again {
                let known = &mut self.init[i];
                if known.is_none() {
                    *known = a;
                } else if *known != a {
                    self.mix(i);
                }
            } else if !self.apply && a != p {
                if pass == 0 {
                    self.suggest(b, k, a);
                }
                for signed in [false, true] {
                    for (bit, x, y) in [(FALLS << signed as u8, a, p), (RISES << signed as u8, p, a)] {
                        if self.trend[i] & bit != 0 && !self.prove(x, y, 0, signed) {
                            self.trend[i] &= !bit;
                            self.settled = false;
                        }
                    }
                }
            }
        }
    }
    fn suggest(&mut self, b: Block, index: usize, a: Value) {
        let from = self.bounds.len();
        for signed in [false, true] {
            let mut l = self.heads[(a.0 * 4 + signed as u32) as usize];
            while l != NIL && self.bounds.len() < from + MAX_BOUNDS {
                let k = self.links[l as usize];
                l = k.next;
                let home = match self.f.values[k.other].def {
                    Def::Param(d, _) => d,
                    Def::Inst(..) => self.home[k.other.0 as usize],
                };
                if home != b && self.cfg.dominates(home, b) {
                    self.bounds.push(Bound { next: self.bound_heads[b.0 as usize], index: index as u32, limit: k.other, slack: k.slack, signed, holds: true });
                    self.bound_heads[b.0 as usize] = self.bounds.len() as u32 - 1;
                    self.settled = false;
                }
            }
        }
    }
    fn mix(&mut self, i: usize) {
        if self.trend[i] != MIXED {
            self.trend[i] = MIXED;
            self.settled = false;
        }
    }

    fn refine(&mut self, v: Value, cc: Cc, by: &Fact) -> bool {
        let ty = self.f.ty(v);
        let old = self.fact(v);
        let new = old.refine(cc, by, ty);
        if new.is_empty() {
            return false;
        }
        if new != old {
            self.set(v, new);
            if let Some(Inst::Cast(CastOp::Zext, _, x)) = self.f.def_inst(v) {
                let from = self.f.ty(x);
                if new.umax <= fold::mask(from.scalar_bits()) {
                    let inner = self.fact(x).meet(&Fact::unsigned(from, new.umin, new.umax), from);
                    if !inner.is_empty() {
                        self.set(x, inner);
                    }
                }
            }
        }
        true
    }

    fn learn(&mut self, c: Value, truth: bool) -> bool {
        if let Some(k) = self.fact(c).as_const() {
            return k & 1 == truth as u64;
        }
        self.set(c, Fact::constant(Type::B1, truth as u64));
        match self.f.def_inst(c) {
            Some(Inst::Un(UnOp::Not, x)) => self.learn(x, !truth),
            Some(Inst::Bin(BinOp::And, a, b)) if truth => self.learn(a, true) && self.learn(b, true),
            Some(Inst::Bin(BinOp::Or, a, b)) if !truth => self.learn(a, false) && self.learn(b, false),
            Some(Inst::Cmp(cc, a, b)) if Fact::tracks(self.f.ty(a)) => {
                let cc = if truth { cc } else { cc.negate() };
                let (fa, fb) = (self.fact(a), self.fact(b));
                if !self.refine(a, cc, &fb) || !self.refine(b, cc.swap(), &fa) {
                    return false;
                }
                self.relate(cc, a, b);
                true
            }
            _ => true,
        }
    }

    fn link(&mut self, lo: Value, hi: Value, slack: i128, signed: bool) {
        if [lo, hi].into_iter().any(|v| self.f.def_inst(v).is_some_and(|o| o.is_const())) {
            return;
        }
        for (v, other, up) in [(lo, hi, 0), (hi, lo, 1)] {
            let h = v.0 * 4 + up * 2 + signed as u32;
            self.head_undo.push((h, self.heads[h as usize]));
            self.links.push(Link { other, slack, next: self.heads[h as usize] });
            self.heads[h as usize] = self.links.len() as u32 - 1;
        }
    }

    fn relate(&mut self, cc: Cc, a: Value, b: Value) {
        let both = self.fact(a).nonnegative() && self.fact(b).nonnegative();
        let mut add = |lo: Value, hi: Value, slack: i128, signed: bool| {
            for signed in if both { &[false, true][..] } else if signed { &[true][..] } else { &[false][..] } {
                self.link(lo, hi, slack, *signed);
            }
        };
        match cc {
            Cc::Eq => {
                for signed in if both { &[false][..] } else { &[false, true][..] } {
                    add(a, b, 0, *signed);
                    add(b, a, 0, *signed);
                }
            }
            Cc::Ne => {}
            Cc::Ult => add(a, b, -1, false),
            Cc::Ule => add(a, b, 0, false),
            Cc::Ugt => add(b, a, -1, false),
            Cc::Uge => add(b, a, 0, false),
            Cc::Slt => add(a, b, -1, true),
            Cc::Sle => add(a, b, 0, true),
            Cc::Sgt => add(b, a, -1, true),
            Cc::Sge => add(b, a, 0, true),
        }
    }

    fn truth(&mut self, c: Value) -> Option<bool> {
        if let Some(k) = self.fact(c).as_const() {
            return Some(k & 1 != 0);
        }
        match self.f.def_inst(c)? {
            Inst::Un(UnOp::Not, x) => self.truth(x).map(|t| !t),
            Inst::Bin(BinOp::And, a, b) => match (self.truth(a), self.truth(b)) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            },
            Inst::Bin(BinOp::Or, a, b) => match (self.truth(a), self.truth(b)) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            },
            Inst::Cmp(cc, a, b) if Fact::tracks(self.f.ty(a)) => {
                if let Some(k) = Fact::compare(cc, &self.fact(a), &self.fact(b)) {
                    return Some(k);
                }
                if !self.apply {
                    return None;
                }
                let signed = matches!(cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
                let (a, b, cc) = if matches!(cc, Cc::Ugt | Cc::Uge | Cc::Sgt | Cc::Sge) { (b, a, cc.swap()) } else { (a, b, cc) };
                match cc {
                    Cc::Ult | Cc::Slt => {
                        if self.prove(a, b, -1, signed) {
                            Some(true)
                        } else if self.prove(b, a, 0, signed) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    Cc::Ule | Cc::Sle => {
                        if self.prove(a, b, 0, signed) {
                            Some(true)
                        } else if self.prove(b, a, -1, signed) {
                            Some(false)
                        } else {
                            None
                        }
                    }
                    _ => {
                        let apart = [false, true].into_iter().any(|s| self.prove(a, b, -1, s) || self.prove(b, a, -1, s));
                        apart.then_some(cc == Cc::Ne)
                    }
                }
            }
            _ => None,
        }
    }

    fn prove(&mut self, a: Value, b: Value, slack: i128, signed: bool) -> bool {
        self.budget = BUDGET;
        if self.below(a, b, slack, signed, DEPTH) {
            return true;
        }
        self.budget = BUDGET;
        self.fact(a).nonnegative() && self.fact(b).nonnegative() && self.below(a, b, slack, !signed, DEPTH)
    }

    fn low(&self, v: Value, signed: bool) -> i128 {
        let f = self.fact(v);
        if signed { f.smin as i128 } else { f.umin as i128 }
    }
    fn high(&self, v: Value, signed: bool) -> i128 {
        let f = self.fact(v);
        if signed { f.smax as i128 } else { f.umax as i128 }
    }

    fn below(&mut self, a: Value, b: Value, slack: i128, signed: bool, depth: u32) -> bool {
        if a == b {
            return slack >= 0;
        }
        if self.high(a, signed) <= self.low(b, signed) + slack {
            return true;
        }
        if depth == 0 || self.budget == 0 {
            return false;
        }
        self.budget -= 1;
        for (v, up) in [(a, 0), (b, 1)] {
            let mut l = self.heads[(v.0 * 4 + up * 2 + signed as u32) as usize];
            while l != NIL {
                let k = self.links[l as usize];
                l = k.next;
                let (x, y) = if up == 0 { (k.other, b) } else { (a, k.other) };
                if self.below(x, y, slack - k.slack, signed, depth - 1) {
                    return true;
                }
            }
        }
        self.climb(a, b, slack, signed, depth - 1) || self.descend(a, b, slack, signed, depth - 1)
    }

    fn exact(&mut self, op: &Inst, signed: bool, depth: u32) -> Option<(BinOp, Value, Value)> {
        let (o, a, b, own) = match *op {
            Inst::Bin(o @ (BinOp::Add | BinOp::Sub), a, b) => (o, a, b, false),
            Inst::Ck(o, a, b) if o.wrapping() != BinOp::Mul => (o.wrapping(), a, b, signed == matches!(o, CkOp::SAdd | CkOp::SSub)),
            _ => return None,
        };
        let ck = match (o, signed) {
            (BinOp::Add, true) => CkOp::SAdd,
            (BinOp::Add, false) => CkOp::UAdd,
            (_, true) => CkOp::SSub,
            (_, false) => CkOp::USub,
        };
        let ty = self.f.ty(a);
        if !ty.is_gpr() {
            return None;
        }
        let fits = own || Fact::overflows(ck, ty, &self.fact(a), &self.fact(b)) == Some(false) || ck == CkOp::USub && depth > 0 && self.below(b, a, 0, false, depth - 1);
        fits.then_some((o, a, b))
    }
    fn lowered(&self, op: &Inst, signed: bool) -> Option<(Value, i128)> {
        let Inst::Bin(BinOp::Add, x, k) = *op else { return None };
        let c = self.f.as_iconst(k)?;
        let by = c.unsigned_abs();
        (!signed && c < 0 && self.f.ty(x).is_gpr() && self.fact(x).umin >= by).then_some((x, by as i128))
    }

    fn climb(&mut self, a: Value, b: Value, slack: i128, signed: bool, depth: u32) -> bool {
        if let Def::Param(..) = self.f.values[a].def {
            let init = self.init[a.0 as usize];
            return self.trend[a.0 as usize] & FALLS << signed as u8 != 0 && init.is_some() && self.below(init, b, slack, signed, depth);
        }
        let Some(op) = self.f.def_inst(a) else { return false };
        if let Some((x, by)) = self.lowered(&op, signed) {
            return self.below(x, b, slack + by, signed, depth);
        }
        if let Some((o, x, y)) = self.exact(&op, signed, depth) {
            if o == BinOp::Sub {
                let least = self.low(y, signed);
                return self.below(x, b, slack + least, signed, depth);
            }
            let (hx, hy) = (self.high(x, signed), self.high(y, signed));
            return self.below(x, b, slack - hy, signed, depth) || self.below(y, b, slack - hx, signed, depth);
        }
        match op {
            Inst::Bin(BinOp::And, x, y) if !signed => self.below(x, b, slack, signed, depth) || self.below(y, b, slack, signed, depth),
            Inst::Bin(BinOp::LShr | BinOp::UDiv | BinOp::USubSat, x, _) if !signed => self.below(x, b, slack, signed, depth),
            Inst::Bin(BinOp::URem, x, y) if !signed => self.below(y, b, slack + 1, signed, depth) || self.below(x, b, slack, signed, depth),
            Inst::Bin(o, x, y) if o == if signed { BinOp::SMin } else { BinOp::UMin } => self.below(x, b, slack, signed, depth) || self.below(y, b, slack, signed, depth),
            Inst::Bin(o, x, y) if o == if signed { BinOp::SMax } else { BinOp::UMax } => self.below(x, b, slack, signed, depth) && self.below(y, b, slack, signed, depth),
            Inst::Select(c, x, y) if self.f.ty(c) == Type::B1 => self.below(x, b, slack, signed, depth) && self.below(y, b, slack, signed, depth),
            Inst::Cast(CastOp::Zext | CastOp::Trunc, to, x) if !signed && to.is_gpr() => self.below(x, b, slack, signed, depth),
            Inst::Cast(CastOp::Sext, to, x) if signed && to.is_gpr() && self.f.ty(x) != Type::B1 => self.below(x, b, slack, signed, depth),
            _ => false,
        }
    }

    fn midpoint(&mut self, low: Value, half: Value) -> Option<(Value, bool)> {
        let (gap, by) = match self.f.def_inst(half)? {
            Inst::Bin(BinOp::LShr, g, k) => (g, self.f.as_iconst(k)? & self.f.ty(g).scalar_bits() as i64 - 1),
            Inst::Bin(BinOp::UDiv, g, k) => (g, self.f.as_iconst(k)? - 1),
            _ => return None,
        };
        let op = self.f.def_inst(gap)?;
        self.budget = BUDGET;
        let (o, high, l) = self.exact(&op, false, DEPTH)?;
        (o == BinOp::Sub && by >= 1 && l == low).then(|| (high, self.prove(low, high, -1, false)))
    }

    fn descend(&mut self, a: Value, b: Value, slack: i128, signed: bool, depth: u32) -> bool {
        if let Def::Param(..) = self.f.values[b].def {
            let init = self.init[b.0 as usize];
            return self.trend[b.0 as usize] & RISES << signed as u8 != 0 && init.is_some() && self.below(a, init, slack, signed, depth);
        }
        let Some(op) = self.f.def_inst(b) else { return false };
        if let Some((x, by)) = self.lowered(&op, signed) {
            return self.below(a, x, slack - by, signed, depth);
        }
        if let Some((o, x, y)) = self.exact(&op, signed, depth) {
            if o == BinOp::Sub {
                let most = self.high(y, signed);
                return self.below(a, x, slack - most, signed, depth);
            }
            let (lx, ly) = (self.low(x, signed), self.low(y, signed));
            return self.below(a, x, slack + ly, signed, depth) || self.below(a, y, slack + lx, signed, depth);
        }
        match op {
            Inst::Bin(BinOp::Or | BinOp::UAddSat, x, y) if !signed => self.below(a, x, slack, signed, depth) || self.below(a, y, slack, signed, depth),
            Inst::Bin(o, x, y) if o == if signed { BinOp::SMax } else { BinOp::UMax } => self.below(a, x, slack, signed, depth) || self.below(a, y, slack, signed, depth),
            Inst::Bin(o, x, y) if o == if signed { BinOp::SMin } else { BinOp::UMin } => self.below(a, x, slack, signed, depth) && self.below(a, y, slack, signed, depth),
            Inst::Select(c, x, y) if self.f.ty(c) == Type::B1 => self.below(a, x, slack, signed, depth) && self.below(a, y, slack, signed, depth),
            Inst::Cast(CastOp::Zext, to, x) if !signed && to.is_gpr() => self.below(a, x, slack, signed, depth),
            Inst::Cast(CastOp::Sext, to, x) if signed && to.is_gpr() && self.f.ty(x) != Type::B1 => self.below(a, x, slack, signed, depth),
            _ => false,
        }
    }

    fn constant(&mut self, ty: Type, k: u64) -> Value {
        if let Some(v) = self.consts.get(&(ty, k)) {
            return *v;
        }
        let c = if ty == Type::B1 { (k & 1) as i64 } else { fold::sext(k, ty.scalar_bits()) };
        let i = self.f.make_inst(Inst::Iconst(ty, c), &[ty], Span::NONE);
        self.front.push(i);
        let v = self.f.insts[i].first;
        self.at.push(Fact::constant(ty, k));
        self.init.push(Value::NONE);
        self.trend.push(0);
        self.heads.extend([NIL; 4]);
        self.consts.insert((ty, k), v);
        v
    }

    fn finish(self) -> Change {
        let Ranges { f, repl, mut front, changed, cfg_changed, cfg, .. } = self;
        if !front.is_empty() {
            front.append(&mut f.blocks[Function::ENTRY].insts);
            f.blocks[Function::ENTRY].insts = front;
        }
        if !repl.is_empty() {
            let find = |mut v: Value| {
                while let Some(n) = repl.get(&v) {
                    v = *n;
                }
                v
            };
            for &b in &cfg.rpo {
                for k in 0..f.blocks[b].insts.len() {
                    let i = f.blocks[b].insts[k];
                    f.map_operands(i, find);
                }
                f.map_term_operands(b, find);
            }
        }
        if cfg_changed { Change::Cfg } else { Change::insts(changed || !repl.is_empty()) }
    }
}
