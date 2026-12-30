use crate::dwindling::Dwindling;
use crate::edit::rename;
use crate::facts::{Fact, transfer};
use crate::fan::Fans;
use crate::fold;
use crate::pm::{Body, Change, ModCx, Pass};
use crate::simplify::is_leaf;
use crate::tables;
use dream_base::{BitSet, FxHashMap, List, Span};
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
const BUDGET: u32 = 16;
const MOST_LINKS: u32 = 128;

const FALLS: u8 = 1;
const RISES: u8 = 4;
const MIXED: u8 = 16;

fn has_facts(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Assume(_)) || cuts_a_count(f, &f.insts[*i].op)))
}

fn cuts_a_count(f: &Function, op: &Inst) -> bool {
    let Inst::Bin(BinOp::And, x, k) = *op else { return false };
    let count = if let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(x) { x } else { x };
    let Some(Inst::Bin(BinOp::Add | BinOp::Sub, whole, _)) = f.def_inst(count) else { return false };
    f.as_iconst(k).is_some() && matches!(f.def_inst(whole), Some(Inst::Cast(CastOp::Zext, ..)))
}

fn run(body: &mut Body) -> Change {
    sweep(body, &mut None)
}

pub fn run_and_tell_highest(body: &mut Body) -> (Change, Vec<u64>) {
    let mut highest = Some(vec![u64::MAX; body.f.values.len()]);
    let change = sweep(body, &mut highest);
    (change, highest.unwrap())
}

fn sweep(body: &mut Body, highest: &mut Option<Vec<u64>>) -> Change {
    let f = &body.f;
    let (mut traps, mut compares) = (false, 0);
    for bd in f.blocks.iter() {
        for &i in &bd.insts {
            traps |= matches!(f.insts[i].op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_));
            compares += matches!(f.insts[i].op, Inst::Cmp(..)) as u32;
        }
    }
    if !traps && compares == 0 {
        return Change::None;
    }
    let cfg = body.cfg();
    let sequence = cfg.dominator_order();
    let backward = |b: Block, p: Block| cfg.place(p) >= cfg.place(b);
    let cyclic = cfg.rpo.iter().any(|b| cfg.preds[*b].iter().any(|p| backward(*b, *p)));
    if !traps && !cyclic && compares < 2 || cfg.rpo.iter().any(|b| cfg.preds[*b].iter().any(|p| backward(*b, *p) && !cfg.dominates(*b, *p))) {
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
    let mut first = Vec::with_capacity(nb);
    let mut params = 0;
    for bd in body.f.blocks.iter() {
        first.push(params);
        params += bd.params.len() as u32;
    }
    let dwindling = if cyclic { Dwindling::of(&body.f, &cfg) } else { Dwindling::default() };
    let mut r = Ranges {
        cx: body.cx,
        tables: Default::default(),
        fans: Fans::of(&body.f, &sequence),
        f: &mut body.f,
        cfg: &cfg,
        home,
        at: vec![Fact::EMPTY; n],
        first,
        joined: vec![Joined::NOTHING; params as usize],
        again: vec![],
        repeats: vec![NOT_SEEN; if cyclic { nb } else { 0 }],
        bounds: vec![],
        bound_heads: vec![NIL; if cyclic { nb } else { 0 }],
        reached: BitSet::new(nb),
        looped: BitSet::new(nb),
        region: BitSet::new(nb),
        undo: vec![],
        links: vec![],
        heads: vec![NIL; n * 4],
        head_undo: vec![],
        budget: 0,
        links_left: 0,
        disturbed: false,
        apply: true,
        repl: FxHashMap::default(),
        consts: FxHashMap::default(),
        front: vec![],
        uses: vec![],
        changed: false,
        cfg_changed: false,
        steps: Steps::default(),
        dwindling,
        highest: highest.take(),
    };
    r.parameters();
    r.sweep(&sequence, &loops);
    *highest = r.highest.take();
    r.finish()
}

const NIL: u32 = u32::MAX;
const NOT_SEEN: (u32, u32) = (NIL, NIL);

#[derive(Clone, Copy)]
struct Joined {
    forward: Fact,
    back: Fact,
    header: Fact,
    init: Value,
    trend: u8,
    grown: u8,
}
impl Joined {
    const NOTHING: Joined = Joined { forward: Fact::EMPTY, back: Fact::EMPTY, header: Fact::EMPTY, init: Value::NONE, trend: 0, grown: 0 };
}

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
    cx: &'a ModCx<'a>,
    tables: tables::Known,
    f: &'a mut Function,
    cfg: &'a Cfg,
    fans: Fans,
    home: Vec<Block>,
    at: Vec<Fact>,
    first: Vec<u32>,
    joined: Vec<Joined>,
    again: Vec<InstId>,
    repeats: Vec<(u32, u32)>,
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
    links_left: u32,
    disturbed: bool,
    apply: bool,
    repl: FxHashMap<Value, Value>,
    consts: FxHashMap<(Type, u64), Value>,
    front: Vec<InstId>,
    uses: Vec<u8>,
    changed: bool,
    cfg_changed: bool,
    steps: Steps,
    dwindling: Dwindling,
    highest: Option<Vec<u64>>,
}

#[derive(Default)]
struct Steps {
    list: Vec<(Value, bool, i64)>,
}

impl Steps {
    fn of(f: &Function, blocks: &[Block], at: &[Fact]) -> Steps {
        let mut list = vec![];
        for i in blocks.iter().flat_map(|b| &f.blocks[*b].insts) {
            let Inst::Cmp(cc, x, k) = f.insts[*i].op else { continue };
            for (x, end) in [(x, k), (k, x)] {
                let (ty, end) = (f.ty(end), at[end.0 as usize]);
                if ty.is_int() && end.as_const().is_none() && !end.is_empty() && end.umax < i64::MAX as u64 && end.umax < fold::mask(ty.scalar_bits()) {
                    list.push((x, UP, end.umax as i64));
                }
            }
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
        let mut handed = vec![];
        for b in blocks {
            f.successors(*b, |t| {
                let params = &f.blocks[t.block].params;
                for (p, a) in params[params.len() - t.args.len()..].iter().zip(&f.vals[t.args]) {
                    let from = list.partition_point(|x| x.0 < *a);
                    handed.extend(list[from..].iter().take_while(|x| x.0 == *a).map(|x| (*p, x.1, x.2)));
                }
            });
        }
        list.extend(handed);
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

fn grow(steps: &Steps, p: Value, ty: Type, old: &Fact, new: &Fact, grown: u8, pass: usize) -> Fact {
    if pass >= MAX_PASSES && old.join(new) != *old {
        return Fact::top(ty);
    }
    match grown {
        _ if pass < 2 => old.join(new),
        0..=MAX_STEPS => steps.widen(p, old, new, ty),
        _ => widen(old, new, ty),
    }
}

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
    fn slot(&self, b: Block, k: usize) -> usize {
        self.first[b.0 as usize] as usize + k
    }

    fn parameters(&mut self) {
        for k in 0..self.f.sig.params.len() {
            let (p, slot) = (self.f.sig.params[k], self.slot(Function::ENTRY, k));
            let mut fact = Fact::top(p.ty);
            if p.ty.is_ptr() {
                fact.zeros |= fold::mask(p.pointer_align_log2());
                fact.umin = (p.has(Param::NONNULL) || p.deref > 0) as u64;
            }
            self.joined[slot].forward = if Fact::tracks(p.ty) { fact.tighten(p.ty) } else { fact };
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
        blocks.sort_unstable_by_key(|b| self.cfg.place(*b));
        self.region = BitSet::new(self.f.blocks.len());
        blocks.iter().for_each(|b| {
            self.region.insert(b.0 as usize);
        });
        self.apply = false;
        let start = self.mark();
        let mut open = vec![];
        for pass in 0..GIVE_UP {
            self.disturbed = pass == 0;
            if pass == 1 {
                self.steps = Steps::of(self.f, &blocks, &self.at);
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
            let done = !self.disturbed && self.would_stay(&blocks, pass + 1);
            for &b in &blocks[1..] {
                self.reached.remove(b.0 as usize);
                for k in 0..self.f.blocks[b].params.len() {
                    let slot = self.slot(b, k);
                    self.joined[slot].forward = Fact::EMPTY;
                }
            }
            if done {
                self.apply = true;
                return true;
            }
        }
        false
    }

    fn repeats_at(&self, b: Block) -> bool {
        b != Function::ENTRY && self.cfg.preds[b].iter().any(|p| self.cfg.place(*p) >= self.cfg.place(b))
    }

    fn would_stay(&self, blocks: &[Block], pass: usize) -> bool {
        blocks.iter().filter(|b| self.reached.contains(b.0 as usize) && self.repeats_at(**b)).all(|&b| {
            let dwindles = self.dwindling.find(b);
            dwindles.is_none_or(|h| self.dwindling.has_settled(h, |k| self.joined[self.slot(b, k)].forward))
                && self.f.blocks[b].params.iter().enumerate().all(|(k, &p)| {
                    let (j, ty) = (&self.joined[self.slot(b, k)], self.f.ty(p));
                    !Fact::tracks(ty) || self.within_reach(dwindles, k, &j.forward, ty, grow(&self.steps, p, ty, &j.header, &j.forward.join(&j.back), j.grown, pass)) == j.header
                })
        })
    }

    fn within_reach(&self, dwindles: Option<usize>, k: usize, first: &Fact, ty: Type, fact: Fact) -> Fact {
        match dwindles.and_then(|h| self.dwindling.reach(h, k, first, ty)) {
            Some(reach) => fact.meet(&reach, ty),
            None => fact,
        }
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
        let header = self.repeats_at(b);
        let dwindles = if header { self.dwindling.find(b) } else { None };
        if let (Some(h), false) = (dwindles, self.apply) {
            let first = self.first[b.0 as usize] as usize;
            self.dwindling.begin(h, |k| self.joined[first + k].forward);
        }
        for k in 0..self.f.blocks[b].params.len() {
            let p = self.f.blocks[b].params[k];
            let ty = self.f.ty(p);
            if !Fact::tracks(ty) {
                continue;
            }
            let slot = self.slot(b, k);
            let j = &mut self.joined[slot];
            let (first, mut fact) = (j.forward, j.forward);
            if header {
                fact = fact.join(&std::mem::replace(&mut j.back, Fact::EMPTY));
                if !self.apply {
                    let old = j.header;
                    if !old.is_empty() {
                        fact = grow(&self.steps, p, ty, &old, &fact, j.grown, pass);
                        fact = self.within_reach(dwindles, k, &first, ty, fact);
                        let j = &mut self.joined[slot];
                        j.grown += (fact != old) as u8;
                    } else if pass == 0 {
                        j.trend |= if ty.is_int() && ty.scalar_bits() >= 32 && j.init.is_some() && j.trend == 0 { FALLS | FALLS << 1 | RISES | RISES << 1 } else { 0 };
                    }
                    self.joined[slot].header = fact;
                } else {
                    fact = self.within_reach(dwindles, k, &first, ty, fact);
                }
            }
            self.at[p.0 as usize] = if fact.is_empty() { Fact::top(ty) } else { fact };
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
        if !self.apply {
            if self.facts_of(b) {
                self.leave(b, pass);
            }
            return;
        }
        for k in 0..self.f.blocks[b].params.len() {
            self.tell(self.f.blocks[b].params[k]);
        }
        let mut since = 0;
        for k in 0..self.f.blocks[b].insts.len() {
            let i = self.f.blocks[b].insts[k];
            let told = self.highest.is_some().then(|| self.f.insts[i].op);
            let goes_on = self.inst(i);
            if let Some(op) = told {
                self.tell(self.f.insts[i].first);
                match op {
                    Inst::Assume(c) => self.tell_what_holds(b, since, c),
                    Inst::Valid(..) => {}
                    _ if op.has_effect() => since = k + 1,
                    _ => {}
                }
            }
            if !goes_on {
                if !(k + 1 == self.f.blocks[b].insts.len() && self.f.blocks[b].term == Term::Unreachable) {
                    self.f.blocks[b].insts.truncate(k + 1);
                    self.f.blocks[b].term = Term::Unreachable;
                    self.cfg_changed = true;
                }
                return;
            }
        }
        self.leave(b, pass);
    }

    fn facts_of(&mut self, b: Block) -> bool {
        let (from, to) = self.repeats[b.0 as usize];
        if from != NIL {
            return (from..to).all(|k| self.inst(self.again[k as usize]));
        }
        let from = self.again.len();
        for k in 0..self.f.blocks[b].insts.len() {
            let i = self.f.blocks[b].insts[k];
            if !self.inst(i) {
                self.again.truncate(from);
                return false;
            }
            if self.follows_facts(i) {
                self.again.push(i);
            }
        }
        self.repeats[b.0 as usize] = (from as u32, self.again.len() as u32);
        true
    }

    fn follows_facts(&self, i: InstId) -> bool {
        let node = self.f.insts[i];
        match node.op {
            Inst::Check(..) | Inst::Assume(_) | Inst::Valid(..) => true,
            Inst::Bin(..) | Inst::Un(..) | Inst::Cast(..) | Inst::Select(..) | Inst::Ck(..) | Inst::Ovf(..) | Inst::Cmp(..) | Inst::Digest(..) => node.results().any(|r| Fact::tracks(self.f.ty(r))),
            _ => false,
        }
    }

    fn bounded(&mut self, b: Block) {
        let mut next = self.bound_heads[b.0 as usize];
        while next != NIL {
            let (k, bound) = (next as usize, self.bounds[next as usize]);
            next = bound.next;
            let Joined { init, trend, .. } = self.joined[self.slot(b, bound.index as usize)];
            let limit = match self.partner(b, bound.limit) {
                Some(k) => {
                    let Joined { init, trend, .. } = self.joined[self.slot(b, k)];
                    if trend == MIXED { Value::NONE } else { init }
                }
                None => bound.limit,
            };
            if bound.holds && !self.apply && (init.is_none() || limit.is_none() || trend == MIXED || !self.prove(init, limit, bound.slack, bound.signed)) {
                self.bounds[k].holds = false;
                self.disturbed = true;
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

    fn tell_what_holds(&mut self, b: Block, since: usize, c: Value) {
        if self.highest.is_none() {
            return;
        }
        if let Some(Inst::Cmp(_, x, _)) = self.f.def_inst(c) {
            let known = match self.f.values[x].def {
                Def::Param(home, _) => home == b && since == 0,
                Def::Inst(i, _) => self.f.blocks[b].insts[since..].contains(&i),
            };
            if known {
                self.tell(x);
            }
        }
    }
    fn tell(&mut self, v: Value) {
        if let Some(of_v) = self.highest.as_mut().and_then(|h| h.get_mut(v.0 as usize)) {
            *of_v = self.at[v.0 as usize].umax;
        }
    }
    fn fact(&self, v: Value) -> Fact {
        self.at[v.0 as usize]
    }
    fn fact_of_cast(&self, v: Value) -> Fact {
        let (ty, held) = (self.f.ty(v), self.fact(v));
        match self.f.def_inst(v) {
            Some(op @ Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, x)) if Fact::tracks(self.f.ty(x)) => {
                let both = held.meet(&transfer(self.f, &op, ty, |v| self.at[v.0 as usize]), ty);
                if both.is_empty() { held } else { both }
            }
            _ => held,
        }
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
                let held = tables::held(self.cx, self.f, &op, &mut self.tables, |v| tables::lasting(self.f, v));
                let fact = match held {
                    Some(fact) => fact,
                    None if k == 1 && !matches!(op, Inst::Ovf(..)) => Fact::top(ty),
                    None => transfer(self.f, &op, ty, |v| self.at[v.0 as usize]),
                };
                self.at[r.0 as usize] = if fact.is_empty() { Fact::top(ty) } else { fact };
            }
        }
        if let Inst::Bin(BinOp::Sub, a, b) = op
            && self.highest.is_some()
            && self.apply
            && self.fact(node.first).umax > self.fact(a).umax
            && self.prove(b, a, 0, false)
        {
            let most = self.fact(a);
            self.refine(node.first, Cc::Ule, &most);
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
            Inst::Valid(p, n, size) => {
                let room = if self.f.ty(p) == Type::PTR32 { u32::MAX as u64 } else { i64::MAX as u64 };
                self.refine(n, Cc::Ule, &Fact::constant(Type::I64, room / size as u64))
            }
            Inst::Ck(o, a, b) if self.apply => {
                let ty = self.f.ty(a);
                let safe = Fact::overflows(o, ty, &self.fact(a), &self.fact(b)) == Some(false) || o == CkOp::USub && self.prove(b, a, 0, false) || self.is_a_part_times_its_divisor(o, a, b);
                if safe {
                    self.f.insts[i].op = Inst::Bin(o.wrapping(), a, b);
                    self.changed = true;
                }
                true
            }
            Inst::Cast(CastOp::UiToFp, to, a) if self.apply && self.f.ty(a) == Type::I64 && self.fact(a).nonnegative() => {
                self.f.insts[i].op = Inst::Cast(CastOp::SiToFp, to, a);
                self.changed = true;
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

    fn is_a_part_times_its_divisor(&self, o: CkOp, a: Value, b: Value) -> bool {
        let div = match o {
            CkOp::UMul => BinOp::UDiv,
            CkOp::SMul => BinOp::SDiv,
            _ => return false,
        };
        [(a, b), (b, a)].iter().any(|(part, by)| matches!(self.f.def_inst(*part), Some(Inst::Bin(d, _, c)) if d == div && c == *by))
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
        let again = self.cfg.place(from) >= self.cfg.place(b);
        if again {
            if self.looped.insert(b.0 as usize) && !self.apply {
                self.disturbed = true;
            }
        } else {
            self.reached.insert(b.0 as usize);
        }
        if again && !self.apply && let Some(h) = self.dwindling.find(b) {
            self.dwindling.goes_round(h, &self.f.vals[t.args], self.f, &self.at);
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
                    match self.partner(b, bound.limit) {
                        Some(k) => k >= lead && self.prove(a, self.f.vals[t.args][k - lead], bound.slack, bound.signed),
                        None => a == self.f.blocks[b].params[bound.index as usize] || self.prove(a, bound.limit, bound.slack, bound.signed),
                    }
                };
                if !kept {
                    self.bounds[k].holds = false;
                    self.disturbed = true;
                }
            }
        }
        for k in 0..n {
            let p = self.f.blocks[b].params[k];
            let (i, ty) = (self.slot(b, k), self.f.ty(p));
            if !Fact::tracks(ty) {
                continue;
            }
            if k < lead {
                debug_assert!(call);
                let into = if again { &mut self.joined[i].back } else { &mut self.joined[i].forward };
                *into = Fact::top(ty);
                self.mix(i);
                continue;
            }
            let a = self.f.vals[t.args][k - lead];
            let fact = self.fact_of_cast(a);
            let into = if again { &mut self.joined[i].back } else { &mut self.joined[i].forward };
            *into = into.join(&fact);
            if !again {
                let known = &mut self.joined[i].init;
                if known.is_none() {
                    *known = a;
                } else if *known != a {
                    self.mix(i);
                }
            } else if !self.apply && a != p {
                if pass == 0 {
                    self.suggest(b, k, a, t.args);
                }
                for signed in [false, true] {
                    for (bit, x, y) in [(FALLS << signed as u8, a, p), (RISES << signed as u8, p, a)] {
                        if self.joined[i].trend & bit != 0 && !self.prove(x, y, 0, signed) {
                            self.joined[i].trend &= !bit;
                            self.disturbed = true;
                        }
                    }
                }
            }
        }
    }
    fn partner(&self, b: Block, limit: Value) -> Option<usize> {
        match self.f.values[limit].def {
            Def::Param(home, k) if home == b => Some(k as usize),
            _ => None,
        }
    }
    fn suggest(&mut self, b: Block, index: usize, a: Value, args: List<Value>) {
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
                let params = &self.f.blocks[b].params;
                let limit = match self.f.vals[args].iter().position(|x| *x == k.other) {
                    Some(at) => Some(params[params.len() - args.len() + at]),
                    None => (home != b && self.cfg.dominates(home, b)).then_some(k.other),
                };
                if let Some(limit) = limit {
                    self.bounds.push(Bound { next: self.bound_heads[b.0 as usize], index: index as u32, limit, slack: k.slack, signed, holds: true });
                    self.bound_heads[b.0 as usize] = self.bounds.len() as u32 - 1;
                    self.disturbed = true;
                }
            }
        }
    }
    fn mix(&mut self, i: usize) {
        if self.joined[i].trend != MIXED {
            self.joined[i].trend = MIXED;
            self.disturbed = true;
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
            if let Some(Inst::Bin(BinOp::And, x, k)) = self.f.def_inst(v)
                && let Some(k) = self.f.as_iconst(k)
                && let (zeros, ones) = (new.zeros & k as u64, new.ones & k as u64)
                && zeros | ones != 0
            {
                let inner = self.fact(x).meet(&Fact::bits(ty, zeros, ones), ty);
                if inner.is_empty() {
                    return false;
                }
                self.set(x, inner);
            }
            if let Some(Inst::Cast(CastOp::Zext, _, x)) = self.f.def_inst(v) {
                let from = self.f.ty(x);
                if new.umax <= fold::mask(from.scalar_bits()) {
                    let inner = self.fact(x).meet(&Fact::unsigned(from, new.umin, new.umax), from);
                    if !inner.is_empty() {
                        self.set(x, inner);
                    }
                }
            }
            return self.refine_operands(v, &new);
        }
        true
    }

    fn refine_operands(&mut self, v: Value, of_v: &Fact) -> bool {
        if let Some(Inst::Bin(BinOp::USubSat, a, b)) = self.f.def_inst(v) {
            return of_v.umin == 0 || self.leaves(a, b, of_v.umin);
        }
        let Some(op @ (Inst::Bin(BinOp::Add | BinOp::Sub, ..) | Inst::Ck(CkOp::UAdd | CkOp::USub, ..))) = self.f.def_inst(v) else { return true };
        let ty = self.f.ty(v);
        let Some((o, a, b)) = self.exact(&op, false, 0) else { return true };
        let (of_a, of_b) = (self.fact(a), self.fact(b));
        let ((least_a, most_a), (least_b, most_b)) = if o == BinOp::Sub {
            let least = of_a.umin.saturating_sub(of_v.umax);
            ((of_v.umin.saturating_add(of_b.umin), of_v.umax.saturating_add(of_b.umax)), (least, of_a.umax.saturating_sub(of_v.umin)))
        } else {
            let left = |other: &Fact| (of_v.umin.saturating_sub(other.umax), of_v.umax.saturating_sub(other.umin));
            (left(&of_b), left(&of_a))
        };
        let whole = fold::mask(ty.scalar_bits());
        [(a, of_a, least_a, most_a), (b, of_b, least_b, most_b)].into_iter().all(|(x, held, least, most)| {
            let most = most.min(whole);
            least <= held.umin && most >= held.umax || least <= whole && self.refine(x, Cc::Uge, &Fact::constant(ty, least)) && self.refine(x, Cc::Ule, &Fact::constant(ty, most))
        })
    }

    fn leaves(&mut self, whole: Value, part: Value, least: u64) -> bool {
        let ty = self.f.ty(whole);
        let (of_whole, of_part) = (self.fact(whole), self.fact(part));
        let (Some(low), Some(high)) = (of_part.umin.checked_add(least), of_whole.umax.checked_sub(least)) else { return false };
        if low > of_whole.umax || !self.refine(whole, Cc::Uge, &Fact::constant(ty, low)) || !self.refine(part, Cc::Ule, &Fact::constant(ty, high)) {
            return false;
        }
        self.order(part, whole, -(least as i128), false);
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

    fn base(&mut self, v: Value, signed: bool) -> (Value, i128) {
        let Some(op) = self.f.def_inst(v) else { return (v, 0) };
        if let Some((x, by)) = self.lowered(&op, signed) {
            return (x, -by);
        }
        match self.exact(&op, signed, 0) {
            Some((o, x, k)) if self.f.as_iconst(k).is_some() => (x, if o == BinOp::Sub { -self.low(k, signed) } else { self.low(k, signed) }),
            _ => (v, 0),
        }
    }

    fn is_fixed(&self, v: Value) -> bool {
        self.f.def_inst(v).is_some_and(|o| o.is_const())
    }

    fn link(&mut self, lo: Value, hi: Value, slack: i128, signed: bool) {
        if lo == hi || self.is_fixed(lo) || self.is_fixed(hi) {
            return;
        }
        for (v, other, up) in [(lo, hi, 0), (hi, lo, 1)] {
            let h = v.0 * 4 + up * 2 + signed as u32;
            self.head_undo.push((h, self.heads[h as usize]));
            self.links.push(Link { other, slack, next: self.heads[h as usize] });
            self.heads[h as usize] = self.links.len() as u32 - 1;
        }
    }

    fn order(&mut self, lo: Value, hi: Value, slack: i128, signed: bool) {
        if self.is_fixed(lo) || self.is_fixed(hi) {
            return;
        }
        let both = self.fact(lo).nonnegative() && self.fact(hi).nonnegative();
        for signed in if both { &[false, true][..] } else if signed { &[true][..] } else { &[false][..] } {
            self.link(lo, hi, slack, *signed);
            if !self.apply {
                continue;
            }
            let ((low, above_low), (high, above_high)) = (self.base(lo, *signed), self.base(hi, *signed));
            if (low, high) != (lo, hi) {
                self.link(low, high, slack + above_high - above_low, *signed);
            }
        }
    }

    fn relate(&mut self, cc: Cc, a: Value, b: Value) {
        let both = self.fact(a).nonnegative() && self.fact(b).nonnegative();
        let mut add = |lo: Value, hi: Value, slack: i128, signed: bool| self.order(lo, hi, slack, signed);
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
        (self.budget, self.links_left) = (BUDGET, MOST_LINKS);
        if self.below(a, b, slack, signed, DEPTH) {
            return true;
        }
        (self.budget, self.links_left) = (BUDGET, MOST_LINKS);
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
            while l != NIL && self.links_left > 0 {
                self.links_left -= 1;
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
        if let Def::Param(d, k) = self.f.values[a].def {
            let Joined { init, trend, .. } = self.joined[self.slot(d, k as usize)];
            return trend & FALLS << signed as u8 != 0 && init.is_some() && self.below(init, b, slack, signed, depth);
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
        (self.budget, self.links_left) = (BUDGET, MOST_LINKS);
        let (o, high, l) = self.exact(&op, false, DEPTH)?;
        (o == BinOp::Sub && by >= 1 && l == low).then(|| (high, self.prove(low, high, -1, false)))
    }

    fn descend(&mut self, a: Value, b: Value, slack: i128, signed: bool, depth: u32) -> bool {
        if let Def::Param(d, k) = self.f.values[b].def {
            let Joined { init, trend, .. } = self.joined[self.slot(d, k as usize)];
            return trend & RISES << signed as u8 != 0 && init.is_some() && self.below(a, init, slack, signed, depth);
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
        rename(f, &cfg.rpo, &repl);
        if cfg_changed { Change::Cfg } else { Change::insts(changed || !repl.is_empty()) }
    }
}
