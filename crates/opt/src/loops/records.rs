use super::alias::{Alias, Effect, effect_of};
use super::edit::*;
use super::known::Known;
use super::scev::*;
use crate::clone::Cloner;
use crate::vec::Costs;
use dream_base::{FxHashSet, Span};
use dream_cpu::Cpu;
use dream_ir::cfg::LoopId;
use dream_ir::*;

const CHUNK: i64 = 128;
const MIN_CHUNKS: i64 = 2;
const MAX_SIZE: usize = 48;
const MAX_BLOCKS: usize = 8;
const MAX_DEPTH: u32 = 12;
const SHORT_TRIP: u64 = 32;

#[derive(Clone, Copy)]
struct Update {
    param: usize,
    new: Value,
    value: Value,
}

#[derive(Clone)]
struct Records {
    happens: Happens,
    updates: Vec<Update>,
}

#[derive(Clone, Copy, PartialEq)]
enum Happens {
    When(Value, bool),
    Exceeds(Than, Value, Value),
}

#[derive(Clone, Copy, PartialEq)]
enum Than {
    Number(Cc),
    Float(Fcc),
}
impl Than {
    fn compare(self, x: Value, y: Value) -> Inst {
        match self {
            Than::Number(cc) => Inst::Cmp(cc, x, y),
            Than::Float(cc) => Inst::Fcmp(cc, x, y),
        }
    }
    fn swap(self) -> Than {
        match self {
            Than::Number(cc) => Than::Number(cc.swap()),
            Than::Float(cc) => Than::Float(match cc {
                Fcc::Lt => Fcc::Gt,
                Fcc::Le => Fcc::Ge,
                Fcc::Gt => Fcc::Lt,
                Fcc::Ge => Fcc::Le,
                cc => cc,
            }),
        }
    }
}

fn compared(op: Inst) -> Option<(Value, Value)> {
    match op {
        Inst::Cmp(cc, a, b) if !matches!(cc, Cc::Eq | Cc::Ne) => Some((a, b)),
        Inst::Fcmp(cc, a, b) if matches!(cc, Fcc::Lt | Fcc::Le | Fcc::Gt | Fcc::Ge) => Some((a, b)),
        _ => None,
    }
}

struct Look<'a> {
    f: &'a Function,
    n: &'a Nest,
    l: LoopId,
    params: &'a [Value],
}

impl Look<'_> {
    fn inside(&self, v: Value) -> bool {
        self.n.defined_in(self.l, v)
    }
    fn reads(&self, v: Value, which: &dyn Fn(Value) -> bool, depth: u32) -> bool {
        if which(v) {
            return true;
        }
        if !self.inside(v) {
            return false;
        }
        match self.f.values[v].def {
            Def::Param(b, _) => b != self.n.loops.loops[self.l].header,
            Def::Inst(i, _) => {
                if depth > MAX_DEPTH {
                    return true;
                }
                let mut found = false;
                self.f.operands(&self.f.insts[i].op, |x| found = found || self.reads(x, which, depth + 1));
                found
            }
        }
    }
    fn renewed(&self, fresh: Value, held: Value, pairs: &[(Value, Value)], depth: u32) -> bool {
        if let Some(p) = pairs.iter().find(|p| p.0 == held) {
            return p.1 == fresh;
        }
        if fresh == held {
            return !self.reads(held, &|v| pairs.iter().any(|p| p.0 == v), 0);
        }
        let (Some(x), Some(y)) = (self.f.def_inst(fresh), self.f.def_inst(held)) else { return false };
        if depth > 4 || !(x.is_pure() || matches!(x, Inst::Load(_, _, _, m) if !m.has(Mem::VOLATILE))) {
            return false;
        }
        let blank = |mut op: Inst| {
            visit_direct(&mut op, |v| *v = Value::NONE);
            if let Inst::Load(_, _, _, m) = &mut op {
                *m = Mem { align_log2: 0, flags: 0, alias: AliasId::NONE };
            }
            op
        };
        if blank(x) != blank(y) {
            return false;
        }
        let list = |op: &Inst| {
            let mut v = vec![];
            self.f.operands(op, |x| v.push(x));
            v
        };
        let (a, b) = (list(&x), list(&y));
        a.len() == b.len() && a.iter().zip(&b).all(|(p, q)| self.renewed(*p, *q, pairs, depth + 1))
    }
    fn is_record(&self, c: Value, pairs: &[(Value, Value)]) -> bool {
        let Some((a, b)) = self.f.def_inst(c).and_then(compared) else { return false };
        let held = |v: Value| self.reads(v, &|x| pairs.iter().any(|p| p.0 == x), 0);
        pairs.iter().all(|p| !held(p.1)) && (held(b) && !held(a) && self.renewed(a, b, pairs, 0) || held(a) && !held(b) && self.renewed(b, a, pairs, 0))
    }
    fn updates(&self, next: &[Value]) -> Option<Records> {
        let mut found: Option<Records> = None;
        for (k, v) in next.iter().enumerate() {
            if !self.inside(*v) || self.f.ty(*v).is_vector() {
                continue;
            }
            let p = self.params[k];
            let (happens, new) = match self.f.values[*v].def {
                Def::Inst(at, 0) => match self.f.insts[at].op {
                    Inst::Select(c, x, y) if y == p && x != p => (Happens::When(c, true), x),
                    Inst::Select(c, x, y) if x == p && y != p => (Happens::When(c, false), y),
                    Inst::Bin(op @ (BinOp::SMax | BinOp::SMin | BinOp::UMax | BinOp::UMin), a, b) if a == p || b == p => {
                        let x = if a == p { b } else { a };
                        let cc = match op {
                            BinOp::SMax => Cc::Sgt,
                            BinOp::SMin => Cc::Slt,
                            BinOp::UMax => Cc::Ugt,
                            _ => Cc::Ult,
                        };
                        (Happens::Exceeds(Than::Number(cc), x, p), x)
                    }
                    Inst::Bin(BinOp::FMax, x, b) if b == p => (Happens::Exceeds(Than::Float(Fcc::Gt), x, p), x),
                    Inst::Bin(BinOp::FMin, x, b) if b == p => (Happens::Exceeds(Than::Float(Fcc::Lt), x, p), x),
                    _ => continue,
                },
                Def::Param(b, k) if b != self.n.loops.loops[self.l].header => match self.chosen(b, k as usize, p) {
                    Some(x) => x,
                    None => continue,
                },
                _ => continue,
            };
            let u = Update { param: k, new, value: *v };
            match &mut found {
                None => found = Some(Records { happens, updates: vec![u] }),
                Some(r) if r.happens == happens => r.updates.push(u),
                Some(r) if self.agrees(r.happens, happens) => {
                    if matches!(happens, Happens::When(..)) {
                        r.happens = happens;
                    }
                    r.updates.push(u);
                }
                _ => return None,
            }
        }
        let r = found?;
        let pairs: Vec<(Value, Value)> = r.updates.iter().map(|u| (self.params[u.param], u.new)).collect();
        let held = |v: Value| self.reads(v, &|x| pairs.iter().any(|p| p.0 == x), 0);
        let fits = match r.happens {
            Happens::When(c, _) => self.is_record(c, &pairs),
            Happens::Exceeds(_, x, _) => !held(x) && pairs.iter().all(|p| !held(p.1)),
        };
        fits.then_some(r)
    }
    fn chosen(&self, meets: Block, k: usize, p: Value) -> Option<(Happens, Value)> {
        let decides = self.n.cfg.idom[meets];
        if decides.is_none() {
            return None;
        }
        let Term::Br { cond, then, els, .. } = self.f.blocks[decides].term else { return None };
        let arrives = |t: Target| {
            if t.block == meets {
                return Some(self.f.vals[t.args][k]);
            }
            match self.f.blocks[t.block].term {
                Term::Jump(j) if j.block == meets && self.n.cfg.preds[t.block] == [decides] => Some(self.f.vals[j.args][k]),
                _ => None,
            }
        };
        if self.n.cfg.preds[meets].len() != 2 {
            return None;
        }
        match (arrives(then)?, arrives(els)?) {
            (x, y) if y == p && x != p => Some((Happens::When(cond, true), x)),
            (x, y) if x == p && y != p => Some((Happens::When(cond, false), y)),
            _ => None,
        }
    }
    fn agrees(&self, a: Happens, b: Happens) -> bool {
        let compares = |h: Happens| match h {
            Happens::When(c, true) => match self.f.def_inst(c) {
                Some(Inst::Cmp(cc, x, y)) => Some((Than::Number(cc), x, y)),
                Some(Inst::Fcmp(cc, x, y)) => Some((Than::Float(cc), x, y)),
                _ => None,
            },
            Happens::When(_, false) => None,
            Happens::Exceeds(cc, x, y) => Some((cc, x, y)),
        };
        let strict = |than: Than| match than {
            Than::Number(Cc::Sle) => Than::Number(Cc::Slt),
            Than::Number(Cc::Sge) => Than::Number(Cc::Sgt),
            Than::Number(Cc::Ule) => Than::Number(Cc::Ult),
            Than::Number(Cc::Uge) => Than::Number(Cc::Ugt),
            _ => than,
        };
        let same = |c: Than, d: Than| c == d || (matches!(a, Happens::Exceeds(..)) || matches!(b, Happens::Exceeds(..))) && strict(c) == strict(d);
        matches!((compares(a), compares(b)), (Some((c, x, y)), Some((d, u, v))) if same(c, d) && x == u && y == v || same(c, d.swap()) && x == v && y == u)
    }
}

pub fn chunk(f: &mut Function, k: &mut Known, m: &Module, cpu: &Cpu) -> bool {
    let n = k.nest(f);
    let look = |l: LoopId| {
        let shape = n.shape[l].as_ref().filter(|x| x.innermost)?;
        Look { f, n: &n, l, params: &f.blocks[shape.header].params }.updates(edge_args(f, shape.latch, shape.header))
    };
    let found: Vec<(LoopId, Records)> = n.loops.loops.ids().filter_map(|l| Some((l, look(l)?))).collect();
    if found.is_empty() {
        return false;
    }
    let mut work: Vec<Plan> = {
        let mut s = Scev::new(f, &n);
        let mut alias = Alias::new(f, &n, m);
        found.into_iter().filter_map(|(l, r)| plan(&mut s, &mut alias, l, r)).collect()
    };
    if !work.is_empty() {
        let mut costs = Costs::new(f, n.clone(), m);
        work.retain(|p| costs.cycles(cpu, p.shape.header).is_none());
    }
    let mut changed = false;
    for mut p in work {
        loop {
            let mut trial = f.clone();
            let (check, replay) = build(&mut trial, &n, &p);
            let mut costs = Costs::new(&trial, Known::default().nest(&trial), m);
            let mut wide = |b: Block| costs.cycles(cpu, b).is_some();
            let checked = wide(check);
            if checked && p.fold.is_some() && !wide(replay) {
                p.fold = None;
                continue;
            }
            if checked {
                *f = trial;
                changed = true;
            }
            break;
        }
    }
    if changed {
        k.blocks();
        super::canon::simplify(f, k);
    }
    changed
}

#[derive(Clone)]
struct Fold {
    cc: Cc,
    key: Value,
    keys: Vec<InstId>,
    places: Vec<InstId>,
}

struct Plan {
    l: LoopId,
    shape: LoopShape,
    trip: Trip,
    records: Records,
    steady: Vec<(usize, i64)>,
    slice: Vec<InstId>,
    fold: Option<Fold>,
    quiet: bool,
    resumed: Option<(usize, Cc, Value)>,
}

fn plan(s: &mut Scev, alias: &mut Alias, l: LoopId, records: Records) -> Option<Plan> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].clone().filter(|x| x.innermost && !n.cold.contains(x.header.0 as usize))?;
    let blocks = &n.loops.loops[l].blocks;
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if size > MAX_SIZE || blocks.len() > MAX_BLOCKS || shape.exits.len() != 1 || shape.exits[0].0 != shape.latch {
        return None;
    }
    let params = &f.blocks[shape.header].params;
    let next = edge_args(f, shape.latch, shape.header);
    let look = Look { f, n, l, params };
    s.focus(l);
    let trip = s.exit_trip(l, shape.latch)?;
    if trip.known.is_some_and(|k| k < (CHUNK * MIN_CHUNKS) as u64) {
        return None;
    }
    let steady: Vec<(usize, i64)> = (0..params.len())
        .filter_map(|k| match f.def_inst(next[k])? {
            Inst::Bin(BinOp::Add, p, d) if p == params[k] && f.ty(p).is_int() => Some((k, f.as_iconst(d)?)),
            Inst::Bin(BinOp::Sub, p, d) if p == params[k] && f.ty(p).is_int() => Some((k, f.as_iconst(d)?.wrapping_neg())),
            _ => None,
        })
        .collect();
    let mut stores = vec![];
    alias.depth = n.loops.loops[l].depth;
    for b in blocks {
        if matches!(f.blocks[*b].term, Term::Invoke { .. }) {
            return None;
        }
        for i in &f.blocks[*b].insts {
            let op = f.insts[*i].op;
            match effect_of(f, &op) {
                Effect::Opaque => return None,
                Effect::Access(list) => stores.extend(list.iter().flatten().filter(|a| a.write).map(|a| alias.loc(s, a))),
                Effect::None if op.is_pure() || matches!(op, Inst::Valid(..) | Inst::Assume(_) | Inst::Prefetch(_)) => {}
                Effect::None => return None,
            }
        }
    }
    let seeds = match records.happens {
        Happens::When(c, _) => vec![c],
        Happens::Exceeds(_, x, y) => vec![x, y],
    };
    let needed = |seeds: Vec<Value>, held: bool| {
        let mut wanted: FxHashSet<InstId> = FxHashSet::default();
        let mut work = seeds;
        while let Some(v) = work.pop() {
            if !n.defined_in(l, v) {
                continue;
            }
            match f.values[v].def {
                Def::Param(b, k) => {
                    let k = k as usize;
                    if b != shape.header || !steady.iter().any(|x| x.0 == k) && !(held && records.updates.iter().any(|u| u.param == k)) {
                        return None;
                    }
                }
                Def::Inst(i, _) => {
                    if wanted.insert(i) {
                        f.operands(&f.insts[i].op, |x| work.push(x));
                    }
                }
            }
        }
        Some(wanted)
    };
    let wanted = needed(seeds, true)?;
    let record = |v: Value| records.updates.iter().any(|u| params[u.param] == v);
    let moving = |v: Value| steady.iter().any(|x| params[x.0] == v);
    let mut slice = vec![];
    for b in n.cfg.rpo.iter().filter(|b| n.loops.contains(l, **b)) {
        for &i in f.blocks[*b].insts.iter().filter(|i| wanted.contains(i)) {
            let op = f.insts[i].op;
            match op {
                Inst::Load(_, ptr, _, mem) => {
                    if mem.has(Mem::VOLATILE) || !n.cfg.dominates(*b, shape.latch) || look.reads(ptr, &record, 0) && look.reads(ptr, &moving, 0) {
                        return None;
                    }
                    let Effect::Access([Some(a), _]) = effect_of(f, &op) else { return None };
                    let read = alias.loc(s, &a);
                    if !stores.iter().all(|x| alias.never_overlap(f, x, &read)) {
                        return None;
                    }
                }
                op if op.is_pure() && !op.may_ub() => {}
                _ => return None,
            }
            slice.push(i);
        }
    }
    let quiet = stores.is_empty() && (0..params.len()).all(|k| steady.iter().any(|x| x.0 == k) || records.updates.iter().any(|u| u.param == k) || next[k] == params[k]);
    let resumed = s.resumption(l);
    let fold = quiet.then(|| compared_key(f, &records, |v| look.reads(v, &record, 0))).flatten().and_then(|(cc, key)| {
        let wanted = needed(records.updates.iter().map(|u| u.new).collect(), false)?;
        let compared = needed(vec![key], false)?;
        let keys: Vec<InstId> = slice.iter().filter(|i| compared.contains(i)).copied().collect();
        let order = n.cfg.rpo.iter().filter(|b| n.loops.contains(l, **b)).flat_map(|b| &f.blocks[*b].insts);
        let places: Vec<InstId> = order.filter(|i| wanted.contains(i)).copied().collect();
        let plain = |i: &InstId| matches!(f.insts[*i].op, Inst::Load(_, _, _, m) if !m.has(Mem::VOLATILE)) || f.insts[*i].op.is_pure();
        places.iter().all(plain).then_some(Fold { cc, key, keys, places })
    });
    Some(Plan { l, shape, trip, records, steady, slice, fold, quiet, resumed })
}

fn compared_key(f: &Function, records: &Records, held: impl Fn(Value) -> bool) -> Option<(Cc, Value)> {
    let (cc, x, y) = match records.happens {
        Happens::When(c, truth) => match f.def_inst(c)? {
            Inst::Cmp(cc, x, y) => (if truth { cc } else { cc.negate() }, x, y),
            _ => return None,
        },
        Happens::Exceeds(Than::Number(cc), x, y) => (cc, x, y),
        Happens::Exceeds(..) => return None,
    };
    let ty = f.ty(x);
    let fits = ty.is_int() && !ty.is_vector() && matches!(ty.scalar_bits(), 8 | 16 | 32);
    fits.then(|| if held(y) { (cc, x) } else { (cc.swap(), y) })
}

fn lift_constants(f: &mut Function, body: Block, before: Block) {
    let all = std::mem::take(&mut f.blocks[body].insts);
    let (fixed, rest): (Vec<InstId>, Vec<InstId>) = all.into_iter().partition(|i| matches!(f.insts[*i].op, Inst::Iconst(..)));
    f.blocks[body].insts = rest;
    f.blocks[before].insts.splice(0..0, fixed);
}

fn copied(f: &mut Function, c: &mut Cloner, i: InstId, to: Block) {
    let i = c.inst(f, i);
    if let Inst::Load(_, _, _, m) = &mut f.insts[i].op {
        *m = Mem { flags: 0, alias: AliasId::NONE, ..*m };
    }
    f.blocks[to].insts.push(i);
}

fn folded(f: &mut Function, p: &Plan, fold: &Fold, params: &[Value], at: &[Value], join: Block, span: Span) -> (Block, Block) {
    let (body, moving) = like(f, &p.steady.iter().map(|x| params[x.0]).collect::<Vec<_>>());
    let small = f.ty(fold.key);
    let wide = if small.scalar_bits() == 32 { Type::I64 } else { Type::I32 };
    let half = wide.scalar_bits() as i64 / 2;
    let signed = matches!(fold.cc, Cc::Slt | Cc::Sle | Cc::Sgt | Cc::Sge);
    let least = matches!(fold.cc, Cc::Slt | Cc::Sle | Cc::Ult | Cc::Ule);
    let first = matches!(fold.cc, Cc::Slt | Cc::Ult | Cc::Sgt | Cc::Ugt);
    let best = f.add_param(body, wide);
    let k = f.add_param(body, Type::I64);
    let mut c = Cloner::default();
    p.steady.iter().zip(&moving).for_each(|(x, v)| c.vals.set(params[x.0], *v));
    for i in &fold.keys {
        copied(f, &mut c, *i, body);
    }
    let mut e = Emit::new(f, span);
    let key = e.cast(if signed { CastOp::Sext } else { CastOp::Zext }, wide, c.vals.get(fold.key));
    let high = e.bini(BinOp::Shl, key, half);
    let low = if first == least { k } else { e.bini(BinOp::Xor, k, CHUNK - 1) };
    let low = if wide == Type::I64 { low } else { e.cast(CastOp::Trunc, wide, low) };
    let both = e.bin(BinOp::Or, high, low);
    let op = match (signed, least) {
        (true, true) => BinOp::SMin,
        (true, false) => BinOp::SMax,
        (false, true) => BinOp::UMin,
        (false, false) => BinOp::UMax,
    };
    let better = e.bin(op, best, both);
    let mut again: Vec<Value> = p.steady.iter().zip(&moving).map(|(x, v)| e.bini(BinOp::Add, *v, x.1)).collect();
    let next = e.bini(BinOp::Add, k, 1);
    again.extend([better, next]);
    let limit = e.iconst(Type::I64, CHUNK);
    let more = e.cmp(Cc::Ult, next, limit);
    let done = e.f.add_block();
    let (then, els) = (e.target(body, &again), e.target(done, &[]));
    e.append_to(body);
    f.blocks[body].term = Term::Br { cond: more, then, els, hint: Hint::Likely };

    let mut e = Emit::new(f, span);
    let top = 1i64 << (wide.scalar_bits() - 1);
    let worst = match op {
        BinOp::SMin => top.wrapping_sub(1),
        BinOp::SMax => top,
        BinOp::UMin => -1,
        _ => 0,
    };
    let worst = if wide == Type::I32 { worst as i32 as i64 } else { worst };
    let (worst, zero) = (e.iconst(wide, worst), e.iconst(Type::I64, 0));
    let mut start: Vec<Value> = p.steady.iter().map(|x| at[x.0]).collect();
    start.extend([worst, zero]);
    let into = e.target(body, &start);
    let enter = e.f.add_block();
    e.append_to(enter);
    f.blocks[enter].term = Term::Jump(into);
    lift_constants(f, body, enter);

    let mut e = Emit::new(f, span);
    let place = if wide == Type::I64 { better } else { e.cast(CastOp::Zext, Type::I64, better) };
    let place = e.bini(BinOp::And, place, CHUNK - 1);
    let place = if first == least { place } else { e.bini(BinOp::Xor, place, CHUNK - 1) };
    let mut c = Cloner::default();
    for x in &p.steady {
        let by = e.bini(BinOp::Mul, place, x.1);
        let ty = e.f.ty(at[x.0]);
        let by = if ty == Type::I64 { by } else { e.cast(CastOp::Trunc, ty, by) };
        let there = e.bin(BinOp::Add, at[x.0], by);
        c.vals.set(params[x.0], there);
    }
    e.append_to(done);
    for i in &fold.places {
        copied(f, &mut c, *i, done);
    }
    let mut e = Emit::new(f, span);
    let moved: Vec<Value> = (0..at.len())
        .map(|k| match (p.steady.iter().find(|x| x.0 == k), p.records.updates.iter().find(|u| u.param == k)) {
            (Some(x), _) => e.bini(BinOp::Add, at[k], x.1.wrapping_mul(CHUNK)),
            (_, Some(u)) => c.vals.get(u.new),
            _ => at[k],
        })
        .collect();
    let t = e.target(join, &moved);
    e.append_to(done);
    f.blocks[done].term = Term::Jump(t);
    for b in [enter, body, done] {
        f.blocks[b].term_span = span;
    }
    (enter, body)
}

fn like(f: &mut Function, model: &[Value]) -> (Block, Vec<Value>) {
    let b = f.add_block();
    let params = model.iter().map(|v| f.add_param(b, f.ty(*v))).collect();
    (b, params)
}

fn counted(f: &mut Function, n: &Nest, p: &Plan, frozen: bool, join: Block, span: Span) -> Block {
    let mut c = Cloner::default();
    c.region(f, &n.loops.loops[p.l].blocks);
    let (header, latch) = (c.block(p.shape.header), c.block(p.shape.latch));
    if frozen {
        let mut held: Vec<(Value, Value)> = p.records.updates.iter().map(|u| (c.vals.get(u.value), f.blocks[header].params[u.param])).collect();
        if let Happens::When(v, truth) = p.records.happens {
            held.push((c.vals.get(v), insert_before(f, header, 0, Inst::Iconst(Type::B1, !truth as i64), span)));
        }
        let find = |v: Value| held.iter().find(|h| h.0 == v).map_or(v, |h| h.1);
        for b in c.blocks.values() {
            for i in f.blocks[*b].insts.clone() {
                f.map_operands(i, find);
            }
            f.map_term_operands(*b, find);
        }
    }
    let next = edge_args(f, latch, header).to_vec();
    let k = f.add_param(header, Type::I64);
    let mut e = Emit::new(f, span);
    let after = e.bini(BinOp::Add, k, 1);
    let limit = e.iconst(Type::I64, CHUNK);
    let more = e.cmp(Cc::Ult, after, limit);
    let again: Vec<Value> = next.iter().copied().chain([after]).collect();
    let (then, els) = (e.target(header, &again), e.target(join, &next));
    e.append_to(latch);
    f.blocks[latch].term = Term::Br { cond: more, then, els, hint: Hint::Likely };
    header
}

fn build(f: &mut Function, n: &Nest, p: &Plan) -> (Block, Block) {
    let sh = &p.shape;
    let depth = n.loops.loops[p.l].depth;
    f.alias.iter_mut().filter(|a| a.depth >= depth).for_each(|a| a.depth += 1);
    let span = f.blocks[sh.latch].term_span;
    let entry = edge_args(f, sh.pre, sh.header).to_vec();
    let params = f.blocks[sh.header].params.clone();
    let (outer, at) = like(f, &params);
    let left = f.add_param(outer, Type::I64);
    let (join, after) = like(f, &params);
    let (rest, last) = like(f, &params);
    let (check, moving) = like(f, &p.steady.iter().map(|x| params[x.0]).collect::<Vec<_>>());
    let mut c = Cloner::default();
    p.steady.iter().zip(&moving).for_each(|(x, v)| c.vals.set(params[x.0], *v));
    p.records.updates.iter().for_each(|u| c.vals.set(params[u.param], at[u.param]));
    for i in &p.slice {
        copied(f, &mut c, *i, check);
    }
    let key = match p.records.happens {
        Happens::When(c, _) => f.def_inst(c).and_then(compared).unwrap().0,
        Happens::Exceeds(_, x, _) => x,
    };
    let wide = match f.ty(key).scalar_bits() {
        8 => Type::I8,
        16 => Type::I16,
        32 => Type::I32,
        _ => Type::I64,
    };
    let any = f.add_param(check, wide);
    let k = f.add_param(check, Type::I64);
    let mut e = Emit::new(f, span);
    let hit = match p.records.happens {
        Happens::When(v, truth) => {
            let hit = e.cast(CastOp::Sext, wide, c.vals.get(v));
            if truth { hit } else { e.bini(BinOp::Xor, hit, -1) }
        }
        Happens::Exceeds(cc, x, y) => {
            let hit = e.ins(cc.compare(c.vals.get(x), c.vals.get(y)));
            e.cast(CastOp::Sext, wide, hit)
        }
    };
    let found = e.bin(BinOp::Or, any, hit);
    let mut again: Vec<Value> = p.steady.iter().zip(&moving).map(|(x, v)| e.bini(BinOp::Add, *v, x.1)).collect();
    let next = e.bini(BinOp::Add, k, 1);
    again.extend([found, next]);
    let limit = e.iconst(Type::I64, CHUNK);
    let more = e.cmp(Cc::Ult, next, limit);
    let decide = e.f.add_block();
    let (then, els) = (e.target(check, &again), e.target(decide, &[]));
    e.append_to(check);
    f.blocks[check].term = Term::Br { cond: more, then, els, hint: Hint::Likely };

    let mut e = Emit::new(f, span);
    let (none, zero) = (e.iconst(wide, 0), e.iconst(Type::I64, 0));
    let mut start: Vec<Value> = p.steady.iter().map(|x| at[x.0]).collect();
    start.extend([none, zero]);
    let into = e.target(check, &start);
    e.append_to(outer);
    f.blocks[outer].term = Term::Jump(into);
    lift_constants(f, check, outer);

    let begin: Vec<Value> = at.iter().copied().chain([zero]).collect();
    let (replay, args, fold) = match &p.fold {
        Some(x) => {
            let (enter, body) = folded(f, p, x, &params, &at, join, span);
            (enter, vec![], body)
        }
        None => {
            let header = counted(f, n, p, false, join, span);
            (header, begin.clone(), header)
        }
    };
    let calm = if p.quiet {
        let calm = f.add_block();
        let mut e = Emit::new(f, span);
        let moved: Vec<Value> = (0..at.len()).map(|k| p.steady.iter().find(|x| x.0 == k).map_or(at[k], |x| e.bini(BinOp::Add, at[k], x.1.wrapping_mul(CHUNK)))).collect();
        let t = e.target(join, &moved);
        e.append_to(calm);
        f.blocks[calm].term = Term::Jump(t);
        Target { block: calm, args: dream_base::List::EMPTY }
    } else {
        let header = counted(f, n, p, true, join, span);
        Target { block: header, args: f.vals.extend(begin.iter().copied()) }
    };
    let mut e = Emit::new(f, span);
    let hit = e.cmp(Cc::Ne, found, none);
    let then = e.target(replay, &args);
    e.append_to(decide);
    f.blocks[decide].term = Term::Br { cond: hit, then, els: calm, hint: Hint::None };

    let mut e = Emit::new(f, span);
    let fewer = e.bini(BinOp::Add, left, -CHUNK);
    let chunk = e.iconst(Type::I64, CHUNK);
    let more = e.cmp(Cc::Ugt, fewer, chunk);
    let onward: Vec<Value> = after.iter().copied().chain([fewer]).collect();
    let (then, els) = (e.target(outer, &onward), e.target(rest, &after));
    e.append_to(join);
    f.blocks[join].term = Term::Br { cond: more, then, els, hint: Hint::Likely };

    let onto = f.vals.extend(last.iter().copied());
    assume_resumed(f, rest, p.resumed, span);
    f.blocks[rest].term = Term::Jump(Target { block: sh.header, args: onto });

    let mut e = Emit::new(f, span);
    let whole = emit_trip(&mut e, &p.trip);
    let enough = e.iconst(Type::I64, CHUNK * MIN_CHUNKS);
    let long = e.cmp(Cc::Uge, whole, enough);
    let first: Vec<Value> = entry.iter().copied().chain([whole]).collect();
    let (then, els) = (e.target(outer, &first), e.target(rest, &entry));
    e.append_to(sh.pre);
    f.blocks[sh.pre].term = Term::Br { cond: long, then, els, hint: Hint::None };
    for b in [outer, join, rest, check, decide] {
        f.blocks[b].term_span = span;
    }
    (check, fold)
}

pub fn branches(f: &mut Function, known: &mut Known, skip: &FxHashSet<Block>) -> bool {
    let n = known.nest(f);
    let mut work = vec![];
    {
        let mut s = Scev::new(f, &n);
        for l in n.loops.loops.ids() {
            let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost && !skip.contains(&x.header) && !n.cold.contains(x.header.0 as usize)) else { continue };
            let look = Look { f, n: &n, l, params: &f.blocks[shape.header].params };
            let Some(r) = look.updates(edge_args(f, shape.latch, shape.header)) else { continue };
            s.focus(l);
            if shape.exits.iter().any(|x| s.exit_trip(l, x.0).and_then(|t| t.known).is_some_and(|k| k < SHORT_TRIP)) {
                continue;
            }
            if r.updates.iter().any(|u| matches!(f.values[u.value].def, Def::Param(..))) {
                continue;
            }
            let olds: Vec<Value> = r.updates.iter().map(|u| look.params[u.param]).collect();
            work.push((r, olds));
        }
    }
    let mut changed = false;
    for (r, olds) in work {
        changed |= branch(f, &n, &r, &olds);
    }
    if changed {
        known.blocks();
    }
    changed
}

fn branch(f: &mut Function, n: &Nest, r: &Records, olds: &[Value]) -> bool {
    let results: Vec<Value> = r.updates.iter().map(|u| u.value).collect();
    let b = n.home[results[0]];
    if results.iter().any(|v| n.home[*v] != b) {
        return false;
    }
    let chosen = |i: &InstId| r.updates.iter().any(|u| matches!(f.values[u.value].def, Def::Inst(x, _) if x == *i));
    let Some(end) = f.blocks[b].insts.iter().rposition(chosen) else { return false };
    let early: Vec<InstId> = f.blocks[b].insts[..end].iter().copied().filter(|i| !chosen(i)).collect();
    let mut entangled = false;
    for i in &early {
        f.operands(&f.insts[*i].op, |v| entangled |= results.contains(&v));
    }
    if entangled {
        return false;
    }
    let late = f.blocks[b].insts.split_off(end + 1);
    f.blocks[b].insts = early;
    let (tail, params) = like(f, &results);
    let span = f.blocks[b].term_span;
    f.blocks[tail].insts = late;
    f.blocks[tail].term = f.blocks[b].term;
    f.blocks[tail].term_span = span;
    let find = |v: Value| results.iter().position(|x| *x == v).map_or(v, |k| params[k]);
    for k in 0..f.blocks.len() {
        let x = Block(k as u32);
        for i in f.blocks[x].insts.clone() {
            f.map_operands(i, find);
        }
        f.map_term_operands(x, find);
    }
    let mut e = Emit::new(f, span);
    let news: Vec<Value> = r.updates.iter().map(|u| u.new).collect();
    let (renew, keep) = (e.target(tail, &news), e.target(tail, olds));
    let term = match r.happens {
        Happens::When(cond, true) => Term::Br { cond, then: renew, els: keep, hint: Hint::Unlikely },
        Happens::When(cond, false) => Term::Br { cond, then: keep, els: renew, hint: Hint::Likely },
        Happens::Exceeds(cc, x, y) => Term::Br { cond: e.ins(cc.compare(x, y)), then: renew, els: keep, hint: Hint::Unlikely },
    };
    e.append_to(b);
    f.blocks[b].term = term;
    true
}
