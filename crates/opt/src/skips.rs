use crate::clone::Cloner;
use crate::control::{constant, implication};
use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use crate::{fold, ssa};
use dream_base::{FxHashMap, FxHashSet, List};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;
use std::rc::Rc;

pub const SKIP_LOOPS: Pass = Pass { name: "skip-loops", run };

const ROUNDS: usize = 16;
const BLOCKS: usize = 6;
const INSTS: usize = 24;
const MADE: usize = 6;
const ABOVE: usize = 6;
const INSTS_ABOVE: usize = 48;

fn run(body: &mut Body) -> Change {
    if body.is_small() {
        return Change::None;
    }
    let mut changed = false;
    let mut refused = FxHashSet::default();
    for _ in 0..ROUNDS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let open = |l: &LoopId| !refused.contains(&loops.loops[*l].header);
        let Some((l, skips)) = loops.loops.ids().filter(open).find_map(|l| Some((l, skips_of(&body.f, &cfg, &loops, l)?))) else { break };
        let before = body.f.clone();
        let mut defs = FxHashMap::default();
        skips.into_iter().for_each(|s| take(&mut body.f, s, &mut defs));
        let now = Rc::new(Cfg::compute(&body.f));
        if !is_reducible(&body.f, &now) {
            body.f = before;
            refused.insert(loops.loops[l].header);
            continue;
        }
        body.invalidate(Change::Cfg);
        ssa::repair(&mut body.f, &now, &defs);
        changed = true;
    }
    Change::cfg(changed)
}

fn is_reducible(f: &Function, cfg: &Cfg) -> bool {
    cfg.rpo.iter().all(|&b| {
        let mut fine = true;
        f.successors(b, |t| fine &= cfg.rank(t.block) > cfg.rank(b) || cfg.dominates(t.block, b));
        fine
    })
}

fn edges_to(f: &Function, cfg: &Cfg, loops: &Loops, header: Block, from: Block) -> Vec<(Block, Block)> {
    let is_header = loops.of[from].some().is_some_and(|k| loops.loops[k].header == from);
    if cfg.preds[from].len() > 1 && matches!(f.blocks[from].term, Term::Jump(_)) && !is_header {
        let mut edges: Vec<(Block, Block)> = cfg.preds[from].iter().map(|q| (*q, from)).collect();
        edges.dedup();
        return edges;
    }
    vec![(from, header)]
}

fn skips_of(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Vec<Skip>> {
    let header = loops.loops[l].header;
    let is_entry = |b: Block| match loops.of[b] {
        k if k == l => true,
        k => loops.loops[k].header == b && loops.loops[k].parent == l,
    };
    let walked = |e: (Block, Block)| Walk::from(f, cfg, loops, l, e)?.go().filter(|s| !loops.contains(l, s.to.block) || is_entry(s.to.block));
    let (inside, outside): (Vec<Block>, Vec<Block>) = cfg.preds[header].iter().partition(|p| loops.contains(l, **p));
    let edges = |all: Vec<Block>| all.into_iter().flat_map(|p| edges_to(f, cfg, loops, header, p)).collect::<Vec<_>>();
    let all: Vec<Option<Skip>> = edges(outside).into_iter().map(walked).collect();
    let stays = |s: &Skip| loops.contains(l, s.to.block);
    let first = all.iter().flatten().find(|s| stays(s)).map(|s| s.to.block);
    let is_whole = all.iter().all(|s| s.as_ref().is_some_and(|s| !stays(s) || Some(s.to.block) == first));
    if is_whole && all.iter().flatten().any(|s| s.reads_again) {
        return Some(all.into_iter().flatten().collect());
    }
    let goes_back = |s: &Skip| s.reads_again && (!stays(s) || cfg.dominates(s.to.block, s.edge.0));
    let one = all.into_iter().flatten().find(|s| s.reads_again && !stays(s));
    one.or_else(|| edges(inside).into_iter().find_map(|e| walked(e).filter(goes_back))).map(|s| vec![s])
}

struct Skip {
    edge: (Block, Block),
    known: FxHashMap<Value, Now>,
    made: Vec<Made>,
    through: Vec<Block>,
    to: Target,
    reads_again: bool,
}

struct Made {
    inst: InstId,
    reads: Vec<(Value, Now)>,
}

struct Way {
    block: Block,
    remade: FxHashSet<Value>,
    before: Vec<Value>,
    made: FxHashMap<Value, Value>,
}
impl Way {
    fn is(&mut self, f: &mut Function, now: Now) -> Value {
        match now {
            Now::Made(v) => self.made[&v],
            Now::Above(v) if !self.remade.contains(&v) => v,
            Now::Above(v) => {
                let at = self.before.iter().position(|b| *b == v).unwrap_or_else(|| {
                    let ty = f.ty(v);
                    f.add_param(self.block, ty);
                    self.before.push(v);
                    self.before.len() - 1
                });
                f.blocks[self.block].params[at]
            }
        }
    }
}

fn take(f: &mut Function, s: Skip, defs: &mut FxHashMap<Value, Vec<(Block, Value)>>) {
    let block = f.add_block();
    f.blocks[block].cold = f.blocks[s.edge.0].cold;
    f.blocks[block].term_span = f.blocks[s.edge.1].term_span;
    let remade: Vec<(Block, Value)> = s.through.iter().flat_map(|&b| f.blocks[b].params.iter().copied().chain(f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results())).map(move |v| (b, v))).collect();
    let mut way = Way { block, remade: remade.iter().map(|r| r.1).collect(), before: vec![], made: FxHashMap::default() };
    let mut c = Cloner::default();
    for made in s.made {
        for (v, now) in made.reads {
            let is = way.is(f, now);
            c.vals.set(v, is);
        }
        let copy = c.inst(f, made.inst);
        f.blocks[block].insts.push(copy);
        way.made.extend(f.insts[made.inst].results().zip(f.insts[copy].results()));
    }
    let at_end = |v: Value| s.known.get(&v).copied().unwrap_or(Now::Above(v));
    for v in f.vals[s.to.args].to_vec() {
        let is = way.is(f, at_end(v));
        c.vals.set(v, is);
    }
    let to = c.target(f, s.to);
    f.blocks[block].term = Term::Jump(to);
    for (b, v) in remade {
        if let Some(now) = s.known.get(&v) {
            let is = way.is(f, *now);
            defs.entry(v).or_insert_with(|| vec![(b, v)]).push((block, is));
        }
    }
    let before = f.vals.extend(way.before);
    f.map_targets(s.edge.0, |t| if t.block == s.edge.1 { Target { block, args: before } } else { t });
}

#[derive(Clone, Copy, PartialEq)]
enum Right {
    Value(Value),
    Const(u64),
}

#[derive(Clone, Copy, PartialEq)]
enum Now {
    Above(Value),
    Made(Value),
}

struct Walk<'a> {
    f: &'a Function,
    loops: &'a Loops,
    l: LoopId,
    edge: (Block, Block),
    args: List<Value>,
    above: Vec<Block>,
    facts: Vec<(Cc, Value, Right)>,
    now: FxHashMap<Value, Now>,
    made: Vec<Made>,
    read: bool,
}

impl<'a> Walk<'a> {
    fn from(f: &'a Function, cfg: &Cfg, loops: &'a Loops, l: LoopId, edge: (Block, Block)) -> Option<Walk<'a>> {
        let (from, first) = edge;
        let (mut ways, mut args) = (0, List::default());
        f.successors(from, |t| {
            if t.block == first {
                (ways, args) = (ways + 1, t.args);
            }
        });
        if ways != 1 || matches!(f.blocks[from].term, Term::Invoke { .. }) {
            return None;
        }
        let mut w = Walk { f, loops, l, edge, args, above: vec![], facts: vec![], now: FxHashMap::default(), made: vec![], read: false };
        let (mut b, mut to) = (from, first);
        while w.above.len() < ABOVE {
            w.learn(b, to);
            w.above.push(b);
            let [p] = cfg.preds[b][..] else { break };
            if matches!(f.blocks[p].term, Term::Invoke { .. }) {
                break;
            }
            (b, to) = (p, b);
        }
        (!w.facts.is_empty()).then_some(w)
    }

    fn right(&self, v: Value) -> Right {
        constant(self.f, v).map_or(Right::Value(v), Right::Const)
    }

    fn learn(&mut self, b: Block, to: Block) {
        match self.f.blocks[b].term {
            Term::Br { cond, then, els, .. } if then.block != els.block => {
                let holds = then.block == to;
                self.facts.push((Cc::Eq, cond, Right::Const(holds as u64)));
                if let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) {
                    self.facts.push((if holds { cc } else { cc.negate() }, x, self.right(y)));
                }
            }
            Term::Switch { val, cases, default } if default.block != to => {
                let mut hits = self.f.cases[cases].iter().filter(|c| c.1.block == to);
                if let (Some(c), None) = (hits.next(), hits.next()) {
                    self.facts.push((Cc::Eq, val, Right::Const(c.0 as u64 & fold::mask(self.f.ty(val).scalar_bits()))));
                }
            }
            _ => {}
        }
    }

    fn above(&self, v: Value) -> Option<Value> {
        match self.now_of(v) {
            Now::Above(v) => Some(v),
            Now::Made(_) => None,
        }
    }

    fn now_of(&self, v: Value) -> Now {
        self.now.get(&v).copied().unwrap_or(Now::Above(v))
    }

    fn is_so(&self, cond: Value) -> Option<bool> {
        if let Some(k) = constant(self.f, self.above(cond).unwrap_or(cond)) {
            return Some(k & 1 != 0);
        }
        if let Some(c) = self.above(cond)
            && let Some(known) = self.told(Cc::Eq, c, Right::Const(1))
        {
            return Some(known);
        }
        let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond) else { return None };
        let of = |v: Value| match constant(self.f, v) {
            Some(k) => Some(Right::Const(k)),
            None => self.above(v).map(|v| self.right(v)),
        };
        match (of(x)?, of(y)?) {
            (Right::Const(a), Right::Const(b)) => Some(fold::cmp(cc, self.f.ty(x), a, b)),
            (Right::Value(x), y) => self.told(cc, x, y),
            (x, Right::Value(y)) => self.told(cc.swap(), y, x),
        }
    }

    fn told(&self, want: Cc, x: Value, y: Right) -> Option<bool> {
        self.facts.iter().find_map(|&(have, a, b)| {
            if let (true, Cc::Eq, Right::Const(k), Right::Const(l)) = (a == x, have, b, y) {
                return Some(fold::cmp(want, self.f.ty(x), k, l));
            }
            if (a, b) == (x, y) {
                return implication(have, want);
            }
            match (b, y) {
                (Right::Value(b), Right::Value(y)) if (b, a) == (x, y) => implication(have.swap(), want),
                _ => None,
            }
        })
    }

    fn is_there(&self, i: InstId) -> Option<Value> {
        let node = self.f.insts[i];
        if node.count != 1 {
            return None;
        }
        let mut op = node.op;
        let mut all = true;
        let list = visit_direct(&mut op, |v| match self.above(*v) {
            Some(now) => *v = now,
            None => all = false,
        });
        if !all || list.is_some() {
            return None;
        }
        let mut seen = 0;
        for &b in &self.above {
            for &k in self.f.blocks[b].insts.iter().rev() {
                let other = &self.f.insts[k];
                let is_same = match (op, other.op) {
                    (Inst::Load(ty, p, at, m), Inst::Load(of, q, there, n)) => (ty, p, at) == (of, q, there) && !m.has(Mem::VOLATILE) && !n.has(Mem::VOLATILE),
                    (x, y) => x == y,
                };
                if is_same {
                    return Some(other.first);
                }
                seen += 1;
                if seen > INSTS_ABOVE || op.reads_mem() && other.op.writes_mem() {
                    return None;
                }
            }
        }
        None
    }

    fn go(mut self) -> Option<Skip> {
        let mut to = Target { block: self.edge.1, args: self.args };
        let mut through = vec![];
        let (mut answers, mut passed, mut reads_again) = (0, 0, false);
        while to.block == self.edge.1 || self.loops.contains(self.l, to.block) {
            let b = to.block;
            let made = self.made.len();
            passed += self.f.blocks[b].insts.len();
            if through.contains(&b) || through.len() == BLOCKS || passed > INSTS {
                return None;
            }
            let read = self.read;
            let Some((next, is_answer)) = self.pass(b, to.args) else {
                self.read = read;
                self.made.truncate(made);
                self.forget(b);
                break;
            };
            through.push(b);
            answers += is_answer as usize;
            reads_again |= is_answer && self.read;
            to = next;
        }
        let dear = self.made.iter().filter(|m| !is_leaf(&self.f.insts[m.inst].op)).count();
        (answers > 0 && dear <= MADE).then_some(Skip { edge: self.edge, known: self.now, made: self.made, through, to, reads_again })
    }

    fn forget(&mut self, b: Block) {
        let (f, now) = (self.f, &mut self.now);
        f.blocks[b].params.iter().for_each(|p| _ = now.remove(p));
        f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results()).for_each(|r| _ = now.remove(&r));
    }

    fn pass(&mut self, b: Block, args: List<Value>) -> Option<(Target, bool)> {
        let f = self.f;
        let given: Vec<Now> = f.vals[args].iter().map(|a| self.now_of(*a)).collect();
        if given.len() != f.blocks[b].params.len() {
            return None;
        }
        f.blocks[b].params.iter().zip(given).for_each(|(p, a)| _ = self.now.insert(*p, a));
        for &i in &f.blocks[b].insts {
            let op = &f.insts[i].op;
            match op {
                Inst::Assume(_) | Inst::Valid(..) | Inst::Nop => continue,
                Inst::Check(c, _) if self.is_so(*c) == Some(true) => continue,
                Inst::Load(..) => {
                    let there = self.is_there(i)?;
                    self.now.insert(f.insts[i].first, Now::Above(there));
                    self.read = true;
                }
                op if !op.is_pure() => return None,
                _ => {
                    let there = self.is_there(i);
                    if there.is_none() {
                        let mut reads = vec![];
                        f.operands(op, |v| reads.push((v, self.now_of(v))));
                        self.made.push(Made { inst: i, reads });
                    }
                    f.insts[i].results().for_each(|r| _ = self.now.insert(r, there.map_or(Now::Made(r), Now::Above)));
                }
            }
        }
        match f.blocks[b].term {
            Term::Jump(t) => Some((t, false)),
            Term::Br { cond, then, els, .. } => Some((if self.is_so(cond)? { then } else { els }, true)),
            _ => None,
        }
    }
}
