use crate::clone::Cloner;
use crate::control::{constant, evaluate};
use crate::pm::{Body, Change, Pass};
use crate::{fold, ssa};
use dream_base::{BitSet, FxHashMap};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

pub const SPLIT_KNOWN: Pass = Pass { name: "split-known-states", run: |b| run(b, false) };
pub const SPLIT_STATES: Pass = Pass { name: "split-states", run: |b| run(b, true) };

const ROUNDS: usize = 6;
const MAX_NODES: usize = 96;
const MAX_ENTRIES: usize = 8;
const MAX_GROWTH: usize = 160;
const MAX_DEPTH: u32 = 6;

pub type Env = Vec<(Value, u64)>;

fn run(body: &mut Body, blind: bool) -> Change {
    let mut changed = false;
    for _ in 0..ROUNDS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let mut order: Vec<LoopId> = loops.loops.ids().collect();
        order.sort_by_key(|l| std::cmp::Reverse(loops.loops[*l].depth));
        let Some((l, plan)) = order.into_iter().find_map(|l| Some((l, plan(&body.f, &cfg, &loops, l, blind)?))) else { break };
        let depth = loops.loops[l].depth;
        let defs = rebuild(&mut body.f, loops.loops[l].header, &plan);
        if plan.extra_depth > 0 {
            body.f.alias.iter_mut().filter(|a| a.depth >= depth).for_each(|a| a.depth += plan.extra_depth);
        }
        body.invalidate(Change::Cfg);
        let cfg = body.cfg();
        ssa::repair(&mut body.f, &cfg, &defs);
        changed = true;
    }
    Change::cfg(changed)
}

struct Node {
    block: Block,
    head: usize,
    env: Env,
    term: Option<Target>,
    succ: Vec<Option<usize>>,
}

struct Plan {
    nodes: Vec<Node>,
    entries: Vec<(Block, u32, usize)>,
    extra_depth: u32,
}

pub fn targets(f: &Function, b: Block) -> Vec<Target> {
    let mut v = vec![];
    f.successors(b, |t| v.push(t));
    v
}

pub fn condition(f: &Function, b: Block) -> Option<Value> {
    match f.blocks[b].term {
        Term::Br { cond, .. } => Some(cond),
        Term::Switch { val, .. } => Some(val),
        _ => None,
    }
}

fn plan(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, blind: bool) -> Option<Plan> {
    let lp = &loops.loops[l];
    let h = lp.header;
    if f.blocks[h].params.is_empty() || lp.blocks.len() > MAX_NODES || !lp.blocks.iter().any(|b| condition(f, *b).is_some()) {
        return None;
    }
    let goals = tracked_params(f, cfg, loops, l)?;
    let tracked: Vec<Value> = goals.iter().map(|g| g.0).collect();
    let live = live_states(f, loops, l, &tracked);
    let has_state = |b: Block| live.get(&b).map_or(&[][..], |v| v);
    if has_state(h).is_empty() {
        return None;
    }
    let mut x = Explorer { f, goals: &goals, live: &live, nodes: vec![], index: FxHashMap::default(), header: h };
    let mut entries = vec![];
    let mut last = Block::NONE;
    for &p in &cfg.preds[h] {
        if p == last || loops.contains(l, p) {
            continue;
        }
        last = p;
        for (k, t) in targets(f, p).into_iter().enumerate() {
            if t.block == h {
                let env = x.enter(t, &vec![]);
                entries.push((p, k as u32, x.node(h, 0, env)));
            }
        }
    }
    if !blind && entries.iter().all(|e| x.nodes[e.2].env.is_empty()) {
        return None;
    }
    let size = |b: Block| f.blocks[b].insts.len() + 1;
    let limit = lp.blocks.iter().map(|b| size(*b)).sum::<usize>() * 2 + MAX_GROWTH;
    let (mut done, mut total) = (0, 0);
    let mut decided = vec![];
    while done < x.nodes.len() {
        let (b, head, env) = (x.nodes[done].block, x.nodes[done].head, x.nodes[done].env.clone());
        total += size(b);
        if x.nodes.len() > MAX_NODES || total > limit {
            return None;
        }
        let (chosen, open) = match (condition(f, b), f.blocks[b].term) {
            (Some(c), t) => match eval(f, &env, c, 0) {
                Some(k) => (Some(taken(f, t, c, k)), constant(f, c).is_none()),
                None => (None, false),
            },
            _ => (None, false),
        };
        if open {
            decided.push(done);
        }
        let outs = chosen.map_or_else(|| targets(f, b), |t| vec![t]);
        let succ = outs.into_iter().map(|t| loops.contains(l, t.block).then(|| {
            let env = x.enter(t, &learned(f, &tracked, b, t, &env));
            x.node(t.block, head, env)
        })).collect();
        (x.nodes[done].term, x.nodes[done].succ) = (chosen, succ);
        done += 1;
    }
    let heads = x.nodes.iter().filter(|n| n.block == h).count();
    if !(2..=MAX_ENTRIES).contains(&heads) || !decided.iter().any(|k| comes_back(&x.nodes, *k)) {
        return None;
    }
    let depth = nesting(&x.nodes, &entries)?;
    let before = lp.blocks.iter().map(|b| loops.depth(*b)).max().unwrap() + 1 - lp.depth;
    Some(Plan { nodes: x.nodes, entries, extra_depth: depth.saturating_sub(before) })
}

fn comes_back(nodes: &[Node], from: usize) -> bool {
    let mut seen = BitSet::new(nodes.len());
    let mut open = vec![from];
    while let Some(k) = open.pop() {
        for next in nodes[k].succ.iter().flatten() {
            if *next == from {
                return true;
            }
            if seen.insert(*next) {
                open.push(*next);
            }
        }
    }
    false
}

fn equality(f: &Function, b: Block) -> Option<(Value, u64, Block)> {
    let Term::Br { cond, then, els, .. } = f.blocks[b].term else { return None };
    let Some(Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, c)) = f.def_inst(cond) else { return None };
    let equal = if cc == Cc::Eq { then } else { els };
    (then.block != els.block).then_some((x, constant(f, c)?, equal.block))
}

fn learned(f: &Function, tracked: &[Value], b: Block, t: Target, env: &Env) -> Env {
    let mut env = env.clone();
    if let Some((x, c, equal)) = equality(f, b)
        && equal == t.block
        && tracked.contains(&x)
        && env.iter().all(|e| e.0 != x)
    {
        env.push((x, c));
    }
    env
}

pub fn taken(f: &Function, t: Term, c: Value, k: u64) -> Target {
    match t {
        Term::Br { then, els, .. } => if k & 1 != 0 { then } else { els },
        Term::Switch { cases, default, .. } => {
            let m = fold::mask(f.ty(c).scalar_bits());
            f.cases[cases].iter().find(|c| c.0 as u64 & m == k).map_or(default, |c| c.1)
        }
        _ => unreachable!(),
    }
}

pub fn eval(f: &Function, env: &[(Value, u64)], v: Value, depth: u32) -> Option<u64> {
    if let Some(k) = constant(f, v) {
        return Some(k);
    }
    if let Some(k) = env.iter().find(|e| e.0 == v) {
        return Some(k.1);
    }
    let Def::Inst(i, 0) = f.values[v].def else { return None };
    if depth >= MAX_DEPTH { None } else { evaluate(f, &f.insts[i].op, |x| eval(f, env, x, depth + 1)) }
}

fn arrivals(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> FxHashMap<Value, Vec<Value>> {
    let lp = &loops.loops[l];
    let mut arriving: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
    for &b in &lp.blocks {
        let jumps = |p: &Block| !matches!(f.blocks[*p].term, Term::Invoke { .. });
        if f.blocks[b].params.is_empty() || !cfg.preds[b].iter().all(jumps) {
            continue;
        }
        for p in &f.blocks[b].params {
            let ty = f.ty(*p);
            if !ty.is_vector() && !ty.is_float() && !ty.is_ptr() {
                arriving.insert(*p, vec![]);
            }
        }
    }
    for &b in &lp.blocks {
        for t in targets(f, b) {
            if loops.contains(l, t.block) {
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    if let Some(v) = arriving.get_mut(p)
                        && p != a
                    {
                        v.push(*a);
                    }
                }
            }
        }
    }
    arriving
}

fn tracked_params(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Vec<(Value, Option<u64>)>> {
    let lp = &loops.loops[l];
    let arriving = arrivals(f, cfg, loops, l);
    let mut keys: Vec<Value> = arriving.iter().filter(|(_, v)| !v.is_empty()).map(|(k, _)| *k).collect();
    keys.sort_unstable();
    loop {
        let n = keys.len();
        let kept: Vec<Value> = keys.iter().copied().filter(|k| arriving[k].iter().all(|a| constant(f, *a).is_some() || keys.binary_search(a).is_ok())).collect();
        keys = kept;
        if keys.len() == n {
            break;
        }
    }
    let finite = |v: &Value| keys.binary_search(v).is_ok();
    let mut wanted: Vec<(Value, Option<u64>)> = f.blocks[lp.header].params.iter().filter(|p| finite(p)).map(|p| (*p, None)).collect();
    for &b in &lp.blocks {
        if let Some((x, c, equal)) = equality(f, b)
            && arriving.contains_key(&x)
            && loops.contains(l, equal)
            && wanted.iter().all(|w| w.0 != x)
        {
            wanted.push((x, (!finite(&x)).then_some(c)));
        }
    }
    let mut at = 0;
    while at < wanted.len() {
        let (v, goal) = wanted[at];
        for a in &arriving[&v] {
            if arriving.contains_key(a) && wanted.iter().all(|w| w.0 != *a) {
                wanted.push((*a, if finite(a) { None } else { goal }));
            }
        }
        at += 1;
    }
    (!wanted.is_empty() && wanted.len() <= 64).then_some(wanted)
}

fn states_of(f: &Function, tracked: &[Value], v: Value, depth: u32) -> u64 {
    if let Some(k) = tracked.iter().position(|t| *t == v) {
        return 1 << k;
    }
    let Def::Inst(i, 0) = f.values[v].def else { return 0 };
    if depth >= MAX_DEPTH || !f.insts[i].op.is_pure() {
        return 0;
    }
    let mut set = 0;
    f.operands(&f.insts[i].op, |x| set |= states_of(f, tracked, x, depth + 1));
    set
}

fn live_states(f: &Function, loops: &Loops, l: LoopId, tracked: &[Value]) -> FxHashMap<Block, Vec<Value>> {
    let lp = &loops.loops[l];
    let own = |b: Block| f.blocks[b].params.iter().filter_map(|p| tracked.iter().position(|t| t == p)).fold(0u64, |s, k| s | 1 << k);
    let mut live: FxHashMap<Block, u64> = FxHashMap::default();
    let tested: FxHashMap<Block, u64> = lp.blocks.iter().filter_map(|b| Some((*b, states_of(f, tracked, condition(f, *b)?, 0)))).collect();
    let mut again = true;
    while again {
        again = false;
        for &b in lp.blocks.iter().rev() {
            let mut set = tested.get(&b).copied().unwrap_or(0);
            for t in targets(f, b) {
                if !loops.contains(l, t.block) {
                    continue;
                }
                let inside = live.get(&t.block).copied().unwrap_or(0);
                set |= inside & !own(t.block);
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    let (p, a) = (tracked.iter().position(|t| t == p), tracked.iter().position(|t| t == a));
                    if let (Some(p), Some(a)) = (p, a)
                        && inside >> p & 1 != 0
                    {
                        set |= 1 << a;
                    }
                }
            }
            again |= live.insert(b, set).unwrap_or(0) != set;
        }
    }
    live.into_iter().map(|(b, s)| (b, tracked.iter().enumerate().filter(|(k, _)| s >> k & 1 != 0).map(|(_, v)| *v).collect())).collect()
}

struct Explorer<'a> {
    f: &'a Function,
    goals: &'a [(Value, Option<u64>)],
    live: &'a FxHashMap<Block, Vec<Value>>,
    nodes: Vec<Node>,
    index: FxHashMap<(Block, usize, Env), usize>,
    header: Block,
}
impl Explorer<'_> {
    fn enter(&self, t: Target, from: &Env) -> Env {
        let params = &self.f.blocks[t.block].params;
        let live = &self.live[&t.block];
        let known = |v: &Value| match params.iter().position(|p| p == v) {
            Some(k) => self.f.vals[t.args].get(k).and_then(|a| eval(self.f, from, *a, MAX_DEPTH)),
            None => eval(self.f, from, *v, MAX_DEPTH),
        };
        let fits = |goal: Option<u64>, k: &u64| goal.is_none_or(|g| g == *k);
        self.goals.iter().filter(|g| live.contains(&g.0)).filter_map(|(v, goal)| Some((*v, known(v).filter(|k| fits(*goal, k))?))).collect()
    }
    fn node(&mut self, block: Block, head: usize, env: Env) -> usize {
        let next = self.nodes.len();
        let starts = block == self.header;
        let k = *self.index.entry((block, if starts { 0 } else { head }, env.clone())).or_insert(next);
        if k == next {
            self.nodes.push(Node { block, head: if starts { next } else { head }, env, term: None, succ: vec![] });
        }
        k
    }
}

fn nesting(nodes: &[Node], entries: &[(Block, u32, usize)]) -> Option<u32> {
    let mut g = Function::default();
    let root = Function::ENTRY;
    g.add_block();
    let blocks: Vec<Block> = nodes.iter().map(|_| g.add_block()).collect();
    let cond = Value::NONE;
    let fan = |g: &mut Function, b: Block, to: Vec<Block>| {
        let to: Vec<(i64, Target)> = to.into_iter().enumerate().map(|(k, block)| (k as i64, Target { block, args: dream_base::List::EMPTY })).collect();
        g.blocks[b].term = match to.last() {
            Some(d) => {
                let default = d.1;
                Term::Switch { val: cond, cases: g.cases.extend(to), default }
            }
            None => Term::Unreachable,
        };
    };
    fan(&mut g, root, entries.iter().map(|e| blocks[e.2]).collect());
    for (n, b) in nodes.iter().zip(&blocks) {
        fan(&mut g, *b, n.succ.iter().flatten().map(|s| blocks[*s]).collect());
    }
    let cfg = Cfg::compute(&g);
    let mut seen = BitSet::new(g.blocks.len());
    for b in &cfg.rpo {
        seen.insert(b.0 as usize);
        let mut reducible = true;
        g.successors(*b, |t| reducible &= !seen.contains(t.block.0 as usize) || cfg.dominates(t.block, *b));
        if !reducible {
            return None;
        }
    }
    Some(Loops::compute(&g, &cfg).loops.iter().map(|l| l.depth).max().unwrap_or(0))
}

fn rebuild(f: &mut Function, header: Block, plan: &Plan) -> FxHashMap<Value, Vec<(Block, Value)>> {
    let mut defs: FxHashMap<Value, Vec<(Block, Value)>> = FxHashMap::default();
    let mut c = Cloner::default();
    let mut blocks = vec![];
    for n in &plan.nodes {
        c.clear();
        let term = f.blocks[n.block].term;
        if let Some(t) = n.term {
            f.blocks[n.block].term = Term::Jump(t);
        }
        c.region(f, &[n.block]);
        f.blocks[n.block].term = term;
        let copy = c.block(n.block);
        let bd = &f.blocks[n.block];
        let values: Vec<Value> = bd.params.iter().copied().chain(bd.insts.iter().flat_map(|i| f.insts[*i].results())).collect();
        for v in values {
            defs.entry(v).or_default().push((copy, c.vals.get(v)));
        }
        blocks.push(copy);
    }
    for (n, b) in plan.nodes.iter().zip(&blocks) {
        let mut k = 0;
        f.map_targets(*b, |t| {
            k += 1;
            n.succ[k - 1].map_or(t, |s| Target { block: blocks[s], args: t.args })
        });
    }
    for (p, index, n) in &plan.entries {
        let mut k = 0;
        f.map_targets(*p, |t| {
            k += 1;
            if k - 1 == *index { Target { block: blocks[*n], args: t.args } } else { t }
        });
    }
    debug_assert!(plan.nodes.iter().any(|n| n.block == header));
    defs
}
