use crate::clone::Cloner;
use crate::control::{constant, evaluate};
use crate::pm::{Body, Change, Pass};
use crate::loops::scev::Nest;
use crate::loops::unroll::forget_local;
use crate::vec::Costs;
use crate::{fold, ssa};
use dream_base::{BitSet, FxHashMap, List};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::claims::Claims;
use dream_ir::*;
use std::rc::Rc;

pub const SPLIT_KNOWN: Pass = Pass { name: "split-known-states", run: |b| run(b, Way::Known) };
pub const SPLIT_STATES: Pass = Pass { name: "split-states", run: |b| run(b, Way::Nested) };
pub const JOIN_STATES: Pass = Pass { name: "join-states", run: |b| run(b, Way::Direct) };

#[derive(Clone, Copy, PartialEq)]
enum Way {
    Known,
    Nested,
    Direct,
}

const ROUNDS: usize = 6;
const MAX_NODES: usize = 96;
const MAX_ENTRIES: usize = 8;
const MAX_GROWTH: usize = 160;
const DIRECT_GROWTH: usize = 40;
const MAX_DEPTH: u32 = 6;
const MAX_KEYS: usize = 4;

pub type Env = Vec<(Value, u64)>;

fn run(body: &mut Body, way: Way) -> Change {
    if body.is_small() {
        return Change::None;
    }
    let mut changed = false;
    for _ in 0..ROUNDS {
        let loops = body.loops();
        if loops.loops.is_empty() {
            break;
        }
        let cfg = body.cfg();
        let mut order: Vec<LoopId> = loops.loops.ids().collect();
        order.sort_by_key(|l| std::cmp::Reverse(loops.loops[*l].depth));
        let attempt = |l: LoopId| match way {
            Way::Direct => direct(body, &cfg, &loops, l).map(|(f, p)| (l, p, Some(f))),
            _ => plan(&body.f, &cfg, &loops, l, way, &vec![]).map(|p| (l, p, None)),
        };
        let Some((l, plan, opened)) = order.into_iter().find_map(attempt) else { break };
        let depth = loops.loops[l].depth;
        if let Some(f) = opened {
            body.f = f;
        }
        let defs = rebuild(&mut body.f, loops.loops[l].header, &plan);
        if plan.extra_depth > 0 {
            body.f.alias.iter_mut().filter(|a| a.depth >= depth).for_each(|a| a.depth += plan.extra_depth);
        }
        body.invalidate(Change::Cfg);
        let cfg = body.cfg();
        ssa::repair(&mut body.f, &cfg, &defs);
        if way == Way::Direct {
            ssa::forward_same(&mut body.f, &cfg);
        }
        changed = true;
    }
    Change::cfg(changed)
}

fn tested(f: &Function, b: Block) -> Option<Value> {
    match f.blocks[b].term {
        Term::Switch { val, .. } => Some(val),
        _ => equality(f, b).map(|e| e.0),
    }
}

fn steering(f: &Function, loops: &Loops, l: LoopId, arriving: &FxHashMap<Value, Vec<Value>>) -> Vec<Value> {
    let mut found: Vec<Value> = vec![];
    for &b in &loops.loops[l].blocks {
        found.extend(tested(f, b).filter(|v| arriving.contains_key(v)));
    }
    let mut at = 0;
    while at < found.len() {
        for a in &arriving[&found[at]] {
            if arriving.contains_key(a) && !found.contains(a) {
                found.push(*a);
            }
        }
        at += 1;
    }
    found
}

fn choice(f: &Function, v: Value, depth: u32) -> Option<Value> {
    let c = match f.def_inst(v)? {
        Inst::Select(c, ..) if f.ty(c) == Type::B1 => return Some(c),
        Inst::Cast(_, _, a) if f.ty(a) == Type::B1 => return Some(a),
        Inst::Bin(_, a, b) => match (constant(f, a), constant(f, b)) {
            (None, Some(_)) => a,
            (Some(_), None) => b,
            _ => return None,
        },
        Inst::Cast(_, _, a) => a,
        _ => return None,
    };
    if depth == 0 { None } else { choice(f, c, depth - 1) }
}

fn found(f: &Function, header: Block) -> Option<(Cfg, Loops, LoopId)> {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let l = loops.loops.ids().find(|k| loops.loops[*k].header == header)?;
    Some((cfg, loops, l))
}

fn skip_empty(f: &mut Function, cfg: &Cfg, loops: &Loops, l: LoopId) {
    let empty = |f: &Function, b: Block| match f.blocks[b].term {
        Term::Jump(t) if t.block != b && f.blocks[b].insts.is_empty() => Some(t),
        _ => None,
    };
    let mut used = BitSet::new(f.values.len());
    for &b in &cfg.rpo {
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| _ = used.insert(v.0 as usize)));
        let own = if empty(f, b).is_some() { f.blocks[b].params.clone() } else { vec![] };
        f.term_operands(&f.blocks[b].term, |v| _ = !own.contains(&v) && used.insert(v.0 as usize));
    }
    for &b in &loops.loops[l].blocks {
        let Some(t) = empty(f, b).filter(|_| b != loops.loops[l].header) else { continue };
        let params = f.blocks[b].params.clone();
        if params.iter().any(|p| used.contains(p.0 as usize)) || cfg.preds[b].iter().any(|p| matches!(f.blocks[*p].term, Term::Invoke { .. })) {
            continue;
        }
        for &p in &cfg.preds[b] {
            let mut vals = std::mem::take(&mut f.vals);
            f.map_targets(p, |e| {
                if e.block != b {
                    return e;
                }
                let args: Vec<Value> = vals[t.args].iter().map(|a| params.iter().position(|q| q == a).map_or(*a, |k| vals[e.args][k])).collect();
                Target { block: t.block, args: vals.extend(args) }
            });
            f.vals = vals;
        }
    }
}

fn ask_before(f: &mut Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Given> {
    let h = loops.loops[l].header;
    let goals = tracked_params(f, cfg, loops, l)?;
    let tracked: Vec<Value> = goals.iter().map(|g| g.0).collect();
    let live = live_states(f, loops, l, &tracked);
    let asked = questions(f, loops, l, &tracked);
    let mut given = vec![];
    let state = goals.iter().filter(|g| g.1.is_none() && live.get(&h).is_some_and(|v| v.contains(&g.0))).find_map(|g| {
        let keys = asked[&g.0].as_ref().filter(|k| (1..=MAX_KEYS).contains(&k.len()))?;
        Some((g.0, f.blocks[h].params.iter().position(|p| *p == g.0)?, keys.clone(), other_than(f, g.0, keys)?))
    });
    let Some((v, at, keys, other)) = state else { return Some(given) };
    let ty = f.ty(v);
    let mut before: Vec<Block> = cfg.preds[h].iter().copied().filter(|p| !loops.contains(l, *p)).collect();
    before.sort_unstable();
    before.dedup();
    for p in before {
        for (k, t) in targets(f, p).into_iter().enumerate() {
            let arg = f.vals[t.args].get(at).copied();
            let Some(arg) = arg.filter(|a| t.block == h && constant(f, *a).is_none()) else { continue };
            let span = f.blocks[p].term_span;
            let chain: Vec<Block> = keys.iter().map(|_| f.add_block()).collect();
            let last = f.add_block();
            let mut n = 0;
            f.map_targets(p, |t| {
                n += 1;
                if n - 1 == k { Target { block: chain[0], args: List::EMPTY } } else { t }
            });
            for (n, key) in keys.iter().enumerate() {
                let known = f.make_inst(fold::number(ty, *key), &[ty], span);
                let known_value = f.insts[known].first;
                let same = f.make_inst(Inst::Cmp(Cc::Eq, arg, known_value), &[Type::B1], span);
                let args: Vec<Value> = f.vals[t.args].iter().map(|a| if *a == arg { known_value } else { *a }).collect();
                let then = Target { block: h, args: f.vals.extend(args) };
                let els = Target { block: chain.get(n + 1).copied().unwrap_or(last), args: List::EMPTY };
                f.blocks[chain[n]].insts.extend([known, same]);
                f.blocks[chain[n]].term = Term::Br { cond: f.insts[same].first, then, els, hint: Hint::None };
                f.blocks[chain[n]].term_span = span;
            }
            f.blocks[last].term = Term::Jump(t);
            f.blocks[last].term_span = span;
            given.push((last, v, other));
        }
    }
    Some(given)
}

fn works_for_inner_loops(f: &Function, loops: &Loops, l: LoopId) -> bool {
    let (own, inner): (Vec<Block>, Vec<Block>) = loops.loops[l].blocks.iter().partition(|b| loops.of[**b] == l);
    if inner.is_empty() {
        return false;
    }
    let mut made = BitSet::new(f.values.len());
    for i in own.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| !matches!(f.insts[**i].op, Inst::Iconst(..) | Inst::Fconst(..))) {
        f.insts[*i].results().for_each(|v| _ = made.insert(v.0 as usize));
    }
    let mut read = false;
    for b in inner {
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| read |= made.contains(v.0 as usize)));
        f.term_operands(&f.blocks[b].term, |v| read |= made.contains(v.0 as usize));
    }
    read
}

fn direct(body: &Body, cfg: &Rc<Cfg>, loops: &Rc<Loops>, l: LoopId) -> Option<(Function, Plan)> {
    let f = &body.f;
    if f.blocks[loops.loops[l].header].cold || loops.loops[l].blocks.len() > MAX_NODES || !asks_a_parameter(f, loops, l) {
        return None;
    }
    if works_for_inner_loops(f, loops, l) {
        return None;
    }
    let arriving = arrivals(f, cfg, loops, l);
    let steering = steering(f, loops, l, &arriving);
    let settled = |a: &Value| constant(f, *a).is_some() || choice(f, *a, 2).is_some();
    if !steering.iter().any(|p| arriving[p].iter().any(settled)) {
        return None;
    }
    let mut trial = f.clone();
    open_choices(&mut trial, loops, l, &steering);
    let header = loops.loops[l].header;
    skip_empty(&mut trial, cfg, loops, l);
    let mut graph = found(&trial, header)?;
    let given = ask_before(&mut trial, &graph.0, &graph.1, graph.2)?;
    if !given.is_empty() {
        graph = found(&trial, header)?;
    }
    let (after, inside, same) = graph;
    let goals = tracked_params(&trial, &after, &inside, same)?;
    let asks_itself = |b: &Block| inside.of[*b] == same && tested(&trial, *b).is_some_and(|v| goals.contains(&(v, None)));
    if !inside.loops[same].blocks.iter().any(asks_itself) {
        return None;
    }
    let plan = plan(&trial, &after, &inside, same, Way::Direct, &given)?;
    let nest = Rc::new(Nest::with(f, cfg.clone(), loops.clone(), Rc::default()));
    let wide = !f.attrs.scalar && Costs::new(f, nest, body.cx.m).cycles(body.cpu(), loops.loops[l].header).is_some();
    if wide {
        return None;
    }
    forget_local(&mut trial, &inside.loops[same].blocks, inside.loops[same].depth);
    Some((trial, plan))
}

fn open_choices(f: &mut Function, loops: &Loops, l: LoopId, steering: &[Value]) {
    for &b in &loops.loops[l].blocks {
        for (k, t) in targets(f, b).into_iter().enumerate() {
            let args = f.vals[t.args].to_vec();
            let chosen = f.blocks[t.block].params.iter().zip(&args).filter(|(p, _)| steering.contains(p)).find_map(|(_, a)| {
                let c = choice(f, *a, 2)?;
                let handed_on = |k: u64| matches!(f.def_inst(*a), Some(Inst::Select(on, x, y)) if on == c && steering.contains(if k != 0 { &x } else { &y }));
                (0..2).all(|k| eval(f, &[(c, k)], *a, 0).is_some() || handed_on(k)).then_some(c)
            });
            let Some(cond) = chosen.filter(|_| loops.contains(l, t.block)) else { continue };
            let span = f.blocks[b].term_span;
            let at = if matches!(f.blocks[b].term, Term::Jump(_)) { b } else { f.add_block() };
            if at != b {
                f.blocks[at].term_span = span;
                f.blocks[at].cold = f.blocks[t.block].cold;
                let mut n = 0;
                f.map_targets(b, |t| {
                    n += 1;
                    if n - 1 == k { Target { block: at, args: List::EMPTY } } else { t }
                });
            }
            let mut side = |k: u64| {
                let args: Vec<Value> = args.iter().map(|a| match (constant(f, *a), eval(f, &[(cond, k)], *a, 0), f.def_inst(*a)) {
                    (None, Some(known), _) => {
                        let i = f.make_inst(fold::number(f.ty(*a), known), &[f.ty(*a)], span);
                        f.blocks[at].insts.push(i);
                        f.insts[i].first
                    }
                    (None, None, Some(Inst::Select(c, x, y))) if c == cond => if k != 0 { x } else { y },
                    _ => *a,
                }).collect();
                Target { block: t.block, args: f.vals.extend(args) }
            };
            let (then, els) = (side(1), side(0));
            f.blocks[at].term = Term::Br { cond, then, els, hint: Hint::None };
        }
    }
}

#[derive(Clone)]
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

type Given = Vec<(Block, Value, u64)>;

fn starts_known(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId) -> bool {
    let h = loops.loops[l].header;
    let mut known = false;
    for p in cfg.preds[h].iter().filter(|p| !loops.contains(l, **p)) {
        f.successors(*p, |t| known |= t.block == h && f.vals[t.args].iter().any(|a| constant(f, *a).is_some()));
    }
    known
}

fn enters_with_a_goal(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, goals: &[(Value, Option<u64>)]) -> bool {
    let h = loops.loops[l].header;
    let is_wanted = |p: &Value, k: u64| goals.iter().any(|g| g.0 == *p && g.1.is_none_or(|g| g == k));
    let mut found = false;
    for p in cfg.preds[h].iter().filter(|p| !loops.contains(l, **p)) {
        f.successors(*p, |t| found |= t.block == h && f.blocks[h].params.iter().zip(&f.vals[t.args]).any(|(p, a)| eval(f, &[], *a, MAX_DEPTH).is_some_and(|k| is_wanted(p, k))));
    }
    found
}

fn asks_a_parameter(f: &Function, loops: &Loops, l: LoopId) -> bool {
    let steers = |v: Value| matches!(f.values[v].def, Def::Param(b, _) if loops.contains(l, b));
    loops.loops[l].blocks.iter().any(|b| tested(f, *b).is_some_and(steers))
}

fn plan(f: &Function, cfg: &Cfg, loops: &Loops, l: LoopId, way: Way, given: &Given) -> Option<Plan> {
    let lp = &loops.loops[l];
    let h = lp.header;
    if f.blocks[h].params.is_empty() || lp.blocks.len() > MAX_NODES || !lp.blocks.iter().any(|b| condition(f, *b).is_some()) {
        return None;
    }
    if way == Way::Known && !starts_known(f, cfg, loops, l) {
        return None;
    }
    let goals = tracked_params(f, cfg, loops, l)?;
    if way == Way::Known && !enters_with_a_goal(f, cfg, loops, l, &goals) {
        return None;
    }
    let tracked: Vec<Value> = goals.iter().map(|g| g.0).collect();
    let live = live_states(f, loops, l, &tracked);
    let has_state = |b: Block| live.get(&b).map_or(&[][..], |v| v);
    if has_state(h).is_empty() {
        return None;
    }
    let asked = if way == Way::Direct { questions(f, loops, l, &tracked) } else { FxHashMap::default() };
    let mut x = Explorer { f, goals: &goals, live: &live, asked: &asked, direct: way == Way::Direct, nodes: vec![], index: FxHashMap::default(), header: h };
    let mut entries = vec![];
    let mut last = Block::NONE;
    for &p in &cfg.preds[h] {
        if p == last || loops.contains(l, p) {
            continue;
        }
        last = p;
        for (k, t) in targets(f, p).into_iter().enumerate() {
            if t.block == h {
                let mut env = x.enter(t, &vec![]);
                if let Some(g) = given.iter().find(|g| g.0 == p)
                    && env.iter().all(|e| e.0 != g.1)
                {
                    env.push((g.1, g.2));
                    env.sort_by_key(|e| goals.iter().position(|g| g.0 == e.0));
                }
                entries.push((p, k as u32, x.node(h, 0, env)));
            }
        }
    }
    if way == Way::Known && entries.iter().all(|e| x.nodes[e.2].env.is_empty()) {
        return None;
    }
    let claims = Claims::of(f);
    let size = |b: Block| claims.size(f, &[b]) + 1;
    let whole = lp.blocks.iter().map(|b| size(*b)).sum::<usize>();
    let limit = if way == Way::Direct { whole + whole / 2 + DIRECT_GROWTH } else { whole * 2 + MAX_GROWTH };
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
            let env = x.enter(t, &learned(f, &tracked, &asked, b, t, &env));
            x.node(t.block, head, env)
        })).collect();
        (x.nodes[done].term, x.nodes[done].succ) = (chosen, succ);
        done += 1;
    }
    let heads = x.nodes.iter().filter(|n| n.block == h).count();
    if !(2..=MAX_ENTRIES).contains(&heads) || !decided.iter().any(|k| comes_back(&x.nodes, *k)) {
        return None;
    }
    if way == Way::Direct {
        let mut nodes = x.nodes;
        enter_at_heads(&mut nodes, h);
        return Some(Plan { nodes, entries, extra_depth: 0 });
    }
    let depth = nesting(&x.nodes, &entries)?;
    let before = lp.blocks.iter().map(|b| loops.depth(*b)).max().unwrap() + 1 - lp.depth;
    Some(Plan { nodes: x.nodes, entries, extra_depth: depth.saturating_sub(before) })
}

fn enter_at_heads(nodes: &mut Vec<Node>, header: Block) {
    let known = nodes.len();
    let mut before = vec![vec![]; known];
    for (k, n) in nodes.iter().enumerate() {
        n.succ.iter().flatten().for_each(|s| before[*s].push(k));
    }
    let after: Vec<Vec<usize>> = nodes.iter().map(|n| n.succ.iter().flatten().copied().collect()).collect();
    let is_head: Vec<bool> = nodes.iter().map(|n| n.block == header).collect();
    let around = |from: usize, next: &[Vec<usize>]| {
        let (mut seen, mut open) = (BitSet::new(known), vec![from]);
        while let Some(k) = open.pop() {
            open.extend(next[k].iter().copied().filter(|n| !is_head[*n] && seen.insert(*n)));
        }
        seen
    };
    for head in (0..known).filter(|k| is_head[*k]) {
        let (down, up) = (around(head, &after), around(head, &before));
        let own = |k: usize| down.contains(k) && up.contains(k);
        let mut copies: FxHashMap<usize, usize> = FxHashMap::default();
        let mut open: Vec<usize> = (0..nodes.len()).filter(|k| *k != head && (*k >= known || !own(*k))).collect();
        while let Some(k) = open.pop() {
            for at in 0..nodes[k].succ.len() {
                let Some(s) = nodes[k].succ[at].filter(|s| *s < known && own(*s)) else { continue };
                let next = nodes.len();
                let copy = *copies.entry(s).or_insert(next);
                if copy == next {
                    nodes.push(nodes[s].clone());
                    open.push(next);
                }
                nodes[k].succ[at] = Some(copy);
            }
        }
    }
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

fn keys_of(f: &Function, v: Value, cases: List<(i64, Target)>) -> Vec<u64> {
    f.cases[cases].iter().map(|k| k.0 as u64 & fold::mask(f.ty(v).scalar_bits())).collect()
}

fn other_than(f: &Function, v: Value, asked: &[u64]) -> Option<u64> {
    (0..=asked.len() as u64).find(|k| !asked.contains(k)).filter(|k| *k <= fold::mask(f.ty(v).scalar_bits()))
}

fn questions(f: &Function, loops: &Loops, l: LoopId, tracked: &[Value]) -> Questions {
    let mut asked: Questions = tracked.iter().map(|v| (*v, Some(vec![]))).collect();
    let exact = |set: u64, asked: &mut Questions| tracked.iter().enumerate().filter(|(k, _)| set >> k & 1 != 0).for_each(|(_, v)| _ = asked.insert(*v, None));
    let mut flows = vec![];
    for &b in &loops.loops[l].blocks {
        for t in targets(f, b).into_iter().filter(|t| loops.contains(l, t.block)) {
            for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                match tracked.contains(a) {
                    _ if !tracked.contains(p) => {}
                    true => flows.push((*p, *a)),
                    false => exact(states_of(f, tracked, *a, 0), &mut asked),
                }
            }
        }
        let Some(c) = condition(f, b) else { continue };
        let (of, keys) = match (f.blocks[b].term, equality(f, b)) {
            (_, Some((x, k, _))) if tracked.contains(&x) => (x, vec![k]),
            (Term::Switch { cases, .. }, _) if tracked.contains(&c) => (c, keys_of(f, c, cases)),
            _ => {
                exact(states_of(f, tracked, c, 0), &mut asked);
                continue;
            }
        };
        if let Some(Some(known)) = asked.get_mut(&of) {
            known.extend(keys);
        }
    }
    let mut again = true;
    while again {
        again = false;
        for (p, a) in &flows {
            let below = asked[p].clone();
            let own = asked.get_mut(a).unwrap();
            match (&mut *own, below) {
                (None, _) => {}
                (_, None) => (*own, again) = (None, true),
                (Some(own), Some(below)) => {
                    let new: Vec<u64> = below.into_iter().filter(|k| !own.contains(k)).collect();
                    again |= !new.is_empty();
                    own.extend(new);
                }
            }
        }
    }
    for v in asked.values_mut().flatten() {
        v.sort_unstable();
        v.dedup();
    }
    asked
}

type Questions = FxHashMap<Value, Option<Vec<u64>>>;

fn learned(f: &Function, tracked: &[Value], asked: &Questions, b: Block, t: Target, env: &Env) -> Env {
    let mut env = env.clone();
    let excluded = match (f.blocks[b].term, equality(f, b)) {
        (_, Some((x, k, equal))) if equal != t.block => Some((x, vec![k])),
        (Term::Switch { val, cases, default }, _) if default.block == t.block && f.cases[cases].iter().all(|c| c.1.block != t.block) => Some((val, keys_of(f, val, cases))),
        _ => None,
    };
    if let Some((x, keys)) = excluded
        && let Some(Some(all)) = asked.get(&x)
        && all.iter().all(|k| keys.contains(k))
        && env.iter().all(|e| e.0 != x)
        && let Some(k) = other_than(f, x, all)
    {
        env.push((x, k));
        return env;
    }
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
        f.successors(b, |t| {
            if loops.contains(l, t.block) {
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    if let Some(v) = arriving.get_mut(p)
                        && p != a
                    {
                        v.push(*a);
                    }
                }
            }
        });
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
            f.successors(b, |t| {
                if !loops.contains(l, t.block) {
                    return;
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
            });
            again |= live.insert(b, set).unwrap_or(0) != set;
        }
    }
    live.into_iter().map(|(b, s)| (b, tracked.iter().enumerate().filter(|(k, _)| s >> k & 1 != 0).map(|(_, v)| *v).collect())).collect()
}

struct Explorer<'a> {
    f: &'a Function,
    goals: &'a [(Value, Option<u64>)],
    live: &'a FxHashMap<Block, Vec<Value>>,
    asked: &'a Questions,
    direct: bool,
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
        let unasked = |v: &Value, k: &u64| matches!(self.asked.get(v), Some(Some(all)) if !all.contains(k));
        let fits = |v: &Value, goal: Option<u64>, k: &u64| goal.is_none_or(|g| g == *k) || unasked(v, k);
        self.goals.iter().filter(|g| live.contains(&g.0)).filter_map(|(v, goal)| Some((*v, known(v).map(|k| self.told(*v, k)).filter(|k| fits(v, *goal, k))?))).collect()
    }
    fn told(&self, v: Value, k: u64) -> u64 {
        match self.asked.get(&v) {
            Some(Some(all)) if !all.contains(&k) => other_than(self.f, v, all).unwrap_or(k),
            _ => k,
        }
    }
    fn node(&mut self, block: Block, head: usize, env: Env) -> usize {
        let next = self.nodes.len();
        let starts = block == self.header;
        let k = *self.index.entry((block, if starts || self.direct { 0 } else { head }, env.clone())).or_insert(next);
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
