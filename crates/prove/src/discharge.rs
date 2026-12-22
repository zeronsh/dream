use crate::ctx::*;
use crate::exec::bit;
use crate::ops::{Ops, Unfolder};
use crate::quick::{Mark, Quick};
use crate::smt::{Limits, Model, Solver, Verdict, check::check};
use crate::term::{Arena, Op, Sort, T};
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::{ExprId, fact};

struct Step {
    node: u32,
    mark: Mark,
    dead: bool,
}

pub struct Failure {
    pub obligation: Obligation,
    pub part: T,
    pub model: Option<Box<Model>>,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct Stats {
    pub checks: u32,
    pub quick: u32,
    pub solved: u32,
    pub open: u32,
    pub solver_calls: u32,
}

impl Stats {
    pub fn add(&mut self, o: &Stats) {
        self.checks += o.checks;
        self.quick += o.quick;
        self.solved += o.solved;
        self.open += o.open;
        self.solver_calls += o.solver_calls;
    }
}

#[derive(Default)]
pub struct Engine {
    quick: Quick,
    solver: Solver,
    path: Vec<Step>,
    leaves: FxHashMap<T, Vec<T>>,
    pub stats: Stats,
    pub certify: bool,
    pub thorough: bool,
    settles: usize,
    hasty: bool,
}

const ROUNDS: usize = 6;
const CANDIDATES: usize = 28;
const ENTRY_FACTS: usize = 24;
const SETTLES: usize = 64;
const SETTLES_PER_LOOP: usize = 4;
const SOLVER_CHECKS: u32 = 48;
const SOLVER_MISSES: u32 = 12;

impl Engine {
    pub fn reset(&mut self) {
        self.quick.clear();
        self.path.clear();
        self.leaves.clear();
    }

    pub fn run(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], obligations: &[Obligation], expected: &[(ExprId, u8)], facts: &mut [u8]) -> Vec<Failure> {
        for &(e, b) in expected {
            facts[e.0 as usize] |= b;
        }
        self.settles = SETTLES + SETTLES_PER_LOOP * loops.len();
        let mut failures = vec![];
        let (mut tries, mut misses) = (0, 0);
        let open = self.first_pass(o, tree, loops, obligations, facts);
        for ob in open.into_iter().map(|i| &obligations[i]) {
            let contract = ob.why.is_contract();
            let dead = self.goto(o, tree, loops, ob.node);
            if let Why::Unreachable(e) = ob.why {
                if dead {
                    facts[e.0 as usize] |= fact::UNREACHABLE;
                }
                continue;
            }
            if dead {
                self.stats.quick += 1;
                continue;
            }
            for part in parts(&mut o.ar, ob.goal) {
                if self.quick.proves(&mut o.ar, part) {
                    self.stats.quick += 1;
                    continue;
                }
                let attempt = contract || self.thorough && tries < SOLVER_CHECKS && misses < SOLVER_MISSES && !matches!(ob.why, Why::Exact(_));
                let verdict = if attempt {
                    tries += !contract as u32;
                    self.prove(o, tree, loops, ob.node, part, if contract { Limits::FULL } else { Limits::SHORT })
                } else {
                    Verdict::Exhausted
                };
                let model = match verdict {
                    Verdict::Unsat => {
                        self.stats.solved += 1;
                        misses = 0;
                        continue;
                    }
                    Verdict::Unknown(m) => Some(m),
                    Verdict::Exhausted => None,
                };
                self.stats.open += 1;
                misses += !contract as u32;
                self.deny(ob.why, facts);
                if contract {
                    failures.push(Failure { obligation: ob.clone(), part, model });
                }
                break;
            }
        }
        failures
    }

    fn first_pass(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], obligations: &[Obligation], facts: &mut [u8]) -> Vec<usize> {
        self.hasty = true;
        let mut open = vec![];
        for (i, ob) in obligations.iter().enumerate() {
            self.stats.checks += 1;
            if !self.thorough && !ob.why.is_contract() {
                self.stats.open += 1;
                self.deny(ob.why, facts);
            } else if self.goto(o, tree, loops, ob.node) || parts(&mut o.ar, ob.goal).into_iter().all(|p| self.quick.proves(&mut o.ar, p)) {
                self.stats.quick += 1;
                if let Why::Unreachable(e) = ob.why {
                    facts[e.0 as usize] |= fact::UNREACHABLE;
                }
            } else {
                open.push(i);
            }
        }
        self.hasty = false;
        self.rewind(0);
        if open.iter().all(|i| matches!(obligations[*i].why, Why::Unreachable(_))) {
            open.clear();
        }
        open
    }
    fn deny(&self, why: Why, facts: &mut [u8]) {
        match why {
            Why::Check(e, n) => facts[e.0 as usize] &= !bit(n),
            Why::Exact(e) => facts[e.0 as usize] &= !fact::CAST_EXACT,
            Why::Assert(e) => facts[e.0 as usize] &= !fact::HOLDS,
            Why::Checked(e) => facts[e.0 as usize] &= !fact::REQUIREMENTS_MET,
            _ => {}
        }
    }

    fn goto(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], n: u32) -> bool {
        let mut todo = vec![];
        let mut at = n;
        loop {
            let d = tree.nodes[at as usize].depth as usize;
            if d < self.path.len() && self.path[d].node == at {
                break;
            }
            todo.push(at);
            if at == ROOT {
                break;
            }
            at = tree.nodes[at as usize].prev;
        }
        if !self.hasty
            && let Some(join) = todo.iter().copied().find(|&id| matches!(tree.nodes[id as usize].kind, NodeKind::Join { .. }))
            && let Some(l) = loops.iter().position(|l| !l.settled && l.before < join)
        {
            let before = loops[l].before;
            if self.goto(o, tree, loops, before) {
                (loops[l].settled, loops[l].kept) = (true, vec![]);
            } else if !loops[l].settled {
                self.settle(o, tree, loops, l);
            }
            return self.goto(o, tree, loops, n);
        }
        let keep = tree.nodes[n as usize].depth as usize + 1 - todo.len();
        self.rewind(keep);
        for &id in todo.iter().rev() {
            let kind = tree.nodes[id as usize].kind;
            if let NodeKind::Head(l) = kind
                && !loops[l as usize].settled
                && !self.hasty
            {
                if self.path.last().is_some_and(|s| s.dead) {
                    loops[l as usize].settled = true;
                    loops[l as usize].kept.clear();
                } else {
                    self.settle(o, tree, loops, l as usize);
                    self.rewind(tree.nodes[id as usize].depth as usize);
                }
            }
            let mark = self.quick.mark();
            let mut dead = self.path.last().is_some_and(|s| s.dead);
            if !dead {
                dead = !match kind {
                    NodeKind::Root => true,
                    NodeKind::Fact(f) => self.quick.assume(&mut o.ar, f),
                    NodeKind::Head(l) => loops[l as usize].kept.iter().all(|f| self.quick.assume(&mut o.ar, *f)),
                    NodeKind::Join { .. } => {
                        let mut list = vec![];
                        joined(&mut o.ar, tree, loops, id, 12, &mut list);
                        list.iter().all(|f| self.quick.assume(&mut o.ar, *f))
                    }
                };
            }
            self.path.push(Step { node: id, mark, dead });
        }
        self.path.last().unwrap().dead
    }
    fn rewind(&mut self, keep: usize) {
        while self.path.len() > keep {
            let s = self.path.pop().unwrap();
            self.quick.pop(&s.mark);
        }
    }

    fn settle(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], l: usize) {
        if self.settles == 0 {
            loops[l].settled = true;
            loops[l].kept.clear();
            return;
        }
        self.settles -= 1;
        let (mut list, wanted) = candidates(o, tree, &loops[l]);
        let entry: Vec<(T, T)> = pairs(&loops[l].heads, &loops[l].entry);
        let before = loops[l].before;
        list.retain(|c| {
            let at = o.ar.replace(*c, &entry);
            self.holds(o, tree, loops, before, at, wanted.contains(c))
        });
        loops[l].settled = true;
        let inner = l + 1..loops[l].inner as usize;
        let backs = loops[l].backs.clone();
        for round in 0.. {
            if round == ROUNDS {
                list.clear();
            }
            loops[l].kept = list.clone();
            for i in inner.clone() {
                loops[i].settled = false;
                loops[i].kept.clear();
            }
            let depth = tree.nodes[loops[l].before as usize].depth as usize + 1;
            self.rewind(depth);
            if list.is_empty() {
                return;
            }
            let before = list.len();
            for (node, vals) in &backs {
                if self.goto(o, tree, loops, *node) {
                    continue;
                }
                let map = pairs(&loops[l].heads, vals);
                list.retain(|c| {
                    let next = o.ar.replace(*c, &map);
                    self.holds(o, tree, loops, *node, next, wanted.contains(c))
                });
            }
            if list.len() == before {
                return;
            }
        }
    }

    fn holds(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T, wanted: bool) -> bool {
        self.quick.supports(&mut o.ar, goal) || wanted && matches!(self.prove(o, tree, loops, node, goal, Limits::SHORT), Verdict::Unsat)
    }
    fn prove(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T, limits: Limits) -> Verdict {
        let mut facts = vec![];
        let mut at = node;
        while at != ROOT {
            match tree.nodes[at as usize].kind {
                NodeKind::Fact(f) => facts.push(f),
                NodeKind::Head(l) => facts.extend(&loops[l as usize].kept),
                NodeKind::Join { .. } => joined(&mut o.ar, tree, loops, at, 60, &mut facts),
                NodeKind::Root => {}
            }
            at = tree.nodes[at as usize].prev;
        }
        let limit = if limits.conflicts > 1000 { 260 } else { 80 };
        let mut facts = self.relevant(&o.ar, &facts, goal, limit);
        facts.push(o.ar.not(goal));
        self.solve(o, &facts, limits)
    }
    pub fn solve(&mut self, o: &mut Ops, facts: &[T], limits: Limits) -> Verdict {
        self.stats.solver_calls += 1;
        let mut ar = std::mem::take(&mut o.ar);
        let sh = o.sh;
        let verdict = if self.certify {
            let (v, p) = self.solver.solve_with_proof(&mut ar, facts, &mut Unfolder { sh, ops: o }, limits);
            if matches!(v, Verdict::Unsat) {
                let checked = check(&mut ar, facts, &p).unwrap_or_else(|e| panic!("proof rejected: {e}"));
                for (app, eq) in checked.unfoldings {
                    let again = crate::smt::Unfold::unfold(&mut Unfolder { sh, ops: o }, &mut ar, app);
                    assert_eq!(again, Some(eq), "unfolding differs");
                }
            }
            v
        } else {
            self.solver.solve(&mut ar, facts, &mut Unfolder { sh, ops: o }, limits)
        };
        o.ar = ar;
        verdict
    }

    fn relevant(&mut self, ar: &Arena, facts: &[T], goal: T, limit: usize) -> Vec<T> {
        let mut known: FxHashSet<T> = self.leaves(ar, goal).iter().copied().collect();
        let mut left: Vec<T> = vec![];
        let mut seen = FxHashSet::default();
        for f in facts {
            if seen.insert(*f) {
                left.push(*f);
            }
        }
        let mut out = vec![];
        for _ in 0..5 {
            let mut fresh = vec![];
            left.retain(|f| {
                let l = self.leaves(ar, *f);
                if out.len() < limit && (l.is_empty() || l.iter().any(|x| known.contains(x))) {
                    out.push(*f);
                    fresh.extend_from_slice(l);
                    return false;
                }
                true
            });
            if fresh.is_empty() || out.len() >= limit {
                break;
            }
            known.extend(fresh);
        }
        out
    }
    fn leaves(&mut self, ar: &Arena, t: T) -> &[T] {
        self.leaves.entry(t).or_insert_with(|| {
            let (mut out, mut stack, mut seen) = (vec![], vec![t], FxHashSet::default());
            while let Some(t) = stack.pop() {
                if !seen.insert(t) {
                    continue;
                }
                if ar.op(t) == Op::Sym {
                    out.push(t);
                }
                stack.extend_from_slice(ar.args(t));
            }
            out
        })
    }
}

fn pairs(a: &[T], b: &[T]) -> Vec<(T, T)> {
    a.iter().copied().zip(b.iter().copied()).filter(|x| x.0 != x.1).collect()
}

pub fn parts(ar: &mut Arena, g: T) -> Vec<T> {
    match ar.op(g) {
        Op::And => {
            let v = ar.args(g).to_vec();
            v.into_iter().flat_map(|x| parts(ar, x)).collect()
        }
        Op::Or => {
            let v = ar.args(g).to_vec();
            if let Some(i) = v.iter().position(|x| ar.op(*x) == Op::And) {
                let inner = ar.args(v[i]).to_vec();
                if inner.len() <= 6 {
                    return inner
                        .into_iter()
                        .flat_map(|x| {
                            let mut w = v.clone();
                            w[i] = x;
                            let y = ar.or(&w);
                            parts(ar, y)
                        })
                        .collect();
                }
            }
            vec![g]
        }
        _ => vec![g],
    }
}

fn joined(ar: &mut Arena, tree: &Tree, loops: &[Loop], join: u32, limit: usize, out: &mut Vec<T>) {
    let n = tree.nodes[join as usize];
    let NodeKind::Join { cond, a, b } = n.kind else { return };
    let not = ar.not(cond);
    for (given, end) in [(cond, a), (not, b)] {
        let mut list = vec![];
        for id in tree.between(end, n.prev) {
            match tree.nodes[id as usize].kind {
                NodeKind::Fact(f) => list.push(f),
                NodeKind::Head(l) => list.extend(&loops[l as usize].kept),
                NodeKind::Join { .. } => joined(ar, tree, loops, id, limit, &mut list),
                NodeKind::Root => {}
            }
        }
        let skip = list.len().saturating_sub(limit);
        for f in &list[skip..] {
            let f = ar.implies(given, *f);
            if f != Arena::TRUE {
                out.push(f);
            }
        }
    }
}

fn atoms(ar: &Arena, t: T, out: &mut Vec<T>) {
    match ar.op(t) {
        Op::Not | Op::And | Op::Or | Op::Iff => ar.args(t).iter().for_each(|a| atoms(ar, *a, out)),
        Op::Le => out.push(t),
        Op::Eq if ar.sort(ar.arg(t, 0)) == Sort::Int => out.push(t),
        _ => {}
    }
}

fn candidates(o: &mut Ops, tree: &Tree, l: &Loop) -> (Vec<T>, FxHashSet<T>) {
    let ar = &mut o.ar;
    let entry = pairs(&l.heads, &l.entry);
    let mut out: Vec<T> = vec![];
    let first: Vec<T> = l.leaves.iter().map(|t| ar.replace(*t, &entry)).collect();
    let mut allowed: FxHashSet<T> = FxHashSet::default();
    for h in &l.heads {
        syms(ar, *h, &mut |s| {
            allowed.insert(s);
        });
    }
    let (mut found, mut wanted) = (vec![], FxHashSet::default());
    l.wanted.iter().for_each(|h| atoms(ar, *h, &mut found));
    for a in std::mem::take(&mut found) {
        for c in weaker(ar, a) {
            if wanted.insert(c) {
                out.push(c);
            }
        }
    }
    for (t, e) in l.leaves.iter().zip(&first) {
        out.push(ar.le(*e, *t));
        out.push(ar.le(*t, *e));
    }
    for i in 0..l.leaves.len().min(5) {
        for j in 0..i {
            let (d, e) = (ar.sub(l.leaves[i], l.leaves[j]), ar.sub(first[i], first[j]));
            out.push(ar.le(d, e));
            out.push(ar.le(e, d));
            out.push(ar.le(l.leaves[i], l.leaves[j]));
            out.push(ar.le(l.leaves[j], l.leaves[i]));
        }
    }
    let start: Vec<(T, T)> = first.iter().copied().zip(l.leaves.iter().copied()).filter(|x| ar.as_int(x.0).is_none()).collect();
    let mut at = l.before;
    for _ in 0..ENTRY_FACTS {
        if at == ROOT || start.is_empty() {
            break;
        }
        if let NodeKind::Fact(f) = tree.nodes[at as usize].kind {
            let g = ar.replace(f, &start);
            if g != f {
                atoms(ar, g, &mut found);
            }
        }
        at = tree.nodes[at as usize].prev;
    }
    l.hints.iter().for_each(|h| atoms(ar, *h, &mut found));
    let mut seen = FxHashSet::default();
    for a in found {
        for c in weaker(ar, a) {
            if seen.insert(c) {
                out.push(c);
            }
        }
    }
    out.retain(|c| {
        let (mut inside, mut ok) = (false, true);
        syms(ar, *c, &mut |s| {
            inside |= allowed.contains(&s);
            ok &= s < l.first || allowed.contains(&s);
        });
        inside && ok && *c != Arena::TRUE && *c != Arena::FALSE
    });
    let mut unique = FxHashSet::default();
    out.retain(|c| unique.insert(*c));
    out.truncate(CANDIDATES);
    (out, wanted)
}
fn weaker(ar: &mut Arena, a: T) -> Vec<T> {
    let zero = ar.int(0);
    let mut out = vec![];
    if ar.op(a) == Op::Eq {
        let (x, y) = (ar.arg(a, 0), ar.arg(a, 1));
        out.push(ar.le(x, y));
        out.push(ar.le(y, x));
        return out;
    }
    let l = ar.arg(a, 0);
    out.push(a);
    let less = ar.add_k(l, -1);
    out.push(ar.le(less, zero));
    let n = ar.not(a);
    if ar.op(n) == Op::Le || ar.op(n) == Op::Not {
        let flip = ar.neg(l);
        out.push(ar.le(flip, zero));
        let next = ar.add_k(flip, 1);
        out.push(ar.le(next, zero));
    }
    out
}
fn syms(ar: &Arena, t: T, f: &mut dyn FnMut(T)) {
    let (mut stack, mut seen) = (vec![t], FxHashSet::default());
    while let Some(t) = stack.pop() {
        if seen.insert(t) {
            if ar.op(t) == Op::Sym {
                f(t);
            }
            stack.extend_from_slice(ar.args(t));
        }
    }
}
