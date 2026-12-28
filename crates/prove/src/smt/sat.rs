use super::egraph::{self, EGraph, Reason};
use super::rules::{self, Rule};
use super::simplex::{Bound, Failure, Farkas, Simplex, Source, Why};
use crate::rat::Rat;
use crate::term::{Arena, ByTerm, Lin, Op, Sort, T, gcd};
use std::cell::Cell;
use dream_base::{FxHashMap, FxHashSet};

pub type Lit = u32;
pub const NONE: u32 = u32::MAX;
const BY_CONGRUENCE: u32 = 1 << 31;
const MOST_WHOLES: usize = 3;
const EACH_NODE: u64 = 20;
const STEPS_OF_MATCHER: u64 = 8;
const HUGE_FACTOR: i128 = 1 << 48;
#[inline]
pub fn neg(l: Lit) -> Lit {
    l ^ 1
}
#[inline]
pub fn var(l: Lit) -> usize {
    (l >> 1) as usize
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Opened {
    Always,
    Large,
    Steps,
}

pub trait Unfold {
    fn unfold(&mut self, ar: &mut Arena, app: T) -> Option<T>;
    fn opened(&self, _: &Arena, _: T) -> Opened {
        Opened::Always
    }
}
impl Unfold for () {
    fn unfold(&mut self, _: &mut Arena, _: T) -> Option<T> {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    pub conflicts: u32,
    pub rounds: u32,
    pub instances: u32,
    pub work: u64,
    pub nodes: u32,
    pub depth: u8,
    pub large: bool,
    pub steps: bool,
    pub alike: bool,
    pub whole: bool,
}
impl Default for Limits {
    fn default() -> Limits {
        Limits::FULL
    }
}
impl Limits {
    fn opens(self) -> Opened {
        match self {
            Limits { steps: true, .. } => Opened::Steps,
            Limits { large: true, .. } => Opened::Large,
            _ => Opened::Always,
        }
    }
    pub const FULL: Limits = Limits { conflicts: 6000, rounds: 400, instances: 1500, work: 4_000_000, nodes: 12_000, depth: 4, large: true, steps: false, alike: false, whole: false };
    pub const DEEP: Limits = Limits { conflicts: 1500, rounds: 200, instances: 600, work: 1_000_000, nodes: 6_000, depth: 4, large: false, steps: false, alike: false, whole: false };
    pub const PART: Limits = Limits { large: true, ..Limits::DEEP };
    pub const OPEN: Limits = Limits { conflicts: 400, rounds: 60, instances: 200, work: 100_000, nodes: 3_000, depth: 4, large: true, steps: false, alike: false, whole: false };
    pub const NEAR: Limits = Limits { conflicts: 1500, rounds: 120, instances: 300, work: 400_000, nodes: 4_000, depth: 1, large: false, steps: false, alike: false, whole: false };
    pub const LIKE: Limits = Limits { alike: true, ..Limits::NEAR };
    pub const SOON: Limits = Limits { work: 100_000, ..Limits::LIKE };
    pub const BARE: Limits = Limits { conflicts: 400, rounds: 60, instances: 200, work: 100_000, nodes: 3_000, depth: 0, large: false, steps: false, alike: false, whole: false };
    pub const STEPS: Limits = Limits { steps: true, ..Limits::PART };
    pub const WHOLE: Limits = Limits { whole: true, ..Limits::PART };
    pub const LITTLE: Limits = Limits { depth: 2, large: true, ..Limits::BARE };
    pub const SHORT: Limits = Limits { conflicts: 100, rounds: 40, instances: 120, work: 20_000, nodes: 2_500, depth: 1, large: true, steps: false, alike: false, whole: false };
}

const MASKS_OF_ALL: u64 = 40;

pub(super) struct Before {
    model: Box<Model>,
    stopped_early: bool,
    farther: usize,
}

#[derive(Clone, Debug, Default)]
pub struct Model {
    pub ints: FxHashMap<T, i128>,
    pub bools: FxHashMap<T, bool>,
}
#[derive(Debug)]
pub enum Verdict {
    Unsat,
    Unknown(Box<Model>),
    Exhausted,
}

#[derive(Clone, Debug)]
pub enum Origin {
    Input(T),
    Definition(T),
    Rule(Rule),
    Instance(T, Vec<T>),
    Unfold(T, T),
    Congruence,
    Arithmetic,
    Learned,
}
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Origin2 {
    Lit(Lit),
    Low(T),
    High(T),
}
#[derive(Clone, Debug)]
pub struct Step {
    pub origin: Origin,
    clause: (u32, u32),
    from: (u32, u32),
}
#[derive(Clone, Debug, Default)]
pub struct Proof {
    pub atoms: Vec<T>,
    pub steps: Vec<Step>,
    lits: Vec<Lit>,
    items: Vec<(Origin2, Rat)>,
    earlier: Vec<u32>,
}

impl Proof {
    pub fn clause(&self, s: &Step) -> &[Lit] {
        &self.lits[s.clause.0 as usize..s.clause.1 as usize]
    }
    pub fn items(&self, s: &Step) -> &[(Origin2, Rat)] {
        if matches!(s.origin, Origin::Arithmetic) { &self.items[s.from.0 as usize..s.from.1 as usize] } else { &[] }
    }
    pub fn earlier(&self, s: &Step) -> &[u32] {
        if matches!(s.origin, Origin::Learned) { &self.earlier[s.from.0 as usize..s.from.1 as usize] } else { &[] }
    }
    fn push(&mut self, origin: Origin, clause: &[Lit], from: (u32, u32)) -> u32 {
        let start = self.lits.len() as u32;
        self.lits.extend_from_slice(clause);
        self.steps.push(Step { origin, clause: (start, self.lits.len() as u32), from });
        self.steps.len() as u32 - 1
    }
    pub fn state(&mut self, origin: Origin, clause: &[Lit]) -> u32 {
        self.push(origin, clause, (0, 0))
    }
    pub fn add_up(&mut self, clause: &[Lit], items: impl IntoIterator<Item = (Origin2, Rat)>) -> u32 {
        let start = self.items.len() as u32;
        self.items.extend(items);
        self.push(Origin::Arithmetic, clause, (start, self.items.len() as u32))
    }
    pub fn follow(&mut self, clause: &[Lit], earlier: impl IntoIterator<Item = u32>) -> u32 {
        let start = self.earlier.len() as u32;
        self.earlier.extend(earlier);
        self.push(Origin::Learned, clause, (start, self.earlier.len() as u32))
    }
    fn marked(&self) -> Vec<u32> {
        let mut place = vec![NONE; self.steps.len()];
        self.steps.iter().position(|s| self.clause(s).is_empty()).into_iter().for_each(|i| place[i] = 0);
        for (i, s) in self.steps.iter().enumerate().rev() {
            if place[i] != NONE {
                self.earlier(s).iter().for_each(|e| place[*e as usize] = 0);
            }
        }
        place
    }
    pub fn inputs(&self) -> FxHashSet<T> {
        let marked = self.marked();
        self.steps.iter().zip(marked).filter(|(_, m)| *m != NONE).filter_map(|(s, _)| if let Origin::Input(t) = s.origin { Some(t) } else { None }).collect()
    }
    pub fn needed(&self) -> Proof {
        let mut place = self.marked();
        let mut out = Proof { atoms: self.atoms.clone(), ..Proof::default() };
        for (i, s) in self.steps.iter().enumerate() {
            if place[i] == NONE {
                continue;
            }
            let c = self.clause(s);
            place[i] = match &s.origin {
                Origin::Learned => out.follow(c, self.earlier(s).iter().map(|e| place[*e as usize])),
                Origin::Arithmetic => out.add_up(c, self.items(s).iter().copied()),
                o => out.state(o.clone(), c),
            };
        }
        out
    }
}

#[derive(Default)]
struct Log {
    proof: Proof,
    step_of: Vec<u32>,
    alone: Vec<u32>,
    used: Vec<u32>,
}

#[derive(Clone, Copy)]
struct Clause {
    start: u32,
    len: u32,
}
#[derive(Clone, Copy)]
struct Mark {
    trail: usize,
    egraph: usize,
    simplex: usize,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Task {
    Rule(Rule),
    Unfold(T),
}

#[derive(Clone, Copy)]
enum Cut {
    Unknown,
    Nothing,
    At { form: u32, value: i128, scale: Rat },
}

pub(super) enum Stop {
    Conflict(Vec<Lit>, u32),
    Exhausted,
}

#[inline]
fn sooner(a: (f64, u32), b: (f64, u32)) -> bool {
    a.0 > b.0 || a.0 == b.0 && a.1 < b.1
}

#[derive(Default)]
pub struct Solver {
    pub(super) atoms: Vec<T>,
    pub(super) var_of: ByTerm,
    pub(super) val: Vec<i8>,
    level: Vec<u32>,
    reason: Vec<u32>,
    pub(super) phase: Vec<bool>,
    activity: Vec<f64>,
    order: Vec<(f64, u32)>,
    place: Vec<u32>,
    cuts: Vec<Cut>,
    bump: f64,
    trail: Vec<Lit>,
    marks: Vec<Mark>,
    qhead: usize,
    thead: usize,
    clauses: Vec<Clause>,
    lits: Vec<Lit>,
    watches: Vec<Vec<(u32, Lit)>>,
    seen: Vec<bool>,
    pub(super) eg: EGraph,
    pub(super) sx: Simplex,
    pub(super) avar: ByTerm,
    pub(super) aterm: Vec<T>,
    forms: FxHashMap<T, u32>,
    bounds_on: Vec<Vec<(u32, i128)>>,
    pub(super) node_gen: Vec<u8>,
    pub(super) cur_gen: u8,
    pub(super) pending: Vec<(Task, u8)>,
    pub(super) done: FxHashSet<Task>,
    sums: Vec<(T, i128, Vec<T>, u8)>,
    divided: FxHashSet<(T, i128)>,
    pub(super) factored: FxHashMap<(T, T, T), T>,
    pub(super) instances: FxHashSet<(T, Vec<T>)>,
    pub(super) splits: FxHashMap<T, u32>,
    pub(super) touched: FxHashSet<(u32, u32)>,
    pub(super) foralls: Vec<(T, u8)>,
    pub farther: Vec<T>,
    pub stopped_early: Cell<bool>,
    pub(super) before_masks: Option<Before>,
    pub cut_in_masks: bool,
    unsat: bool,
    broken: bool,
    pub(super) limits: Option<Limits>,
    pub(super) steps_left: u64,
    pub conflicts: u32,
    pub rounds: u32,
    log: Option<Log>,
}

impl Solver {
    fn clear(&mut self) {
        self.atoms.clear();
        self.var_of.clear();
        self.val.clear();
        self.level.clear();
        self.reason.clear();
        self.phase.clear();
        self.activity.clear();
        self.order.clear();
        self.place.clear();
        self.cuts.clear();
        self.bump = 1.0;
        self.trail.clear();
        self.marks.clear();
        self.qhead = 0;
        self.thead = 0;
        self.clauses.clear();
        self.lits.clear();
        self.watches.iter_mut().for_each(|w| w.clear());
        self.seen.clear();
        self.eg.clear();
        self.sx.clear();
        self.avar.clear();
        self.aterm.clear();
        self.forms.clear();
        self.bounds_on.clear();
        self.node_gen.clear();
        self.cur_gen = 0;
        self.pending.clear();
        self.done.clear();
        self.sums.clear();
        self.divided.clear();
        self.factored.clear();
        self.instances.clear();
        self.splits.clear();
        self.touched.clear();
        self.foralls.clear();
        self.farther.clear();
        self.stopped_early.set(false);
        self.before_masks = None;
        self.cut_in_masks = false;
        self.unsat = false;
        self.broken = false;
        self.conflicts = 0;
        self.rounds = 0;
    }

    pub fn solve(&mut self, ar: &mut Arena, facts: &[T], unfold: &mut dyn Unfold, limits: Limits) -> Verdict {
        self.log = None;
        self.run(ar, facts, unfold, limits)
    }
    pub fn solve_with_proof(&mut self, ar: &mut Arena, facts: &[T], unfold: &mut dyn Unfold, limits: Limits) -> (Verdict, Proof) {
        self.log = Some(Log::default());
        let v = self.run(ar, facts, unfold, limits);
        let mut p = self.log.take().unwrap().proof;
        p.atoms = std::mem::take(&mut self.atoms);
        (v, p)
    }

    fn run(&mut self, ar: &mut Arena, facts: &[T], unfold: &mut dyn Unfold, limits: Limits) -> Verdict {
        self.steps_left = STEPS_OF_MATCHER * limits.work;
        let verdict = self.search(ar, facts, unfold, limits);
        let Some(before) = self.before_masks.take().filter(|_| !matches!(verdict, Verdict::Unsat)) else { return verdict };
        self.stopped_early.set(before.stopped_early);
        self.farther.truncate(before.farther);
        self.cut_in_masks = matches!(verdict, Verdict::Exhausted);
        if self.cut_in_masks { Verdict::Unknown(before.model) } else { verdict }
    }
    fn search(&mut self, ar: &mut Arena, facts: &[T], unfold: &mut dyn Unfold, limits: Limits) -> Verdict {
        self.clear();
        self.limits = Some(limits);
        for t in [Arena::TRUE, Arena::FALSE] {
            self.eg.add(ar, t, NONE);
            self.node_gen.push(0);
        }
        let l = self.lit(ar, Arena::TRUE);
        self.add_clause(vec![l], Origin::Definition(Arena::TRUE));
        for &f in facts {
            self.add_terms(ar, &[f], Origin::Input(f));
        }
        loop {
            if self.broken {
                return Verdict::Exhausted;
            }
            if self.unsat {
                return Verdict::Unsat;
            }
            match self.propagate(ar) {
                Err(Stop::Exhausted) => return Verdict::Exhausted,
                Err(Stop::Conflict(c, step)) => {
                    self.conflicts += 1;
                    if self.conflicts > limits.conflicts {
                        return Verdict::Exhausted;
                    }
                    if !self.resolve(ar, c, step) {
                        return Verdict::Unsat;
                    }
                    continue;
                }
                Ok(()) => {}
            }
            if !self.pending.is_empty() {
                self.rounds += 1;
                if self.rounds > limits.rounds * 4 || self.eg.nodes.len() > limits.nodes as usize {
                    return Verdict::Exhausted;
                }
                let tasks = std::mem::take(&mut self.pending);
                self.backtrack(0);
                self.pending = tasks;
                self.flush(ar, unfold);
                continue;
            }
            if self.decide() {
                continue;
            }
            self.rounds += 1;
            if self.rounds > limits.rounds || self.eg.nodes.len() > limits.nodes as usize {
                return Verdict::Exhausted;
            }
            match self.final_check(ar) {
                None => return Verdict::Exhausted,
                Some(true) => {}
                Some(false) => {
                    return Verdict::Unknown(Box::new(self.model(ar)));
                }
            }
        }
    }

    pub fn effort(&self) -> u64 {
        self.sx.work + self.eg.nodes.len() as u64 * EACH_NODE + self.lits.len() as u64
    }

    pub(super) fn masks_begin(&mut self, ar: &Arena) {
        if self.before_masks.is_none() {
            self.before_masks = Some(Before { model: Box::new(self.model(ar)), stopped_early: self.stopped_early.get(), farther: self.farther.len() });
            let limits = self.limits.as_mut().unwrap();
            limits.work = limits.work.min(self.sx.work + limits.work / MASKS_OF_ALL);
        }
    }

    fn model(&self, ar: &Arena) -> Model {
        let mut m = Model::default();
        for (v, &t) in (0..).zip(&self.aterm).filter(|x| self.avar.get(x.1) == Some(&x.0)) {
            m.ints.insert(t, self.sx.value(v).floor().unwrap_or(i128::MAX));
        }
        for (i, &t) in self.atoms.iter().enumerate() {
            if self.val[i] != 0 && !matches!(ar.op(t), Op::True) {
                m.bools.insert(t, self.val[i] > 0);
            }
        }
        m
    }

    fn flush(&mut self, ar: &mut Arena, unfold: &mut dyn Unfold) {
        for (task, g) in std::mem::take(&mut self.pending) {
            if !self.done.insert(task) {
                continue;
            }
            self.cur_gen = g.saturating_add(!matches!(task, Task::Rule(r) if r.descends()) as u8);
            match task {
                Task::Rule(r) => self.add_rule(ar, r),
                Task::Unfold(t) if unfold.opened(ar, t) > self.limits.unwrap().opens() => self.farther.push(t),
                Task::Unfold(t) => {
                    if let Some(f) = unfold.unfold(ar, t) {
                        self.add_terms(ar, &[f], Origin::Unfold(t, f));
                    }
                }
            }
        }
        self.cur_gen = 0;
    }
    pub(super) fn later(&mut self, r: Rule, g: u8) {
        if !self.done.contains(&Task::Rule(r)) {
            self.pending.push((Task::Rule(r), g));
        }
    }
    pub(super) fn add_rule(&mut self, ar: &mut Arena, r: Rule) {
        let c = rules::clause(ar, r);
        self.add_terms(ar, &c, Origin::Rule(r));
    }
    pub(super) fn add_terms(&mut self, ar: &mut Arena, c: &[T], origin: Origin) {
        if c.contains(&Arena::TRUE) {
            return;
        }
        let mut ls: Vec<Lit> = c.iter().filter(|t| **t != Arena::FALSE).map(|t| self.lit(ar, *t)).collect();
        ls.sort();
        ls.dedup();
        if ls.windows(2).any(|w| w[0] ^ 1 == w[1]) {
            return;
        }
        self.add_clause(ls, origin);
    }
    fn record(&mut self, clause: &[Lit], origin: Origin) -> u32 {
        self.log.as_mut().map_or(NONE, |p| p.proof.state(origin, clause))
    }
    #[cold]
    fn settle(&mut self, l: Lit, reason: u32) {
        let log = self.log.as_mut().unwrap();
        let (c, step) = (self.clauses[reason as usize], log.step_of[reason as usize]);
        let others = self.lits[c.start as usize..(c.start + c.len) as usize].iter().filter(|x| **x != l);
        let step = if c.len == 1 { step } else { log.proof.follow(&[l], others.map(|x| log.alone[var(*x)]).chain([step])) };
        if log.alone.len() <= var(l) {
            log.alone.resize(self.atoms.len(), NONE);
        }
        log.alone[var(l)] = step;
    }
    fn add_clause(&mut self, mut ls: Vec<Lit>, origin: Origin) {
        debug_assert!(self.marks.is_empty());
        let mut step = self.record(&ls, origin);
        if ls.iter().any(|&l| self.value(l) > 0) {
            return;
        }
        let mut false_ones = vec![];
        ls.retain(|&l| {
            let open = self.value(l) == 0;
            if !open {
                false_ones.push(l);
            }
            open
        });
        if let (Some(log), false) = (&mut self.log, false_ones.is_empty()) {
            step = log.proof.follow(&ls, false_ones.iter().map(|l| log.alone[var(*l)]).chain([step]));
        }
        match ls[..] {
            [] => self.unsat = true,
            [l] => {
                let c = self.store(&[l], step);
                self.enqueue(l, c);
            }
            _ => {
                let c = self.store(&ls, step);
                self.watch(c);
            }
        }
    }
    fn store(&mut self, ls: &[Lit], step: u32) -> u32 {
        if let Some(log) = &mut self.log {
            log.step_of.push(step);
        }
        self.clauses.push(Clause { start: self.lits.len() as u32, len: ls.len() as u32 });
        self.lits.extend_from_slice(ls);
        self.clauses.len() as u32 - 1
    }
    fn watch(&mut self, c: u32) {
        let s = self.clauses[c as usize].start as usize;
        let (a, b) = (self.lits[s], self.lits[s + 1]);
        self.watches[a as usize].push((c, b));
        self.watches[b as usize].push((c, a));
    }
    #[inline]
    pub(super) fn value(&self, l: Lit) -> i8 {
        let v = self.val[var(l)];
        if l & 1 == 1 { -v } else { v }
    }
    fn enqueue(&mut self, l: Lit, reason: u32) {
        debug_assert_eq!(self.value(l), 0);
        let v = var(l);
        self.val[v] = if l & 1 == 1 { -1 } else { 1 };
        self.level[v] = self.marks.len() as u32;
        self.reason[v] = reason;
        self.phase[v] = l & 1 == 0;
        self.trail.push(l);
        if self.marks.is_empty() && self.log.is_some() {
            self.settle(l, reason);
        }
    }

    pub(super) fn lit(&mut self, ar: &mut Arena, t: T) -> Lit {
        if ar.op(t) == Op::Not {
            let a = ar.arg(t, 0);
            return neg(self.lit(ar, a));
        }
        if t == Arena::FALSE {
            return neg(self.lit(ar, Arena::TRUE));
        }
        if let Some(v) = self.var_of.get(&t) {
            return v * 2;
        }
        let v = self.atoms.len() as u32;
        self.atoms.push(t);
        self.var_of.insert(t, v);
        self.val.push(0);
        self.level.push(0);
        self.reason.push(NONE);
        self.phase.push(false);
        self.activity.push(0.0);
        self.cuts.push(Cut::Unknown);
        self.place.push(self.order.len() as u32);
        self.order.push((0.0, v));
        self.sift_up(self.order.len() - 1);
        self.seen.push(false);
        let need = self.atoms.len() * 2;
        if self.watches.len() < need {
            self.watches.resize(need, vec![]);
        }
        match ar.op(t) {
            Op::True => {}
            Op::Le => {
                let x = ar.arg(t, 0);
                let l = ar.lin(x);
                if let Some((f, g)) = self.form(ar, &l) {
                    debug_assert_eq!(g, 1);
                    self.bounds_on[f as usize].push((v, -l.k));
                }
            }
            Op::And | Op::Or | Op::Iff | Op::Ite => {
                for c in rules::definition(ar, t) {
                    self.add_terms(ar, &c, Origin::Definition(t));
                }
            }
            Op::Forall => {
                self.foralls.push((t, self.cur_gen));
                let patterns = super::ematch::patterns(ar, t);
                for &g in &patterns.ground {
                    self.enode(ar, g);
                }
                ar.patterns.insert(t, patterns);
            }
            _ => {
                self.enode(ar, t);
            }
        }
        v * 2
    }

    pub(super) fn enode(&mut self, ar: &mut Arena, t: T) -> u32 {
        if let Some(n) = self.eg.of.get(&t) {
            return *n;
        }
        let mut lit = NONE;
        if ar.sort(t) == Sort::Bool {
            if !egraph::is_opaque(ar, t) && !self.var_of.contains_key(&t) {
                self.lit(ar, t);
                return self.eg.of[&t];
            }
            lit = self.lit(ar, t);
            if let Some(n) = self.eg.of.get(&t) {
                return *n;
            }
        }
        if !egraph::is_opaque(ar, t) {
            for i in 0..ar.args(t).len() {
                let a = ar.arg(t, i);
                self.enode(ar, a);
            }
        }
        let n = self.eg.add(ar, t, lit);
        self.node_gen.push(self.cur_gen);
        if ar.sort(t) == Sort::Int && ar.op(t) != Op::Lin {
            self.arith_var(ar, t);
        }
        if lit != NONE && self.value(lit) != 0 {
            let l = if self.value(lit) > 0 { lit } else { neg(lit) };
            let k = self.eg.of[&if self.value(lit) > 0 { Arena::TRUE } else { Arena::FALSE }];
            self.eg.merge(n, k, Reason::Lit(l));
        }
        self.on_node(ar, t);
        n
    }

    fn arith_var(&mut self, ar: &Arena, t: T) -> u32 {
        if let Some(v) = self.avar.get(&t) {
            return *v;
        }
        let (lo, hi) = ar.range(t);
        let v = self.sx.new_var(lo, hi);
        self.avar.insert(t, v);
        self.aterm.push(t);
        self.bounds_on.push(vec![]);
        v
    }
    fn form(&mut self, ar: &mut Arena, l: &Lin) -> Option<(u32, i128)> {
        for &(t, _) in &l.v {
            self.enode(ar, t);
        }
        self.form_ready(ar, l)
    }
    fn form_ready(&mut self, ar: &mut Arena, l: &Lin) -> Option<(u32, i128)> {
        let g = l.v.iter().fold(0, |g, x| gcd(g, x.1));
        let g = if l.v[0].1 < 0 { -g } else { g };
        if l.v.len() == 1 {
            return Some((self.avar[&l.v[0].0], g));
        }
        let key = ar.mk_lin(&Lin { k: 0, v: l.v.iter().map(|x| (x.0, x.1 / g)).collect() });
        if let Some(v) = self.forms.get(&key) {
            return Some((*v, g));
        }
        let form: Vec<(u32, i128)> = l.v.iter().map(|x| (self.avar[&x.0], x.1 / g)).collect();
        match self.sx.new_row(&form) {
            Ok(v) => {
                if ar.args(key).iter().any(|t| matches!(ar.op(*t), Op::Div | Op::Mul)) {
                    let (lo, hi) = ar.range(key);
                    self.sx.confine(v, lo, hi);
                }
                self.forms.insert(key, v);
                self.aterm.push(key);
                self.bounds_on.push(vec![]);
                Some((v, g))
            }
            Err(_) => {
                self.broken = true;
                None
            }
        }
    }
    pub(super) fn arith_value(&self, ar: &Arena, t: T) -> Option<Rat> {
        if ar.op(t) != Op::Lin {
            return Some(self.sx.value(*self.avar.get(&t)?));
        }
        let mut r = Rat::whole(ar.lin_const(t)).ok()?;
        for (a, c) in ar.args(t).iter().zip(ar.lin_coefs(t)) {
            r = r.add(self.sx.value(*self.avar.get(a)?).mul(Rat::whole(*c).ok()?).ok()?).ok()?;
        }
        Some(r)
    }

    fn wholes(&mut self, ar: &Arena, t: T, d: i128, g: u8) {
        let first = ar.arg(t, 0);
        if ar.op(first) == Op::Lin {
            let parts: Vec<T> = ar.lin(first).v.iter().filter(|x| x.1 % d != 0).map(|x| x.0).collect();
            if !matches!(parts.len(), 2..=MOST_WHOLES) {
                return;
            }
            self.sums.push((t, d, parts, g));
        } else {
            self.divided.insert((first, d));
        }
        for i in 0..self.sums.len() {
            let (t, by, parts, g) = &self.sums[i];
            if *by == d && parts.iter().all(|x| self.divided.contains(&(*x, d))) {
                self.later(Rule::DivOfWholes(*t), *g);
            }
        }
    }
    fn joined(&mut self, ar: &Arena, t: T) {
        for second in [false, true] {
            if ar.lowest_bit(ar.arg(t, second as usize)).is_some() {
                self.later(Rule::Joined(t, second), self.cur_gen);
            }
        }
    }
    fn on_node(&mut self, ar: &mut Arena, t: T) {
        let g = self.cur_gen;
        let first = if ar.args(t).is_empty() { t } else { ar.arg(t, 0) };
        match ar.op(t) {
            Op::Ite if ar.sort(t) != Sort::Bool => {
                self.later(Rule::IteThen(t), g);
                self.later(Rule::IteElse(t), g);
            }
            Op::Eq if ar.sort(first) != Sort::Bool => {
                let (a, b) = (first, ar.arg(t, 1));
                let canon = ar.eq(a, b);
                if canon == Arena::FALSE || canon != t && ar.sort(a) == Sort::Val {
                    self.later(Rule::MkInjective(a, b), g);
                }
            }
            Op::Div => {
                for r in [Rule::DivLow(t), Rule::DivHigh(t), Rule::DivNegLow(t), Rule::DivNegHigh(t), Rule::DivShrinks(t)] {
                    self.later(r, g);
                }
                if ar.range(t).0 < 0 {
                    self.later(Rule::DivNonNeg(t), g);
                }
                match ar.as_int(ar.arg(t, 1)) {
                    None => self.later(Rule::DivAtMost(t), g),
                    Some(d) if d > 0 => {
                        let left = ar.lin(first).add_scaled(-d, &ar.lin(t));
                        left.filter(|l| l.v.len() > 1).and_then(|l| self.form(ar, &l));
                        if d > 1 {
                            self.wholes(ar, t, d, g);
                        }
                    }
                    _ => {}
                }
            }
            Op::Rem => {
                self.later(Rule::RemDef(t), g);
                self.later(Rule::RemSmall(t), g);
            }
            Op::Wrap => {
                self.later(Rule::WrapExact(t), g);
                if rules::one_shifted(ar, first) {
                    self.later(Rule::OneFits(t), g);
                }
                if self.limits.is_some_and(|l| l.large) || ar.lin(first).v.iter().all(|x| x.1.abs() < HUGE_FACTOR) {
                    self.later(Rule::WrapDef(t), g);
                } else {
                    self.stopped_early.set(true);
                }
            }
            Op::Shl => self.later(Rule::ShlGrows(t), g),
            Op::Shr => {
                self.later(Rule::ShrLow(t), g);
                self.later(Rule::ShrHigh(t), g);
                self.later(Rule::ShrBelow(t), g);
            }
            Op::BitAnd => {
                self.later(Rule::AndBelow(t, false), g);
                self.later(Rule::AndBelow(t, true), g);
                for second in [false, true] {
                    if rules::masks_one(ar, ar.arg(t, second as usize)) {
                        self.later(Rule::Masked(t, second, false), g);
                        self.later(Rule::Masked(t, second, true), g);
                    }
                }
            }
            Op::BitOr => {
                self.later(Rule::OrAbove(t, false), g);
                self.later(Rule::OrAbove(t, true), g);
                self.later(Rule::OrBelow(t), g);
                self.joined(ar, t);
            }
            Op::BitXor => {
                self.later(Rule::XorBelow(t), g);
                self.joined(ar, t);
            }
            Op::Len => match ar.op(first) {
                Op::Sub => self.later(Rule::LenSub(t), g),
                Op::Rep => self.later(Rule::LenRep(t), g),
                _ => {}
            },
            Op::Sub => {
                match ar.op(first) {
                    Op::Sub => self.later(Rule::SubSub(t), g),
                    Op::Store => {
                        self.later(Rule::SubStore(t, true), g);
                        self.later(Rule::SubStore(t, false), g);
                    }
                    _ => {}
                }
                if ar.as_int(ar.arg(t, 1)) == Some(0) {
                    self.later(Rule::SubWhole(t), g);
                }
            }
            Op::Sel => match ar.op(first) {
                Op::Store => {
                    self.later(Rule::SelStoreSame(t), g);
                    self.later(Rule::SelStoreOther(t), g);
                }
                Op::Sub => self.later(Rule::SelSub(t), g),
                Op::Cat => {
                    self.later(Rule::SelCatLeft(t), g);
                    self.later(Rule::SelCatRight(t), g);
                }
                Op::Rep => self.later(Rule::SelRep(t), g),
                Op::Lit => {
                    for k in 0..ar.args(first).len().min(32) {
                        self.later(Rule::SelLit(t, k as u32), g);
                    }
                }
                _ => {}
            },
            Op::Cnt => {
                self.later(Rule::CntEmpty(t), g);
                match ar.op(first) {
                    Op::Store => self.later(Rule::CntStore(t), g),
                    Op::Cat => self.later(Rule::CntCat(t), g),
                    Op::Rep => self.later(Rule::CntRep(t), g),
                    Op::Lit => self.later(Rule::CntLit(t), g),
                    Op::Sub => {
                        self.later(Rule::CntWhole(t), g);
                        self.later(Rule::CntSingle(t), g);
                    }
                    _ => {}
                }
            }
            Op::App if g < self.limits.unwrap().depth => self.pending.push((Task::Unfold(t), g)),
            Op::App => self.farther.push(t),
            _ => {}
        }
    }

    fn assign_theory(&mut self, ar: &mut Arena, l: Lit) -> Result<(), Stop> {
        let v = var(l);
        let (t, truth) = (self.atoms[v], l & 1 == 0);
        if let Some(&n) = self.eg.of.get(&t) {
            let k = self.eg.of[&if truth { Arena::TRUE } else { Arena::FALSE }];
            self.eg.merge(n, k, Reason::Lit(l));
        }
        let g = match self.eg.of.get(&t) {
            Some(n) => self.node_gen[*n as usize],
            None if ar.op(t) == Op::Forall && !truth => self.foralls.iter().find(|f| f.0 == t).map_or(0, |f| f.1),
            None => 0,
        };
        if truth && ar.op(t) == Op::Eq {
            let (a, b) = (self.eg.of[&ar.arg(t, 0)], self.eg.of[&ar.arg(t, 1)]);
            self.eg.merge(a, b, Reason::Lit(l));
        }
        match ar.op(t) {
            Op::Le => {
                if let Cut::At { form, value, .. } = self.cut(ar, v) {
                    self.bound(form, truth, if truth { value } else { value + 1 }, Why::Lit(l, Rat::ONE))?;
                }
            }
            Op::Eq if ar.sort(ar.arg(t, 0)) == Sort::Int && truth => {
                if let Cut::At { form, value, scale } = self.cut(ar, v) {
                    self.bound(form, true, value, Why::Lit(l, scale))?;
                    self.bound(form, false, value, Why::Lit(l, scale.neg()))?;
                }
            }
            Op::Eq if !truth && ar.is_seq(ar.arg(t, 0)) => self.later(Rule::SeqExt(ar.arg(t, 0), ar.arg(t, 1)), g),
            Op::Forall if !truth => self.later(Rule::Skolem(t), g),
            Op::Sorted => self.later(if truth { Rule::SortedPos(t) } else { Rule::SortedNeg(t) }, g),
            Op::Perm => self.later(if truth { Rule::PermLen(t) } else { Rule::PermNeg(t) }, g),
            _ => {}
        }
        Ok(())
    }
    fn cut(&mut self, ar: &mut Arena, v: usize) -> Cut {
        if let Cut::Unknown = self.cuts[v] {
            let t = self.atoms[v];
            let a = ar.lin(ar.arg(t, 0));
            let lin = if ar.op(t) == Op::Eq { a.add_scaled(-1, &ar.lin(ar.arg(t, 1))).filter(|l| !l.v.is_empty()) } else { Some(a) };
            self.cuts[v] = Cut::Nothing;
            if let Some(lin) = lin
                && let Some((form, s)) = self.form_ready(ar, &lin)
                && lin.k % s == 0
                && let Ok(scale) = Rat::new(1, s)
            {
                self.cuts[v] = Cut::At { form, value: -lin.k / s, scale };
            }
        }
        self.cuts[v]
    }
    fn bound(&mut self, f: u32, upper: bool, v: i128, why: Why) -> Result<(), Stop> {
        match self.sx.assert(f, upper, Bound { v, why }) {
            Ok(true) => {}
            Ok(false) => return Ok(()),
            Err(e) => return Err(self.arith_conflict(e)),
        }
        let Why::Lit(l, w) = why else { return Ok(()) };
        for i in 0..self.bounds_on[f as usize].len() {
            let (a, k) = self.bounds_on[f as usize][i];
            if self.val[a as usize] != 0 {
                continue;
            }
            let p = if upper && v <= k {
                a * 2
            } else if !upper && v > k {
                a * 2 + 1
            } else {
                continue;
            };
            let c = [neg(l), p];
            let step = self.log.as_mut().map_or(NONE, |log| log.proof.add_up(&c, [(Origin2::Lit(l), w), (Origin2::Lit(neg(p)), Rat::ONE)]));
            let id = self.store(&c, step);
            self.enqueue(p, id);
        }
        Ok(())
    }
    fn arith_conflict(&mut self, e: Failure) -> Stop {
        let Failure::Conflict(f) = e else { return Stop::Exhausted };
        let (c, step) = self.farkas_clause(&f);
        Stop::Conflict(c, step)
    }
    fn farkas_clause(&mut self, f: &Farkas) -> (Vec<Lit>, u32) {
        let mut c: Vec<Lit> = f.iter().filter_map(|x| if let Source::Lit(l) = x.0 { Some(neg(l)) } else { None }).collect();
        c.sort();
        c.dedup();
        let Some(log) = &mut self.log else { return (c, NONE) };
        let of = |s: Source| match s {
            Source::Lit(l) => Origin2::Lit(l),
            Source::Low(v) => Origin2::Low(self.aterm[v as usize]),
            Source::High(v) => Origin2::High(self.aterm[v as usize]),
        };
        let step = log.proof.add_up(&c, f.iter().map(|(s, r)| (of(*s), *r)));
        (c, step)
    }

    fn propagate(&mut self, ar: &mut Arena) -> Result<(), Stop> {
        loop {
            if let Some(c) = self.bcp() {
                let s = self.clauses[c as usize];
                let step = self.log.as_ref().map_or(NONE, |log| log.step_of[c as usize]);
                return Err(Stop::Conflict(self.lits[s.start as usize..(s.start + s.len) as usize].to_vec(), step));
            }
            if self.thead < self.trail.len() {
                let l = self.trail[self.thead];
                self.thead += 1;
                self.sx.work += 4;
                self.assign_theory(ar, l)?;
                continue;
            }
            if let Err(ants) = self.eg.propagate(ar) {
                let c: Vec<Lit> = ants.into_iter().map(neg).collect();
                let step = self.record(&c, Origin::Congruence);
                return Err(Stop::Conflict(c, step));
            }
            let mut truths = std::mem::take(&mut self.eg.truths);
            for &n in &truths {
                let l = self.eg.nodes[n as usize].lit;
                let k = self.eg.nodes[self.eg.root(n) as usize].konst;
                if self.value(l) != 0 || k == NONE {
                    continue;
                }
                let p = if self.eg.nodes[k as usize].t == Arena::TRUE { l } else { neg(l) };
                let is_needed_now = self.marks.is_empty() && self.log.is_some();
                let reason = if is_needed_now { self.congruence(ar, n, p) } else { BY_CONGRUENCE | n };
                self.enqueue(p, reason);
            }
            truths.clear();
            self.eg.truths = truths;
            if self.qhead < self.trail.len() {
                continue;
            }
            match self.sx.check(self.limits.unwrap().work) {
                Ok(true) => return Ok(()),
                Ok(false) => return Err(Stop::Exhausted),
                Err(e) => return Err(self.arith_conflict(e)),
            }
        }
    }
    fn congruence(&mut self, ar: &Arena, n: u32, p: Lit) -> u32 {
        let k = self.eg.of[&if p == self.eg.nodes[n as usize].lit { Arena::TRUE } else { Arena::FALSE }];
        let mut c = vec![];
        self.eg.explain(ar, n, k, &mut c);
        c.iter_mut().for_each(|x| *x = neg(*x));
        c.push(p);
        let step = self.record(&c, Origin::Congruence);
        self.store(&c, step)
    }
    fn reason_of(&mut self, ar: &Arena, p: Lit) -> u32 {
        let reason = self.reason[var(p)];
        if reason & BY_CONGRUENCE == 0 {
            return reason;
        }
        let clause = self.congruence(ar, reason & !BY_CONGRUENCE, p);
        self.reason[var(p)] = clause;
        clause
    }
    fn bcp(&mut self) -> Option<u32> {
        while self.qhead < self.trail.len() {
            let f = neg(self.trail[self.qhead]);
            self.qhead += 1;
            let mut ws = std::mem::take(&mut self.watches[f as usize]);
            let (mut i, mut j) = (0, 0);
            let mut conflict = None;
            'next: while i < ws.len() {
                let (c, blocker) = ws[i];
                i += 1;
                if self.value(blocker) > 0 {
                    ws[j] = (c, blocker);
                    j += 1;
                    continue;
                }
                let cl = self.clauses[c as usize];
                let s = cl.start as usize;
                if self.lits[s] == f {
                    self.lits.swap(s, s + 1);
                }
                let first = self.lits[s];
                if self.value(first) > 0 {
                    ws[j] = (c, first);
                    j += 1;
                    continue;
                }
                for k in s + 2..s + cl.len as usize {
                    if self.value(self.lits[k]) >= 0 {
                        self.lits.swap(s + 1, k);
                        let w = self.lits[s + 1];
                        self.watches[w as usize].push((c, first));
                        continue 'next;
                    }
                }
                ws[j] = (c, first);
                j += 1;
                if self.value(first) < 0 {
                    conflict = Some(c);
                    while i < ws.len() {
                        ws[j] = ws[i];
                        i += 1;
                        j += 1;
                    }
                } else {
                    self.enqueue(first, c);
                }
            }
            ws.truncate(j);
            self.watches[f as usize] = ws;
            if conflict.is_some() {
                return conflict;
            }
        }
        None
    }

    pub(super) fn backtrack(&mut self, level: usize) {
        if self.marks.len() <= level {
            return;
        }
        let m = self.marks[level];
        self.marks.truncate(level);
        while self.trail.len() > m.trail {
            let l = self.trail.pop().unwrap();
            self.val[var(l)] = 0;
            if self.place[var(l)] == NONE {
                self.place[var(l)] = self.order.len() as u32;
                self.order.push((self.activity[var(l)], var(l) as u32));
                self.sift_up(self.order.len() - 1);
            }
        }
        self.qhead = m.trail;
        self.thead = self.thead.min(m.trail);
        self.eg.backtrack(m.egraph);
        self.sx.backtrack(m.simplex);
        self.pending.clear();
    }
    fn decide(&mut self) -> bool {
        let v = loop {
            let Some(&(_, v)) = self.order.first() else { return false };
            let last = self.order.pop().unwrap();
            self.place[v as usize] = NONE;
            if !self.order.is_empty() {
                self.order[0] = last;
                self.place[last.1 as usize] = 0;
                self.sift_down(0);
            }
            if self.val[v as usize] == 0 {
                break v as usize;
            }
        };
        self.marks.push(Mark { trail: self.trail.len(), egraph: self.eg.mark(), simplex: self.sx.mark() });
        self.enqueue(v as u32 * 2 + !self.phase[v] as u32, NONE);
        true
    }
    fn sift_up(&mut self, mut i: usize) {
        let v = self.order[i];
        while i > 0 && sooner(v, self.order[(i - 1) / 2]) {
            let p = self.order[(i - 1) / 2];
            self.order[i] = p;
            self.place[p.1 as usize] = i as u32;
            i = (i - 1) / 2;
        }
        self.order[i] = v;
        self.place[v.1 as usize] = i as u32;
    }
    fn sift_down(&mut self, mut i: usize) {
        let v = self.order[i];
        loop {
            let mut c = 2 * i + 1;
            if c + 1 < self.order.len() && sooner(self.order[c + 1], self.order[c]) {
                c += 1;
            }
            if c >= self.order.len() || !sooner(self.order[c], v) {
                break;
            }
            let w = self.order[c];
            self.order[i] = w;
            self.place[w.1 as usize] = i as u32;
            i = c;
        }
        self.order[i] = v;
        self.place[v.1 as usize] = i as u32;
    }
    fn touch(&mut self, v: usize) {
        self.activity[v] += self.bump;
        if self.activity[v] > 1e100 {
            self.activity.iter_mut().for_each(|a| *a *= 1e-100);
            self.order.iter_mut().for_each(|x| x.0 = self.activity[x.1 as usize]);
            self.bump *= 1e-100;
        }
        if self.place[v] != NONE {
            self.order[self.place[v] as usize].0 = self.activity[v];
            self.sift_up(self.place[v] as usize);
        }
    }
    fn resolve(&mut self, ar: &Arena, conflict: Vec<Lit>, step: u32) -> bool {
        let top = conflict.iter().map(|&l| self.level[var(l)]).max().unwrap_or(0);
        if top == 0 {
            if let Some(log) = &mut self.log {
                log.proof.follow(&[], conflict.iter().map(|l| log.alone[var(*l)]).chain([step]));
            }
            return false;
        }
        self.backtrack(top as usize);
        self.pending.clear();
        let mut learned: Vec<Lit> = vec![];
        let mut open = 0;
        let mut at = self.trail.len();
        let mut cur = conflict;
        let mut skip = NONE;
        let mut alone = vec![];
        if let Some(log) = &mut self.log {
            log.used.clear();
            log.used.push(step);
        }
        loop {
            for &l in &cur {
                let v = var(l);
                if l != skip && !self.seen[v] && self.level[v] > 0 {
                    self.seen[v] = true;
                    self.touch(v);
                    if self.level[v] == top { open += 1 } else { learned.push(l) }
                } else if self.level[v] == 0
                    && let Some(log) = &self.log
                {
                    alone.push(log.alone[v]);
                }
            }
            loop {
                at -= 1;
                if self.seen[var(self.trail[at])] {
                    break;
                }
            }
            let p = self.trail[at];
            open -= 1;
            if open == 0 {
                learned.push(neg(p));
                break;
            }
            self.seen[var(p)] = false;
            let reason = self.reason_of(ar, p) as usize;
            let c = self.clauses[reason];
            if let Some(log) = &mut self.log {
                log.used.push(log.step_of[reason]);
            }
            cur.clear();
            cur.extend_from_slice(&self.lits[c.start as usize..(c.start + c.len) as usize]);
            skip = p;
        }
        for &l in &learned {
            self.seen[var(l)] = false;
        }
        self.bump *= 1.05;
        let n = learned.len();
        learned.swap(0, n - 1);
        let mut back = 0;
        for i in 1..n {
            let lv = self.level[var(learned[i])];
            if lv > back {
                back = lv;
                learned.swap(1, i);
            }
        }
        alone.sort_unstable();
        alone.dedup();
        let step = self.log.as_mut().map_or(NONE, |log| log.proof.follow(&learned, alone.into_iter().chain(log.used.iter().rev().copied())));
        self.backtrack(back as usize);
        let c = self.store(&learned, step);
        if n > 1 {
            self.watch(c);
        }
        self.enqueue(learned[0], c);
        true
    }
}
