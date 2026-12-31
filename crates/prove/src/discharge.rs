use crate::course::Course;
use crate::ctx::*;
use crate::exec::{Believed, bit};
use crate::infer::{Guesses, candidates, pairs, wanted_goals, wanted_places};
use crate::judge::Judge;
use crate::ops::{Ops, Unfolder};
use crate::quick::{Mark, Quick};
use crate::recall::{Among, Recall, SPLIT, Use, WAYS, way};
use crate::smt::{Limits, Model, Opened, Solver, Unfold, Verdict, check::check};
use crate::term::{Arena, Made, Op, T};
use crate::valid::Definition;
use crate::world::World;
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::{ExprId, fact};
use std::rc::Rc;

struct Step {
    node: u32,
    mark: Mark,
    dead: bool,
}

pub struct Failure {
    pub obligation: Obligation,
    pub part: T,
    pub model: Option<Box<Model>>,
    pub ran_out: bool,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct Stats {
    pub checks: u32,
    pub quick: u32,
    pub solved: u32,
    pub open: u32,
    pub solver_calls: u32,
    pub gave_up: u32,
    pub work: u64,
}

impl Stats {
    pub fn add(&mut self, o: &Stats) {
        self.checks += o.checks;
        self.quick += o.quick;
        self.solved += o.solved;
        self.open += o.open;
        self.solver_calls += o.solver_calls;
        self.gave_up += o.gave_up;
        self.work += o.work;
    }
}

pub struct Ground {
    pub tree: Tree,
    pub loops: Vec<Loop>,
    pub inductions: Vec<Vec<T>>,
}

#[derive(Default)]
pub struct Engine {
    quick: Quick,
    solver: Solver,
    path: Vec<Step>,
    leaves: FxHashMap<T, Vec<T>>,
    seen: Seen,
    pub stats: Stats,
    pub certify: bool,
    pub judge: Judge,
    certain: FxHashMap<T, Vec<u32>>,
    pub thorough: bool,
    pub asks: bool,
    pub budget: Limits,
    pub testable: FxHashSet<ExprId>,
    alive: Vec<ExprId>,
    settles: usize,
    pub guesses: Guesses,
    pub can_guess_more: bool,
    helped: Option<Limits>,
    hasty: bool,
    claimed: Vec<(u32, T, Rc<[T]>)>,
    beside: (u32, Rc<[T]>),
    whole: Option<((u32, T), bool)>,
    pub ends_at_a_failure: bool,
    begun: u64,
    on_invariants: u64,
    invariant_since: Option<u64>,
    is_checking_again: bool,
    telling_since: Option<u64>,
    ran_out: bool,
    pub most: Most,
    pub trusted: Vec<Trusted>,
    pub until_one_fails: Option<Vec<bool>>,
    pub places: Vec<u32>,
    open: FxHashSet<u32>,
    pub recall: Recall,
    pub effort: u64,
    pub gave_up: u32,
    plan: Vec<u8>,
    winning: Vec<T>,
    along: Along,
}

#[derive(Default)]
struct Along {
    is_noting: bool,
    is_led: bool,
    course: Course,
    pools: Vec<Vec<T>>,
    wasted: u64,
    uses: Vec<Vec<Use>>,
}
#[derive(Clone, Copy)]
struct Since {
    spent: u64,
    wasted: u64,
    uses: usize,
}

pub struct Trusted {
    #[cfg_attr(not(test), expect(dead_code))]
    pub facts: Vec<T>,
    pub what: &'static str,
    pub goal: T,
}

fn compared_in(ar: &Arena, f: T) -> Vec<T> {
    let (mut stack, mut out) = (vec![f], vec![]);
    while let Some(t) = stack.pop() {
        match ar.op(t) {
            Op::Not | Op::And | Op::Or | Op::Iff | Op::Le | Op::Eq | Op::Lin => stack.extend_from_slice(ar.args(t)),
            _ => out.push(t),
        }
    }
    out
}

const ROUNDS: usize = 16;
const SETTLES: usize = 64;
const SETTLES_PER_LOOP: usize = 4;
const MOST_PARTS: usize = 64;
const MOST_SIDES: usize = 4096;
const JOINS_LOOKED_AT: usize = 64;
const JOINS_IN_JOINS: usize = 32;
const MOST_OF_A_SIDE: usize = 60;
const MOST_IN_ARMS: usize = 200;
const MOST_EITHER: usize = 2;
const MOST_SAID_AT_ONCE: usize = 4;
const SOLVER_CHECKS: u32 = 48;
const MORE_FOR_MASKS: u64 = 10;
const MOST_CASES: u32 = 5;
const NO_EXAMPLE: &str = "no counterexample is known: it holds for the values that the proof search ended with, so it may be true and need an `assert` with an intermediate step";
const MOST_GUESSES_ASKED: u32 = 8;
const MOST_EXAMPLES: usize = 5;
const SPLIT_AFTER: u64 = 100_000;
const SOLVER_MISSES: u32 = 12;
const LITTLE: usize = 120;
const EACH_STEP: u64 = 6;

impl Engine {
    pub fn reset(&mut self) {
        self.quick.clear();
        self.path.clear();
        self.leaves.clear();
        self.testable.clear();
        self.claimed.clear();
        self.beside = Default::default();
        self.whole = None;
        self.trusted.clear();
        self.places.clear();
        self.open.clear();
        self.helped = None;
        self.until_one_fails = None;
        self.recall.clear_terms();
    }

    pub fn run(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], obligations: &[Obligation], expected: &[(ExprId, u8)], facts: &mut [u8]) -> Vec<Failure> {
        for &(e, b) in expected {
            facts[e.0 as usize] |= b;
        }
        self.settles = SETTLES + SETTLES_PER_LOOP * loops.len();
        self.telling_since = None;
        let mut failures = vec![];
        let (mut tries, mut misses) = ([0; 2], [0; 2]);
        let first_run = self.recall.first_run();
        self.along = Along { is_noting: first_run.as_ref().is_some_and(|r| !r.0), is_led: first_run.as_ref().is_some_and(|r| r.0), course: first_run.map_or_else(Course::default, |r| r.1), ..Along::default() };
        let open = self.first_pass(o, tree, loops, obligations, facts);
        if self.guesses == Guesses::All {
            let owed = open.iter().map(|i| &obligations[*i]).filter(|o| self.must_hold(o.why));
            wanted_goals(&mut o.ar, loops, owed.map(|o| o.goal));
        } else {
            wanted_places(&o.ar, loops, open.iter().map(|i| obligations[*i].goal));
        }
        self.can_guess_more |= !loops.is_empty();
        let matter = self.until_one_fails.take();
        for i in open {
            let ob = &obligations[i];
            let since = self.since();
            if matter.as_ref().is_some_and(|m| !m[i] || !failures.is_empty()) {
                continue;
            }
            let (raw, contract) = (matches!(ob.why, Why::Raw(_)), self.must_hold(ob.why));
            let place = if let Why::Raw(i) = ob.why { self.places.get(i as usize).copied() } else { None };
            if place.is_some_and(|x| self.open.contains(&x)) {
                self.stats.open += 1;
                continue;
            }
            o.folded.is_asked = matches!(ob.why, Why::Valid { .. });
            let assertion = matches!(ob.why, Why::Assert(_) | Why::Exists { .. });
            if self.ends_at_a_failure && !failures.is_empty() {
                break;
            }
            self.goes_on_to(ob.why);
            if self.has_run_out() && failures.iter().any(|f: &Failure| f.ran_out) {
                self.stats.open += 1;
                self.deny(ob.why, facts);
                continue;
            }
            if self.along.is_led && self.along.course.open.binary_search(&(i as u32)).is_ok() {
                self.stats.open += !matches!(ob.why, Why::Unreachable(_)) as u32;
                self.deny(ob.why, facts);
                continue;
            }
            let (tries, misses) = (&mut tries[assertion as usize], &mut misses[assertion as usize]);
            let dead = self.goto(o, tree, loops, ob.node);
            if let Why::Unreachable(e) = ob.why {
                if dead || self.asks && matches!(self.prove(o, tree, loops, ob.node, ob.goal, Limits::SHORT), Verdict::Unsat) {
                    facts[e.0 as usize] |= fact::UNREACHABLE;
                    self.claim(ob.node, ob.goal);
                } else {
                    self.alive.push(e);
                    self.no_answer(i, since);
                }
                continue;
            }
            if dead {
                self.stats.quick += 1;
                self.claim(ob.node, ob.goal);
                continue;
            }
            if matches!(ob.why, Why::Valid { .. }) && !self.quick.proves(&mut o.ar, ob.goal) {
                self.step_from_version_to_version(o, tree, loops, ob.node);
            }
            if let Some(whole) = o.whole_of(ob.goal)
                && self.holds_as_a_whole(o, tree, loops, ob.node, whole)
            {
                self.stats.solved += 1;
                *misses = 0;
                continue;
            }
            for part in if raw { vec![ob.goal] } else { parts(&mut o.ar, ob.goal) } {
                if self.quick.proves(&mut o.ar, part) {
                    self.stats.quick += 1;
                    self.claim(ob.node, part);
                    continue;
                }
                if (contract || assertion)
                    && let Some(shown) = self.on_each_side(o, tree, loops, ob.node, part)
                {
                    self.stats.quick += 1;
                    shown.into_iter().for_each(|(at, part)| self.claim(at, part));
                    continue;
                }
                let attempt = contract || self.thorough && (self.along.is_led || *tries < SOLVER_CHECKS && *misses < SOLVER_MISSES) && !matches!(ob.why, Why::Exact(_));
                let verdict = if attempt {
                    *tries += !contract as u32;
                    let limits = if (contract || assertion) && !raw { self.budget } else { Limits::SHORT };
                    match self.prove(o, tree, loops, ob.node, part, limits) {
                        Verdict::Unsat => Verdict::Unsat,
                        _ if !contract && self.holds_with_its_links(o, tree, loops, ob.node, part, limits) => Verdict::Unsat,
                        other => other,
                    }
                } else {
                    Verdict::Exhausted
                };
                let model = match verdict {
                    Verdict::Unsat => {
                        self.stats.solved += 1;
                        self.claim(ob.node, part);
                        *misses = 0;
                        continue;
                    }
                    Verdict::Unknown(m) => Some(m),
                    Verdict::Exhausted => None,
                };
                self.stats.open += 1;
                self.open.extend(place);
                self.no_answer(i, since);
                *misses += !contract as u32;
                self.deny(ob.why, facts);
                if contract {
                    failures.push(Failure { obligation: ob.clone(), part, model, ran_out: self.ran_out });
                }
                if !matches!(ob.why, Why::Law(_)) {
                    break;
                }
            }
        }
        self.alive.drain(..).for_each(|e| facts[e.0 as usize] &= !fact::UNREACHABLE);
        self.goes_on_to(Why::Raw(0));
        o.folded.is_asked = false;
        if failures.iter().any(|f| f.ran_out || self.ends_at_a_failure) {
            self.claimed.clear();
        }
        let before = self.effort;
        self.is_checking_again = true;
        self.recheck(o, tree, loops);
        self.is_checking_again = false;
        self.begun += self.effort - before;
        self.finish(loops);
        failures
    }
    fn spent(&self) -> u64 {
        self.quick.steps * EACH_STEP + self.effort
    }
    fn since(&self) -> Since {
        Since { spent: self.spent(), wasted: self.along.wasted, uses: self.recall.uses() }
    }
    fn forget_uses(&mut self, since: usize) -> Vec<Use> {
        if self.along.is_noting { self.recall.forget_uses(since) } else { vec![] }
    }
    fn no_answer(&mut self, obligation: usize, since: Since) {
        if self.along.is_led {
            self.recall.stray();
        }
        if self.along.is_noting && self.along.course.open.last() != Some(&(obligation as u32)) {
            self.along.course.open.push(obligation as u32);
            self.along.wasted = since.wasted + self.spent() - since.spent;
            self.forget_uses(since.uses);
        }
    }
    fn finish(&mut self, loops: &[Loop]) {
        let mut along = std::mem::take(&mut self.along);
        if along.is_led {
            self.recall.keep_course();
        }
        if !along.is_noting {
            return;
        }
        along.uses.into_iter().zip(loops).filter(|x| x.1.settled).for_each(|(uses, _)| self.recall.used_too(uses));
        let kept = |(l, all): (&Loop, &Vec<T>)| {
            let list: FxHashSet<T> = l.pool.iter().flat_map(|p| &p.0).copied().collect();
            (l.settled && !all.is_empty()).then(|| if list.is_empty() { vec![] } else { all.iter().map(|c| list.contains(c)).collect() })
        };
        along.course.loops = loops.iter().zip(&along.pools).map(kept).collect();
        self.recall.note(&along.course, along.wasted);
    }
    fn claim(&mut self, node: u32, goal: T) {
        if self.certify {
            let beside = if node == self.beside.0 { self.beside.1.clone() } else { Rc::default() };
            self.claimed.push((node, goal, beside));
        }
    }
    fn recheck(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop]) {
        self.certain.clear();
        for (node, goal, beside) in std::mem::take(&mut self.claimed) {
            self.beside = (node, beside);
            self.again(o, tree, loops, node, goal, "a condition");
        }
        self.beside = Default::default();
        if !self.certify {
            return;
        }
        for l in loops {
            for c in &l.kept {
                let first = o.ar.replace(*c, &pairs(&l.heads, &l.entry));
                self.again(o, tree, loops, l.before, first, "the start of a loop");
                for (node, vals) in &l.backs {
                    let next = o.ar.replace(*c, &pairs(&l.heads, vals));
                    self.again(o, tree, loops, *node, next, "a round of a loop");
                }
            }
        }
    }
    fn again(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T, what: &'static str) {
        self.judge.tally.again += 1;
        for part in parts(&mut o.ar, goal) {
            if self.is_certain(tree, node, part) {
                continue;
            }
            self.certain.entry(part).or_default().push(node);
            let tries = [Limits::BARE, Limits::SHORT, Limits::FULL];
            if o.ar.again(part) == Arena::TRUE || part != Arena::FALSE && tries.into_iter().any(|limits| matches!(self.prove(o, tree, loops, node, part, limits), Verdict::Unsat)) {
                continue;
            }
            let facts = self.known_at(o, tree, loops, node);
            let and_not_the_goal = [&facts[..], &[o.ar.not(part)]].concat();
            if tries.into_iter().any(|limits| matches!(self.solve(o, &and_not_the_goal, limits), Verdict::Unsat)) {
                continue;
            }
            let compared = compared_in(&o.ar, part);
            let near = |f: &T| *f == *and_not_the_goal.last().unwrap() || compared_in(&o.ar, *f).iter().any(|t| compared.contains(t));
            let close: Vec<T> = and_not_the_goal.iter().copied().filter(near).collect();
            if tries.into_iter().any(|limits| matches!(self.solve(o, &close, limits), Verdict::Unsat)) {
                continue;
            }
            if let Some(both) = sides(&mut o.ar, tree, node, part) {
                both.into_iter().filter(|s| s.1 != Arena::TRUE).for_each(|(at, side)| self.again(o, tree, loops, at, side, what));
                continue;
            }
            self.trusted.push(Trusted { what, facts, goal: part });
        }
    }
    fn is_certain(&self, tree: &Tree, mut node: u32, goal: T) -> bool {
        let Some(at) = self.certain.get(&goal) else { return false };
        while !at.contains(&node) {
            if node == ROOT {
                return false;
            }
            node = tree.nodes[node as usize].prev;
        }
        true
    }

    fn first_pass(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], obligations: &[Obligation], facts: &mut [u8]) -> Vec<usize> {
        self.hasty = true;
        let mut open = vec![];
        for (i, ob) in obligations.iter().enumerate() {
            self.stats.checks += 1;
            let spent = self.spent();
            let is_slow = self.along.is_led && self.along.course.slow.binary_search(&(i as u32)).is_ok();
            if !self.thorough && !self.must_hold(ob.why) && !matches!(ob.why, Why::Assert(_) | Why::Exists { .. }) {
                self.stats.open += 1;
                self.deny(ob.why, facts);
            } else if !is_slow && (self.goto(o, tree, loops, ob.node) || self.quickly(o, ob)) {
                self.stats.quick += 1;
                self.claim(ob.node, ob.goal);
                if let Why::Unreachable(e) = ob.why {
                    facts[e.0 as usize] |= fact::UNREACHABLE;
                }
            } else {
                if self.along.is_noting {
                    self.along.course.slow.push(i as u32);
                    self.along.wasted += self.spent() - spent;
                } else if self.along.is_led && !is_slow {
                    self.recall.stray();
                }
                if self.thorough || self.must_hold(ob.why) {
                    open.push(i);
                } else {
                    self.stats.open += 1;
                    self.deny(ob.why, facts);
                }
            }
        }
        self.hasty = false;
        self.rewind(0);
        if !self.asks && open.iter().all(|i| matches!(obligations[*i].why, Why::Unreachable(_))) {
            open.drain(..).for_each(|i| self.deny(obligations[i].why, facts));
        }
        open
    }
    fn quickly(&mut self, o: &mut Ops, ob: &Obligation) -> bool {
        if matches!(ob.why, Why::Raw(_)) {
            return self.some_way(&mut o.ar, ob.goal, &[], &mut { MOST_PARTS });
        }
        parts(&mut o.ar, ob.goal).into_iter().all(|p| self.quick.proves(&mut o.ar, p))
    }
    fn some_way(&mut self, ar: &mut Arena, goal: T, or: &[T], left: &mut usize) -> bool {
        let with = |x: T| [or, &[x]].concat();
        if goal == Arena::TRUE {
            return true;
        }
        let args = ar.args(goal).to_vec();
        match ar.op(goal) {
            Op::And => return args.into_iter().all(|x| self.some_way(ar, x, or, left)),
            Op::Ite => {
                let not = ar.not(args[0]);
                return self.some_way(ar, args[1], &with(not), left) && self.some_way(ar, args[2], &with(args[0]), left);
            }
            _ => {}
        }
        if *left == 0 {
            return false;
        }
        *left -= 1;
        let whole = ar.or(&with(goal));
        if self.quick.proves(ar, whole) {
            return true;
        }
        if ar.op(goal) != Op::Or {
            return false;
        }
        let (ways, plain): (Vec<T>, Vec<T>) = args.into_iter().partition(|x| matches!(ar.op(*x), Op::And | Op::Ite));
        let or = [or, &plain].concat();
        ways.into_iter().any(|w| self.some_way(ar, w, &or, left))
    }
    fn must_hold(&self, why: Why) -> bool {
        matches!(why, Why::Raw(_)) || why.is_contract() && !matches!(why, Why::Assert(e) | Why::Exists { within: e, .. } if self.testable.contains(&e))
    }
    fn deny(&mut self, why: Why, facts: &mut [u8]) {
        match why {
            Why::Check(e, n) => facts[e.0 as usize] &= !bit(n),
            Why::Exact(e) => facts[e.0 as usize] &= !fact::CAST_EXACT,
            Why::Assert(e) | Why::Exists { within: e, .. } if e.is_some() => facts[e.0 as usize] &= !fact::HOLDS,
            Why::Checked(e) => facts[e.0 as usize] &= !fact::REQUIREMENTS_MET,
            Why::Unreachable(e) => self.alive.push(e),
            _ => {}
        }
    }

    pub fn contradictions(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], believed: &[Believed]) -> Vec<Believed> {
        believed.iter().filter(|x| self.goto(o, tree, loops, x.after) && !self.goto(o, tree, loops, x.before)).copied().collect()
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
        let open = if self.hasty || loops.iter().all(|l| l.settled) { None } else { todo.iter().rev().find_map(|&id| unsettled(tree, loops, id)) };
        if let Some(l) = open {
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
            let kind = tree.known(id, loops);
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
                    NodeKind::Root | NodeKind::Once(_) => true,
                    NodeKind::Fact(f) => self.quick.assume(&mut o.ar, f),
                    NodeKind::Head(l) => self.quick.assume_all(&mut o.ar, &loops[l as usize].kept),
                    NodeKind::Join { .. } => {
                        let mut list = vec![];
                        joined(&mut o.ar, tree, loops, id, 24, &mut list);
                        self.quick.assume_all(&mut o.ar, &list)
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
        if self.along.is_noting {
            self.along.pools.resize(loops.len(), vec![]);
            self.along.uses.resize(loops.len(), vec![]);
        }
        if self.settles == 0 {
            loops[l].settled = true;
            loops[l].kept.clear();
            if self.along.is_noting {
                (loops[l].pool, self.along.pools[l]) = (None, vec![Arena::TRUE]);
            }
            return;
        }
        self.settles -= 1;
        let began = self.since();
        let led = if self.along.is_led { self.along.course.loops.get(l).cloned().flatten() } else { None };
        let (mut list, wanted) = match loops[l].pool.take() {
            Some(p) => p,
            None if led.as_ref().is_some_and(Vec::is_empty) => Default::default(),
            None => {
                let (mut all, wanted) = candidates(o, tree, loops, l, self.guesses);
                match &led {
                    Some(kept) if kept.len() == all.len() => {
                        let mut kept = kept.iter();
                        all.retain(|_| *kept.next().unwrap());
                    }
                    Some(_) => self.recall.stray(),
                    None => {}
                }
                if self.along.is_noting {
                    self.along.pools[l] = all.clone();
                }
                (all, wanted)
            }
        };
        let whole = list.len();
        let entry: Vec<(T, T)> = pairs(&loops[l].heads, &loops[l].entry);
        let before = loops[l].before;
        list.retain(|c| {
            let at = o.ar.replace(*c, &entry);
            let uses = self.recall.uses();
            let holds = self.holds(o, tree, loops, before, at, wanted.contains(c));
            if !holds {
                self.forget_uses(uses);
            }
            holds
        });
        let entered = self.recall.uses();
        loops[l].settled = true;
        let inner = l + 1..loops[l].inner as usize;
        let backs = loops[l].backs.clone();
        for round in 0.. {
            if round == ROUNDS {
                list.clear();
            }
            let round_began = self.since();
            self.forget_uses(entered);
            loops[l].kept = list.clone();
            loops[l].pool = Some((list.clone(), wanted.clone()));
            for i in inner.clone() {
                loops[i].settled = false;
                loops[i].kept.clear();
            }
            let depth = tree.nodes[loops[l].before as usize].depth as usize + 1;
            self.rewind(depth);
            if list.is_empty() {
                self.forget_uses(began.uses);
                self.settled_in(l, began, self.since(), whole);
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
                loops[l].kept = strongest(&o.ar, &list);
                self.settled_in(l, began, round_began, whole - before);
                return;
            }
        }
    }

    fn settled_in(&mut self, l: usize, began: Since, last_round: Since, dropped: usize) {
        if self.along.is_led && dropped > 0 {
            self.recall.stray();
        }
        if self.along.is_noting {
            let needed = self.spent() - last_round.spent - (self.along.wasted - last_round.wasted);
            self.along.wasted = began.wasted + self.spent() - began.spent - needed;
            self.along.uses[l] = self.forget_uses(began.uses);
        }
    }

    fn holds_as_a_whole(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, whole: T) -> bool {
        if let Some((asked, holds)) = self.whole
            && asked == (node, whole)
        {
            return holds;
        }
        let facts = self.known_at(o, tree, loops, node);
        let links = o.links_to(whole, &facts);
        self.put_beside(node, &links);
        let holds = self.quick.proves(&mut o.ar, whole) || matches!(self.prove(o, tree, loops, node, whole, Limits::WHOLE), Verdict::Unsat);
        if holds {
            self.claim(node, whole);
        }
        self.whole = Some(((node, whole), holds));
        holds
    }
    fn put_beside(&mut self, node: u32, links: &[T]) {
        if self.certify {
            self.claimed.extend(links.iter().map(|link| (node, *link, Rc::default())));
        }
        let beside = if node == self.beside.0 { self.beside.1.clone() } else { Rc::default() };
        self.beside = (node, [&beside[..], links].concat().into());
    }
    fn holds_with_its_links(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, part: T, limits: Limits) -> bool {
        if !o.folded.is_used {
            return false;
        }
        let facts = self.known_at(o, tree, loops, node);
        let links = o.links_within(part, &facts);
        self.put_beside(node, &links);
        !links.is_empty() && matches!(self.prove(o, tree, loops, node, part, limits), Verdict::Unsat)
    }
    fn step_from_version_to_version(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], node: u32) {
        let last: Vec<T> = o.folded.stones.iter().filter(|s| s.0 == node).map(|s| s.1).collect();
        if last.is_empty() {
            return;
        }
        o.folded.stones.retain(|s| s.0 != node);
        let versions = versions_below(o, &last);
        let mut shown: FxHashMap<T, T> = FxHashMap::default();
        let mut failed = 0;
        let mut known: Option<Vec<T>> = None;
        for (app, by, given) in versions {
            let mut beside = [&given[..], &by.side[..]].concat();
            beside.extend(by.versions.iter().filter_map(|x| shown.get(&x.1)));
            beside.sort_unstable();
            beside.dedup();
            let names = if self.certify { vec![] } else { named(o, &by.versions) };
            let short: Vec<T> = beside.iter().map(|f| o.ar.replace(*f, &names)).collect();
            self.beside = (node, beside.into());
            let holds = parts(&mut o.ar, by.goal).into_iter().all(|part| {
                let holds = self.quick.proves(&mut o.ar, part) || {
                    let goal = o.ar.replace(part, &names);
                    let alone = [&short[..], &[o.ar.not(goal)]].concat();
                    matches!(self.solve(o, &alone, Limits::BARE), Verdict::Unsat)
                } || self.holds_in_its_arms(o, tree, loops, node, part, Limits::BARE)
                || {
                    let known = known.get_or_insert_with(|| self.known_at(o, tree, loops, node).into_iter().filter(|f| !o.speaks_of_a_version(*f)).collect::<Vec<T>>());
                    let first = [&self.beside.1[..], &known[..], &[o.ar.not(part)]].concat();
                    matches!(self.solve(o, &first, Limits::BARE), Verdict::Unsat)
                } || matches!(self.prove(o, tree, loops, node, part, Limits::PART), Verdict::Unsat);
                if holds {
                    self.claim(node, part);
                }
                holds
            });
            if holds {
                let known = o.ar.and(&given);
                shown.insert(app, o.ar.implies(known, app));
            } else {
                failed += 1;
                if failed == VERSIONS_THAT_FAIL {
                    break;
                }
            }
        }
        let mut beside: Vec<T> = vec![];
        for app in last {
            if let Some(holds) = shown.get(&app) {
                beside.extend([*holds, o.opened(app)]);
            }
        }
        self.beside = (node, beside.into());
    }
    fn on_each_side(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], node: u32, goal: T) -> Option<Vec<(u32, T)>> {
        let first = sides(&mut o.ar, tree, node, goal)?;
        let (mut todo, mut shown) = (Vec::from(first), vec![]);
        while shown.len() < MOST_SIDES
            && let Some((at, part)) = todo.pop()
        {
            if part != Arena::TRUE && !self.goto(o, tree, loops, at) && !self.quick.proves(&mut o.ar, part) {
                if let Some(further) = sides(&mut o.ar, tree, at, part) {
                    todo.extend(further);
                    continue;
                }
                if part == Arena::FALSE || !matches!(self.prove(o, tree, loops, at, part, Limits::SHORT), Verdict::Unsat) {
                    todo.push((at, part));
                    break;
                }
            }
            shown.push((at, part));
        }
        self.goto(o, tree, loops, node);
        todo.is_empty().then_some(shown)
    }
    fn holds(&mut self, o: &mut Ops, tree: &Tree, loops: &mut [Loop], node: u32, goal: T, wanted: bool) -> bool {
        if self.quick.supports(&mut o.ar, goal) || wanted && self.on_each_side(o, tree, loops, node, goal).is_some() {
            return true;
        }
        let hard = wanted || self.quick.quantified > 0 && self.thorough && mentions(&o.ar, goal, Op::Sel);
        let whole = o.sh.any_invariant && loops.iter().any(|l| !l.whole.is_empty());
        hard && [Limits::BARE, Limits::SHORT].into_iter().filter(|l| l.depth > 0 || wanted && whole).any(|l| matches!(self.prove(o, tree, loops, node, goal, l), Verdict::Unsat))
    }
    fn heard(&mut self, verdict: Verdict) -> Verdict {
        self.gave_up += matches!(verdict, Verdict::Exhausted) as u32;
        verdict
    }
    fn prove(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T, limits: Limits) -> Verdict {
        let not_goal = o.ar.not(goal);
        if self.holds_in_its_arms(o, tree, loops, node, goal, limits) {
            return Verdict::Unsat;
        }
        let facts = self.known_at(o, tree, loops, node);
        let verdict = self.recalled(o, &facts, not_goal, (limits, Among::TheRelevant), |s, o| {
            let mut facts = s.relevant(&o.ar, &facts, goal, limits);
            facts.push(not_goal);
            s.search(o, &facts, limits)
        });
        self.heard(verdict)
    }
    fn recalled(&mut self, o: &mut Ops, facts: &[T], not_goal: T, (limits, among): (Limits, Among), search: impl FnOnce(&mut Engine, &mut Ops) -> Verdict) -> Verdict {
        if !self.recall.is_on {
            return search(self, o);
        }
        let asked = self.recall.asked(o, facts, not_goal, limits, among);
        for i in self.recall.candidates(&asked) {
            if let Some((core, plan)) = self.recall.follow(o, i, facts, not_goal)
                && self.along(o, &core, &mut plan.iter(), None)
            {
                self.recall.holds(o, &asked, facts);
                if limits.depth > Limits::LIKE.depth {
                    self.helped = plan.last().and_then(|w| WAYS.get(*w as usize)).copied();
                }
                return Verdict::Unsat;
            }
        }
        if self.recall.is_lost(&asked) {
            return Verdict::Exhausted;
        }
        let (before, helped) = (self.effort, self.helped);
        self.plan.clear();
        let verdict = search(self, o);
        let is_found = matches!(verdict, Verdict::Unsat);
        if !is_found {
            self.helped = helped;
        }
        if self.recall.is_worth_keeping(self.effort - before) {
            if is_found {
                let (plan, mut core) = (std::mem::take(&mut self.plan), std::mem::take(&mut self.winning));
                core.retain(|f| *f != not_goal);
                core.push(not_goal);
                let mut mended = vec![];
                let is_kept = self.along(o, &core, &mut plan.iter(), Some(&mut mended));
                core.pop();
                self.recall.won(o, &asked, is_kept.then_some((core, mended)));
            } else {
                self.recall.lost(&asked);
            }
        }
        verdict
    }
    fn along(&mut self, o: &mut Ops, facts: &[T], plan: &mut std::slice::Iter<u8>, mut mended: Option<&mut Vec<u8>>) -> bool {
        let Some(&first) = plan.next() else { return false };
        if first == SPLIT {
            let Some(c) = facts.last().and_then(|goal| undecided(&o.ar, *goal)) else { return false };
            let other = o.ar.not(c);
            mended.iter_mut().for_each(|m| m.push(SPLIT));
            return [c, other].into_iter().all(|c| {
                let here: Vec<T> = given(&mut o.ar, facts, c).into_iter().map(|f| f.0).collect();
                self.along(o, &here, plan, mended.as_deref_mut())
            });
        }
        let others = (0..WAYS.len() as u8).filter(|w| mended.is_some() && *w != first);
        let holds = |w: &u8| WAYS.get(*w as usize).is_some_and(|limits| matches!(self.attempt(o, facts, *limits), Verdict::Unsat));
        let found = std::iter::once(first).chain(others).find(holds);
        mended.into_iter().for_each(|m| m.extend(found));
        found.is_some()
    }
    fn holds_in_its_arms(&mut self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T, limits: Limits) -> bool {
        let Some(facts) = self.known_in_the_arms(o, tree, loops, node, goal) else { return false };
        let mut facts = self.relevant(&o.ar, &facts, goal, limits);
        facts.push(o.ar.not(goal));
        matches!(self.solve(o, &facts, limits), Verdict::Unsat)
    }
    fn known_in_the_arms(&self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32, goal: T) -> Option<Vec<T>> {
        let (mut path, mut at) = (vec![], node);
        let mut is_cut = false;
        while at != ROOT {
            if matches!(tree.nodes[at as usize].kind, NodeKind::Join { .. }) {
                let loses = all_said(&mut o.ar, tree, loops, at, JOINS_IN_JOINS, &mut vec![]).is_none();
                is_cut |= loses;
                path.push((at, loses));
            } else {
                path.push((at, false));
            }
            at = tree.nodes[at as usize].prev;
        }
        if !is_cut {
            return None;
        }
        let mut facts = if node == self.beside.0 { self.beside.1.to_vec() } else { vec![] };
        for (at, loses) in &path {
            match self.told_by(tree, loops, *at) {
                NodeKind::Fact(f) => facts.push(f),
                NodeKind::Head(l) => facts.extend(&loops[l as usize].kept),
                NodeKind::Join { .. } if !loses => joined(&mut o.ar, tree, loops, *at, MOST_OF_A_SIDE, &mut facts),
                _ => {}
            }
        }
        let mut said = Said::default();
        said.when(&o.ar, goal, false);
        facts.iter().for_each(|f| said.when(&o.ar, *f, true));
        let mut arms = Arms { tree, loops, around: vec![], unless: vec![], found: vec![], is_met: false };
        path.iter().filter(|x| x.1).for_each(|(at, _)| arms.follow(&mut o.ar, *at, &said, None));
        if !arms.is_met {
            let either: Vec<T> = said.either.iter().take(MOST_EITHER).flat_map(|e| o.ar.args(*e).to_vec()).collect();
            for one in either {
                let mut said = said.clone();
                said.when(&o.ar, one, true);
                path.iter().filter(|x| x.1).for_each(|(at, _)| arms.follow(&mut o.ar, *at, &said, None));
            }
        }
        let skip = arms.found.len().saturating_sub(MOST_IN_ARMS);
        let there: Vec<T> = arms.found[skip..].iter().map(|(f, unless)| arms.told(&mut o.ar, *f, *unless)).filter(|f| *f != Arena::TRUE).collect();
        (!there.is_empty()).then(|| [there, facts].concat())
    }
    fn told_by(&self, tree: &Tree, loops: &[Loop], node: u32) -> NodeKind {
        if self.is_checking_again { tree.known(node, loops) } else { tree.nodes[node as usize].kind }
    }
    fn known_at(&self, o: &mut Ops, tree: &Tree, loops: &[Loop], node: u32) -> Vec<T> {
        let mut facts = if node == self.beside.0 { self.beside.1.to_vec() } else { vec![] };
        let mut at = node;
        while at != ROOT {
            match self.told_by(tree, loops, at) {
                NodeKind::Fact(f) => facts.push(f),
                NodeKind::Head(l) => facts.extend(&loops[l as usize].kept),
                NodeKind::Join { .. } => joined(&mut o.ar, tree, loops, at, MOST_OF_A_SIDE, &mut facts),
                NodeKind::Root | NodeKind::Once(_) => {}
            }
            at = tree.nodes[at as usize].prev;
        }
        facts
    }
    pub fn facts_at(&self, o: &mut Ops, g: &Ground, node: u32) -> Vec<T> {
        self.known_at(o, &g.tree, &g.loops, node)
    }
    pub fn decide(&mut self, o: &mut Ops, g: &mut Ground, node: u32, goal: T) -> Verdict {
        if self.goto(o, &g.tree, &mut g.loops, node) || self.quick.proves(&mut o.ar, goal) {
            return Verdict::Unsat;
        }
        let first = self.prove(o, &g.tree, &g.loops, node, goal, Limits::PART);
        if !matches!(first, Verdict::Unsat) {
            for given in &g.inductions {
                let given = o.ar.and(given);
                let goal = o.ar.implies(given, goal);
                if matches!(self.prove(o, &g.tree, &g.loops, node, goal, Limits::PART), Verdict::Unsat) {
                    return Verdict::Unsat;
                }
            }
        }
        first
    }
    pub fn example(&mut self, o: &mut Ops, g: &mut Ground, node: u32, found: &Model, goal: T, facts: &[T]) -> Result<Model, &'static str> {
        let (mut model, mut always) = (found.clone(), vec![]);
        loop {
            if !World::new(&o.ar, &model).allows(goal, facts) {
                return Err(NO_EXAMPLE);
            }
            let Some(claim) = self.what_rules_it_out(o, g, node, &model) else { return Ok(model) };
            always.push(claim);
            if always.len() == MOST_EXAMPLES {
                return Err(NO_EXAMPLE);
            }
            let given = o.ar.and(&always);
            let then = o.ar.implies(given, goal);
            match self.decide(o, g, node, then) {
                Verdict::Unknown(m) => model = *m,
                _ => return Err(NO_EXAMPLE),
            }
        }
    }
    fn what_rules_it_out(&mut self, o: &mut Ops, g: &mut Ground, node: u32, model: &Model) -> Option<T> {
        let (mut at, mut left) = (node, MOST_GUESSES_ASKED);
        while at != ROOT {
            let (kind, before) = (g.tree.nodes[at as usize].kind, g.tree.nodes[at as usize].prev);
            if let NodeKind::Head(l) = kind {
                let l = l as usize;
                for c in candidates(o, &g.tree, &g.loops, l, self.guesses).0 {
                    if left == 0 {
                        return None;
                    }
                    if World::new(&o.ar, model).truth(c) == Some(false) {
                        left -= 1;
                        if self.is_always_so(o, g, l, c) {
                            return Some(c);
                        }
                    }
                }
            }
            at = before;
        }
        None
    }
    fn is_always_so(&mut self, o: &mut Ops, g: &mut Ground, l: usize, claim: T) -> bool {
        let Loop { before, heads, entry, backs, .. } = &g.loops[l];
        let first = (*before, o.ar.replace(claim, &pairs(heads, entry)));
        let turns: Vec<(u32, T)> = backs.iter().map(|(at, next)| (*at, o.ar.replace(claim, &pairs(heads, next)))).collect();
        let turns = turns.into_iter().map(|(at, next)| (at, o.ar.implies(claim, next))).collect::<Vec<_>>();
        [first].into_iter().chain(turns).all(|(at, goal)| {
            self.goto(o, &g.tree, &mut g.loops, at) || self.quick.proves(&mut o.ar, goal) || matches!(self.prove(o, &g.tree, &g.loops, at, goal, Limits::SHORT), Verdict::Unsat)
        })
    }
    pub fn solve(&mut self, o: &mut Ops, facts: &[T], limits: Limits) -> Verdict {
        let Some((goal, others)) = facts.split_last() else { return self.search(o, facts, limits) };
        let verdict = self.recalled(o, others, *goal, (limits, Among::All), |s, o| s.search(o, facts, limits));
        self.heard(verdict)
    }
    fn search(&mut self, o: &mut Ops, facts: &[T], limits: Limits) -> Verdict {
        if limits.whole {
            return match self.attempt(o, facts, Limits::BARE) {
                Verdict::Unsat => Verdict::Unsat,
                _ => self.attempt(o, facts, limits),
            };
        }
        let deeper = limits.depth > Limits::LIKE.depth;
        let little: Vec<T> = facts.iter().enumerate().filter(|(i, f)| i + 1 == facts.len() || self.seen.has_at_most(&o.ar, **f, LITTLE)).map(|(_, f)| *f).collect();
        let some = deeper && little.len() < facts.len();
        let last = self.helped.filter(|l| deeper && [Limits::SOON, Limits::LIKE, Limits::OPEN].contains(l) && facts.last().is_none_or(|goal| undecided(&o.ar, *goal).is_none()));
        if deeper && o.is_folded_here() && matches!(self.attempt(o, facts, Limits::BARE), Verdict::Unsat) {
            self.helped = Some(Limits::BARE);
            return Verdict::Unsat;
        }
        if let Some(way) = last
            && matches!(self.attempt(o, facts, way), Verdict::Unsat)
        {
            return Verdict::Unsat;
        }
        if some && matches!(self.attempt(o, &little, Limits::LITTLE), Verdict::Unsat) {
            self.helped = Some(Limits::LITTLE);
            return Verdict::Unsat;
        }
        self.by_cases(o, facts, limits, MOST_CASES, some || deeper && o.is_folded_here())
    }
    fn by_cases(&mut self, o: &mut Ops, facts: &[T], limits: Limits, more: u32, bare: bool) -> Verdict {
        if limits.depth <= Limits::LIKE.depth {
            return self.attempt(o, facts, limits);
        }
        let layered = o.layered || o.is_folded_here();
        let split = facts.last().filter(|_| more > 0).and_then(|goal| undecided(&o.ar, *goal));
        let (mut found, mut has_steps, mut was_cut) = (Verdict::Exhausted, false, None);
        let ways = if layered { &[Limits::BARE, Limits::SOON, Limits::OPEN, Limits::LIKE, limits, Limits::DEEP, Limits::NEAR][..] } else { &[Limits::LIKE, Limits::DEEP, Limits::NEAR, limits] };
        for &way in ways.iter().filter(|l| !(bare && **l == Limits::BARE)) {
            if way.depth > Limits::LIKE.depth
                && let Some(c) = split
            {
                let other = o.ar.not(c);
                let sides = [c, other].map(|c| given(&mut o.ar, facts, c));
                let (at, mut used) = (self.plan.len(), vec![]);
                self.plan.push(SPLIT);
                for side in sides {
                    let here: Vec<T> = side.iter().map(|f| f.0).collect();
                    let verdict = self.by_cases(o, &here, limits, more - 1, bare);
                    if !matches!(verdict, Verdict::Unsat) {
                        self.plan.truncate(at);
                        return verdict;
                    }
                    used.extend(side.iter().filter(|f| self.winning.contains(&f.0)).filter_map(|f| f.1.map(|i| facts[i])));
                }
                used.sort_unstable();
                used.dedup();
                self.winning = used;
                return Verdict::Unsat;
            }
            let work = if layered && split.is_some() { way.work.min(SPLIT_AFTER) } else { way.work };
            let verdict = self.attempt(o, facts, Limits { work, ..way });
            if matches!(verdict, Verdict::Unsat) {
                self.helped = Some(way);
                return verdict;
            }
            let (goes_farther, steps) = self.goes_farther(o);
            has_steps |= steps;
            let ends = matches!(verdict, Verdict::Unknown(_)) && !goes_farther;
            if self.solver.cut_in_masks {
                was_cut.get_or_insert(way);
            }
            if ends || way == limits {
                found = verdict;
            }
            if ends {
                break;
            }
        }
        if has_steps {
            let verdict = self.attempt(o, facts, Limits::STEPS);
            if matches!(verdict, Verdict::Unsat) || matches!(verdict, Verdict::Unknown(_)) && !self.goes_farther(o).0 {
                return verdict;
            }
        }
        if let Some(way) = was_cut
            && matches!(self.attempt(o, facts, Limits { work: (MORE_FOR_MASKS * way.work).min(Limits::PART.work.max(way.work)), ..way }), Verdict::Unsat)
        {
            return Verdict::Unsat;
        }
        found
    }
    fn goes_farther(&self, o: &mut Ops) -> (bool, bool) {
        let mut ar = std::mem::take(&mut o.ar);
        let sh = o.sh;
        let mut opens = |wanted: bool| {
            self.solver.farther.iter().any(|t| {
                let mut by = Unfolder { sh, ops: o };
                (by.opened(&ar, *t) == Opened::Steps) == wanted && by.unfold(&mut ar, *t).is_some()
            })
        };
        let found = (self.solver.stopped_early.get() || opens(false), opens(true));
        o.ar = ar;
        found
    }
    pub fn begin_a_function(&mut self) {
        (self.begun, self.on_invariants, self.invariant_since, self.telling_since, self.ran_out) = (self.effort, 0, None, None, false);
    }
    pub fn begin_to_tell(&mut self) {
        self.telling_since.get_or_insert(self.effort);
    }
    fn goes_on_to(&mut self, why: Why) {
        self.on_invariants += self.invariant_since.map_or(0, |at| self.effort - at);
        self.invariant_since = matches!(why, Why::Valid { .. }).then_some(self.effort);
    }
    fn has_run_out(&self) -> bool {
        if self.is_checking_again {
            return false;
        }
        if let Some(since) = self.telling_since {
            return self.effort - since > self.most.for_its_messages;
        }
        let times = if self.certify { MORE_TO_CERTIFY } else { 1 };
        let on_invariants = self.invariant_since.map_or(0, |at| self.on_invariants + self.effort - at);
        self.effort - self.begun > times * self.most.for_a_function || on_invariants > times * self.most.for_its_invariants
    }
    fn attempt(&mut self, o: &mut Ops, facts: &[T], limits: Limits) -> Verdict {
        self.ran_out = self.has_run_out();
        if self.ran_out {
            return Verdict::Exhausted;
        }
        self.stats.solver_calls += 1;
        o.wants_only(facts.last().copied().filter(|_| limits.whole));
        o.keeps_shut(limits.depth == Limits::LITTLE.depth);
        let mut ar = std::mem::take(&mut o.ar);
        let sh = o.sh;
        let verdict = if self.certify {
            let mut noting = Noting { made: ar.made.take(), of: Unfolder { sh, ops: o } };
            let (v, p) = self.solver.solve_with_proof(&mut ar, facts, &mut noting, limits);
            ar.made = noting.made;
            if matches!(v, Verdict::Unsat) {
                self.winning = p.inputs().into_iter().collect();
                self.winning.sort_unstable();
                let p = p.needed();
                let checked = check(&mut ar, facts, &p).unwrap_or_else(|e| panic!("proof rejected: {e}"));
                self.judge.hear(&mut ar, &p);
                for (app, eq) in checked.unfoldings {
                    let again = crate::smt::Unfold::unfold(&mut Unfolder { sh, ops: o }, &mut ar, app);
                    let show = |t: Option<T>| t.map(|t| crate::show::raw(&ar, t).chars().take(2000).collect::<String>());
                    assert!(again == Some(eq), "unfolding of {:?} differs:\n{:?}\n{:?}", show(Some(app)), show(Some(eq)), show(again));
                }
            }
            v
        } else if self.recall.is_on {
            let (v, p) = self.solver.solve_with_proof(&mut ar, facts, &mut Unfolder { sh, ops: o }, limits);
            if matches!(v, Verdict::Unsat) {
                self.winning = p.inputs().into_iter().collect();
                self.winning.sort_unstable();
            }
            v
        } else {
            self.solver.solve(&mut ar, facts, &mut Unfolder { sh, ops: o }, limits)
        };
        o.ar = ar;
        o.wants_only(None);
        o.keeps_shut(false);
        self.effort += self.solver.effort();
        if self.recall.is_on
            && matches!(verdict, Verdict::Unsat)
            && let Some(way) = way(limits)
        {
            self.plan.push(way);
        }
        verdict
    }

    fn relevant(&mut self, ar: &Arena, facts: &[T], goal: T, limits: Limits) -> Vec<T> {
        let (limit, rounds) = most_relevant(limits);
        let mut known: FxHashSet<T> = self.leaves(ar, goal).iter().copied().collect();
        let mut left: Vec<T> = vec![];
        let mut seen = FxHashSet::default();
        for f in facts {
            if seen.insert(*f) {
                left.push(*f);
            }
        }
        let mut out = vec![];
        if left.len() > limit {
            let said = statements(ar, goal);
            left.retain(|f| {
                let near = out.len() < limit && statements(ar, *f).iter().any(|x| said.contains(x));
                if near {
                    out.push(*f);
                }
                !near
            });
        }
        for _ in 0..rounds {
            let mut fresh = vec![];
            left.retain(|f| {
                let l = self.leaves(ar, *f);
                if out.len() < limit && (l.iter().all(|x| !ar.args(*x).is_empty()) || l.iter().any(|x| known.contains(x))) {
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
            let mut out = vec![];
            self.seen.begin(ar, t);
            while let Some(t) = self.seen.next() {
                if ar.op(t) == Op::Sym || ar.op(t) == Op::App && is_of_constants(ar, t) {
                    out.push(t);
                }
                self.seen.open.extend_from_slice(ar.args(t));
            }
            out
        })
    }
}

fn is_of_constants(ar: &Arena, t: T) -> bool {
    ar.args(t).iter().all(|x| !matches!(ar.op(*x), Op::Sym | Op::App) && is_of_constants(ar, *x))
}

#[derive(Clone, Copy)]
pub struct Most {
    pub for_a_function: u64,
    pub for_its_invariants: u64,
    pub for_its_messages: u64,
}
impl Default for Most {
    fn default() -> Most {
        Most { for_a_function: 500_000_000, for_its_invariants: 60_000_000, for_its_messages: 20_000_000 }
    }
}
const MORE_TO_CERTIFY: u64 = 4;
const VERSIONS_THAT_FAIL: usize = 3;
fn named(o: &mut Ops, versions: &[(Vec<T>, T)]) -> Vec<(T, T)> {
    let mut names: Vec<(T, T)> = vec![];
    for (_, app) in versions {
        let v = o.ar.arg(*app, 0);
        if names.iter().all(|x| x.0 != v) {
            let k = o.ar.node(v).k;
            names.push((v, o.ar.sym(k, dream_base::sym::EMPTY)));
        }
    }
    names
}
fn versions_below(o: &mut Ops, last: &[T]) -> Vec<(T, Definition, Vec<T>)> {
    let mut seen: FxHashMap<T, Option<Definition>> = FxHashMap::default();
    let (mut order, mut open) = (vec![], last.iter().map(|app| (*app, false)).collect::<Vec<_>>());
    while let Some((app, is_below_done)) = open.pop() {
        if is_below_done {
            order.push(app);
            continue;
        }
        if seen.contains_key(&app) {
            continue;
        }
        let by = o.defined(app);
        if let Some(by) = &by {
            open.push((app, true));
            open.extend(by.versions.iter().map(|x| (x.1, false)));
        }
        seen.insert(app, by);
    }
    let mut given: FxHashMap<T, Vec<T>> = last.iter().map(|app| (*app, vec![])).collect();
    for app in order.iter().rev() {
        let (Some(Some(by)), Some(own)) = (seen.get(app), given.get(app).cloned()) else { continue };
        for (more, below) in &by.versions {
            let mut all = [&own[..], &more[..]].concat();
            all.sort_unstable();
            all.dedup();
            given.entry(*below).and_modify(|g| g.retain(|x| all.contains(x))).or_insert(all);
        }
    }
    order.into_iter().filter_map(|app| Some((app, seen.remove(&app)??, given.remove(&app)?))).collect()
}

struct Noting<'a, 'p> {
    made: Option<FxHashSet<(Made, T)>>,
    of: Unfolder<'a, 'p>,
}
impl Unfold for Noting<'_, '_> {
    fn opened(&self, ar: &Arena, app: T) -> Opened {
        self.of.opened(ar, app)
    }
    fn unfold(&mut self, ar: &mut Arena, app: T) -> Option<T> {
        ar.made = self.made.take();
        let r = self.of.unfold(ar, app);
        self.made = ar.made.take();
        r
    }
}

fn statements(ar: &Arena, t: T) -> FxHashSet<T> {
    let (mut out, mut open) = (FxHashSet::default(), vec![t]);
    while let Some(t) = open.pop() {
        match ar.op(t) {
            Op::Not | Op::And | Op::Or => open.extend_from_slice(ar.args(t)),
            Op::App => _ = out.insert(t),
            _ => {}
        }
    }
    out
}
fn undecided(ar: &Arena, goal: T) -> Option<T> {
    let mut queue = vec![goal];
    let mut seen: FxHashSet<T> = queue.iter().copied().collect();
    let mut next = 0;
    while let Some(&t) = queue.get(next) {
        next += 1;
        if ar.op(t) == Op::Ite && ar.node(ar.arg(t, 0)).free == 0 {
            let mut c = ar.arg(t, 0);
            while matches!(ar.op(c), Op::Not | Op::Or) {
                c = ar.arg(c, 0);
            }
            return Some(c);
        }
        queue.extend(ar.args(t).iter().filter(|a| seen.insert(**a)));
    }
    None
}

fn given(ar: &mut Arena, facts: &[T], c: T) -> Vec<(T, Option<usize>)> {
    let parts = if ar.op(c) == Op::And { [&[c], ar.args(c)].concat() } else { vec![c] };
    let known: Vec<(T, T)> = parts.into_iter().map(|p| if ar.op(p) == Op::Not { (ar.arg(p, 0), Arena::FALSE) } else { (p, Arena::TRUE) }).collect();
    let mut out = vec![(c, None)];
    for (i, f) in facts.iter().enumerate() {
        let f = ar.replace(*f, &known);
        if f != Arena::TRUE || i + 1 == facts.len() {
            out.push((f, Some(i)));
        }
    }
    out
}

#[derive(Default)]
struct Seen {
    turn: u32,
    last: Vec<u32>,
    open: Vec<T>,
}
impl Seen {
    fn has_at_most(&mut self, ar: &Arena, t: T, parts: usize) -> bool {
        self.begin(ar, t);
        let mut left = parts;
        while let Some(t) = self.next() {
            if left == 0 {
                return false;
            }
            left -= 1;
            self.open.extend_from_slice(ar.args(t));
        }
        true
    }
    fn begin(&mut self, ar: &Arena, t: T) {
        self.turn = self.turn.checked_add(1).unwrap_or_else(|| {
            self.last.clear();
            1
        });
        if self.last.len() < ar.len() {
            self.last.resize(ar.len(), 0);
        }
        self.open.clear();
        self.open.push(t);
    }
    fn next(&mut self) -> Option<T> {
        while let Some(t) = self.open.pop() {
            if std::mem::replace(&mut self.last[t.0 as usize], self.turn) != self.turn {
                return Some(t);
            }
        }
        None
    }
}

fn mentions(ar: &Arena, t: T, op: Op) -> bool {
    ar.op(t) == op || ar.args(t).iter().any(|a| mentions(ar, *a, op))
}

fn strongest(ar: &Arena, facts: &[T]) -> Vec<T> {
    let mut best: FxHashMap<Vec<(T, i128)>, (i128, T)> = FxHashMap::default();
    let shape = |f: T| {
        let (atom, truth) = if ar.op(f) == Op::Not { (ar.arg(f, 0), false) } else { (f, true) };
        (ar.op(atom) == Op::Le).then(|| {
            let l = ar.lin(ar.arg(atom, 0));
            if truth { (l.v, l.k) } else { (l.v.into_iter().map(|x| (x.0, -x.1)).collect(), 1 - l.k) }
        })
    };
    for f in facts {
        if let Some((v, k)) = shape(*f) {
            let e = best.entry(v).or_insert((k, *f));
            if k > e.0 {
                *e = (k, *f);
            }
        }
    }
    facts.iter().copied().filter(|f| shape(*f).is_none_or(|(v, _)| best[&v].1 == *f)).collect()
}

pub fn parts(ar: &mut Arena, g: T) -> Vec<T> {
    fn split(ar: &mut Arena, g: T, out: &mut Vec<T>, left: &mut usize) {
        if *left == 0 {
            return;
        }
        let all = ar.args(g).to_vec();
        match ar.op(g) {
            Op::And => all.into_iter().for_each(|x| split(ar, x, out, left)),
            Op::Or if let Some(i) = all.iter().position(|x| ar.op(*x) == Op::And && ar.args(*x).len() <= 6) => {
                for x in ar.args(all[i]).to_vec() {
                    let mut w = all.clone();
                    w[i] = x;
                    let y = ar.or(&w);
                    split(ar, y, out, left);
                }
            }
            _ => {
                *left -= 1;
                out.push(g);
            }
        }
    }
    let (mut out, mut left) = (vec![], MOST_PARTS);
    split(ar, g, &mut out, &mut left);
    if left == 0 { vec![g] } else { out }
}

fn sides(ar: &mut Arena, tree: &Tree, mut node: u32, goal: T) -> Option<[(u32, T); 2]> {
    for _ in 0..JOINS_LOOKED_AT {
        while !matches!(tree.nodes[node as usize].kind, NodeKind::Join { .. }) {
            if node == ROOT {
                return None;
            }
            node = tree.nodes[node as usize].prev;
        }
        let NodeKind::Join { cond, a, b } = tree.nodes[node as usize].kind else { return None };
        let not = ar.not(cond);
        let there = ar.replace(goal, &[(cond, Arena::FALSE), (not, Arena::TRUE)]);
        if there != goal {
            return Some([(b, there), (a, ar.replace(goal, &[(cond, Arena::TRUE), (not, Arena::FALSE)]))]);
        }
        node = tree.nodes[node as usize].prev;
    }
    None
}

fn unsettled(tree: &Tree, loops: &[Loop], join: u32) -> Option<usize> {
    let NodeKind::Join { a, b, .. } = tree.nodes[join as usize].kind else { return None };
    let base = tree.nodes[join as usize].prev;
    [a, b].into_iter().flat_map(|end| tree.between(end, base)).find_map(|id| match tree.nodes[id as usize].kind {
        NodeKind::Head(l) => (!loops[l as usize].settled).then_some(l as usize),
        _ => unsettled(tree, loops, id),
    })
}

#[derive(Clone, Default)]
struct Said {
    known: FxHashMap<T, bool>,
    numbers: FxHashMap<T, T>,
    either: Vec<T>,
}
impl Said {
    fn when(&mut self, ar: &Arena, t: T, is: bool) {
        self.known.insert(t, is);
        match (ar.op(t), is) {
            (Op::Not, _) => self.when(ar, ar.arg(t, 0), !is),
            (Op::And, true) | (Op::Or, false) => ar.args(t).iter().for_each(|x| self.when(ar, *x, is)),
            (Op::Or, true) if ar.args(t).len() <= MOST_SAID_AT_ONCE => self.either.push(t),
            (Op::Eq, true) => {
                if let Some((v, k)) = number_of(ar, t) {
                    self.numbers.insert(v, k);
                }
            }
            _ => {}
        }
    }
    fn decides(&self, ar: &Arena, t: T) -> Option<bool> {
        if let Some(is) = self.known.get(&t) {
            return Some(*is);
        }
        let whole = match ar.op(t) {
            Op::Not => return self.decides(ar, ar.arg(t, 0)).map(|is| !is),
            Op::Eq => return number_of(ar, t).and_then(|(v, k)| self.numbers.get(&v).map(|n| *n == k)),
            Op::And => true,
            Op::Or => false,
            _ => return None,
        };
        let mut all = Some(whole);
        for x in ar.args(t) {
            match self.decides(ar, *x) {
                Some(is) if is != whole => return Some(is),
                Some(_) => {}
                None => all = None,
            }
        }
        all
    }
}
fn number_of(ar: &Arena, eq: T) -> Option<(T, T)> {
    let (a, b) = (ar.arg(eq, 0), ar.arg(eq, 1));
    match (ar.as_int(a), ar.as_int(b)) {
        (None, Some(_)) => Some((a, b)),
        (Some(_), None) => Some((b, a)),
        _ => None,
    }
}
fn most_relevant(limits: Limits) -> (usize, usize) {
    if limits.conflicts > 1000 { (260, 260) } else { (80, 5) }
}
fn all_said(ar: &mut Arena, tree: &Tree, loops: &[Loop], join: u32, deeper: usize, around: &mut Vec<T>) -> Option<usize> {
    let n = tree.nodes[join as usize];
    let NodeKind::Join { cond, a, b } = n.kind else { return Some(0) };
    let (not, mut all) = (ar.not(cond), 0);
    for (given, end) in [(cond, a), (not, b)] {
        around.push(given);
        let (mut here, mut at) = (Some(0), end);
        while at != n.prev && at != ROOT && here.is_some() {
            let more = match tree.nodes[at as usize].kind {
                NodeKind::Fact(f) => Some(!around.contains(&f) as usize),
                NodeKind::Head(l) => Some(loops[l as usize].kept.len()),
                NodeKind::Join { .. } if deeper == 0 => None,
                NodeKind::Join { .. } => all_said(ar, tree, loops, at, deeper - 1, around),
                NodeKind::Root | NodeKind::Once(_) => Some(0),
            };
            here = here.zip(more).map(|(x, y)| x + y).filter(|n| *n <= MOST_OF_A_SIDE);
            at = tree.nodes[at as usize].prev;
        }
        around.pop();
        all += here?;
    }
    Some(all)
}

struct Arms<'t> {
    tree: &'t Tree,
    loops: &'t [Loop],
    around: Vec<T>,
    unless: Vec<(T, Option<usize>)>,
    found: Vec<(T, Option<usize>)>,
    is_met: bool,
}
impl Arms<'_> {
    fn follow(&mut self, ar: &mut Arena, join: u32, said: &Said, around: Option<usize>) {
        let (tree, loops) = (self.tree, self.loops);
        let n = tree.nodes[join as usize];
        let NodeKind::Join { cond, a, b } = n.kind else { return };
        let is = said.decides(ar, cond);
        self.is_met |= is == Some(true);
        for (end, holds) in [(a, true), (b, false)] {
            if is == Some(!holds) {
                continue;
            }
            let not = ar.not(cond);
            let (given, unless) = if holds { (cond, not) } else { (not, cond) };
            self.around.push(given);
            self.unless.push((unless, around));
            let here = Some(self.unless.len() - 1);
            for id in tree.between(end, n.prev) {
                match tree.nodes[id as usize].kind {
                    NodeKind::Fact(f) if is.is_some() && !self.around.contains(&f) => self.found.push((f, here)),
                    NodeKind::Head(l) if is.is_some() => self.found.extend(loops[l as usize].kept.iter().map(|f| (*f, here))),
                    NodeKind::Join { .. } => self.follow(ar, id, said, here),
                    _ => {}
                }
            }
            self.around.pop();
        }
    }
    fn told(&self, ar: &mut Arena, fact: T, mut around: Option<usize>) -> T {
        let mut any = vec![fact];
        while let Some(i) = around {
            any.push(self.unless[i].0);
            around = self.unless[i].1;
        }
        ar.or(&any)
    }
}

fn joined(ar: &mut Arena, tree: &Tree, loops: &[Loop], join: u32, limit: usize, out: &mut Vec<T>) {
    joined_within(ar, tree, loops, join, limit, JOINS_IN_JOINS, &mut vec![], out)
}
fn joined_within(ar: &mut Arena, tree: &Tree, loops: &[Loop], join: u32, limit: usize, deeper: usize, around: &mut Vec<T>, out: &mut Vec<T>) {
    let n = tree.nodes[join as usize];
    let NodeKind::Join { cond, a, b } = n.kind else { return };
    let not = ar.not(cond);
    for (given, end) in [(cond, a), (not, b)] {
        let mut list = vec![];
        around.push(given);
        for id in tree.between(end, n.prev) {
            match tree.nodes[id as usize].kind {
                NodeKind::Fact(f) if around.contains(&f) => {}
                NodeKind::Fact(f) => list.push(f),
                NodeKind::Head(l) => list.extend(&loops[l as usize].kept),
                NodeKind::Join { .. } if deeper > 0 => joined_within(ar, tree, loops, id, limit, deeper - 1, around, &mut list),
                NodeKind::Join { .. } | NodeKind::Root | NodeKind::Once(_) => {}
            }
        }
        around.pop();
        let skip = list.len().saturating_sub(limit);
        for f in &list[skip..] {
            let f = ar.implies(given, *f);
            if f != Arena::TRUE {
                out.push(f);
            }
        }
    }
}
