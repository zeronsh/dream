use crate::ctx::*;
use crate::infer::growth;
use crate::memory::Asker;
use crate::ops::{Frame, Gap, Lack, LeftOut, Need, Ops, Place, Proj};
use crate::shared::{FnInfo, Source};
use crate::term::{Arena, INF, K, Op, Sort, T};
use crate::visit::{Change, Changes, children, closure_of, distinct};
use dream_base::{FxHashMap, Span, Symbol, sym};
use dream_sema::resolve;
use dream_thir::order::{self, Turn};
use dream_thir::*;
use std::rc::Rc;

pub struct Exit {
    cond: T,
    at: u32,
    delta: Vec<(LocalId, T)>,
    value: T,
    plain: bool,
}
struct Operand {
    value: T,
    place: Option<Place>,
}
#[derive(Clone)]
struct Failing {
    at: u32,
    env: Vec<T>,
}
#[derive(Clone)]
struct Deferred {
    does: ExprId,
    changes: Vec<(LocalId, Change)>,
    relies_on: Vec<LocalId>,
    at: Span,
}
struct Target {
    id: LoopId,
    body: ExprId,
    index: usize,
    span: Span,
    cells: Vec<Cell>,
    step: Option<(T, T)>,
    invariants: Vec<ExprId>,
    measure: Vec<T>,
    decreases: Vec<ExprId>,
    counter: Option<(PatId, T)>,
    deferred: usize,
    exits: Vec<Exit>,
}
#[derive(Clone)]
enum Items {
    Range(T, T),
    Elements(T),
    Windows(T, T),
    Chunks(T, T),
    Chars(T),
    Enumerate(Box<Items>),
    Some(Box<Items>),
    Zip(Box<Items>, Box<Option<Items>>),
}
#[derive(Clone, Copy)]
struct Cell {
    local: LocalId,
    proj: [Option<Proj>; 2],
}

#[derive(Clone)]
pub struct Shown {
    pub place: Place,
    pub ty: Ty,
    pub at: T,
    pub may_be_gone: bool,
    pub broken: bool,
    pub unsettled: bool,
}

#[derive(Clone, Copy)]
pub struct Whole {
    pub of: Ty,
    pub memory: T,
    pub node: u32,
    pub surely: bool,
}

pub struct Exec<'a, 'p> {
    pub whole: FxHashMap<T, Vec<Whole>>,
    pub shown: Vec<Shown>,
    pub heads: FxHashMap<T, T>,
    pub homes: Vec<(LocalId, T)>,
    pub pointed_at: Option<(DefId, dream_base::hash::FxHashSet<LocalId>)>,
    pub owners: Option<(DefId, dream_base::hash::FxHashSet<ExprId>, bool)>,
    pub o: &'a mut Ops<'p>,
    pub fr: Frame<'p>,
    pub tree: Tree,
    pub at: u32,
    pub dead: bool,
    pub obligations: Vec<Obligation>,
    pub loops: Vec<Loop>,
    pub scenes: Vec<Scene<'p>>,
    pub expected: Vec<(ExprId, u8)>,
    pub assumptions: Vec<Assumption>,
    pub changes: Option<Changes>,
    targets: Vec<Target>,
    deferred: Vec<Deferred>,
    sources: Vec<Source<'p>>,
    pub closures: Vec<(ClosureId, T)>,
    pub lent_out: Vec<(T, Ty)>,
    pub takes: Option<(DefId, bool)>,
    pub taken: Vec<(T, Ty)>,
    pub believed: Vec<Believed>,
    reasons: bool,
    fail_at: Option<Failing>,
    leaving: Span,
    pub guarded: bool,
    pub gives: bool,
    runs_with: ExprId,
    items: FxHashMap<T, Items>,
    wholes: FxHashMap<ExprId, T>,
    steps: FxHashMap<ExprId, T>,
    pub asked: Vec<crate::memory::Asked>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Belief {
    Required,
    Assumed,
}
#[derive(Clone, Copy)]
pub struct Believed {
    pub before: u32,
    pub after: u32,
    pub at: Span,
    pub what: Belief,
}

pub fn bit(n: Need) -> u8 {
    match n {
        Need::InBounds => fact::IN_BOUNDS,
        Need::NoOverflow => fact::NO_OVERFLOW,
        Need::Nonzero => fact::NONZERO,
        Need::ShiftOk => fact::SHIFT_OK,
        Need::BetweenChars => fact::BETWEEN_CHARS,
        Need::Ends => 0,
    }
}

const MOST_LEFT_TO_LOOPS: usize = 200;
const JUNK: T = Arena::TRUE;

macro_rules! ev {
    ($s:expr, $e:expr) => {{
        let v = $s.ex($e);
        if $s.dead {
            return JUNK;
        }
        v
    }};
}

impl<'a, 'p> Exec<'a, 'p> {
    pub fn new(o: &'a mut Ops<'p>, fr: Frame<'p>) -> Exec<'a, 'p> {
        let mut tree = Tree::default();
        tree.clear();
        let guarded = o.sh.any_invariant || o.memory.on;
        let mut x = Exec {
            o,
            fr,
            tree,
            at: ROOT,
            dead: false,
            obligations: vec![],
            loops: vec![],
            scenes: vec![],
            expected: vec![],
            assumptions: vec![],
            changes: None,
            targets: vec![],
            deferred: vec![],
            sources: vec![],
            closures: vec![],
            lent_out: vec![],
            takes: None,
            taken: vec![],
            believed: vec![],
            reasons: false,
            fail_at: None,
            leaving: Span::NONE,
            guarded,
            gives: false,
            shown: vec![],
            heads: FxHashMap::default(),
            whole: FxHashMap::default(),
            pointed_at: None,
            owners: None,
            homes: vec![],
            runs_with: ExprId::NONE,
            items: FxHashMap::default(),
            wholes: FxHashMap::default(),
            steps: FxHashMap::default(),
            asked: vec![],
        };
        x.starts_with_memory();
        x
    }

    pub fn run(&mut self) {
        let (b, def) = (self.fr.body, self.fr.def);
        let args: Vec<T> = b
            .params
            .iter()
            .map(|&l| {
                let v = self.o.fresh(self.fr.local_ty(l), b.locals[l].name);
                self.fr.env[l.0 as usize] = v;
                v
            })
            .collect();
        self.flush();
        for l in &b.params {
            self.trust_local(*l);
        }
        self.fr.old = self.fr.env.clone();
        let sources = self.asks_no_more_than_promised(&args);
        let before = self.at;
        for s in &sources {
            if s.requires {
                if s.def == def {
                    let mut fr = self.o.frame(s, &args);
                    for c in &s.body.requires {
                        let v = self.state_in(&mut fr, *c, &[]);
                        self.assume(v);
                    }
                    continue;
                }
                for (c, _) in self.clauses(s, &args, &s.body.requires).1 {
                    self.assume(c);
                }
            }
        }
        self.believes(before, &b.requires, Belief::Required);
        self.starts_with_what_is_stated(&args);
        self.fr.log.clear();
        let v = self.ex(b.value.0);
        if !self.dead {
            self.leaving = b.exprs[b.value.0].span;
            self.leave(v);
        }
    }
    fn asks_no_more_than_promised(&mut self, args: &[T]) -> Vec<Source<'p>> {
        self.sources = self.o.sh.contracts(self.fr.def, &[]);
        let sources = self.sources.clone();
        if let [own, promised] = &sources[..]
            && !promised.requires
        {
            let start = self.at;
            for (c, _) in self.clauses(promised, args, &promised.body.requires).1 {
                self.assume(c);
            }
            let (from, clauses) = self.clauses(own, args, &own.body.requires);
            for (c, e) in clauses {
                self.oblige_clause(c, Why::Inherited { clause: own.body.exprs[e].span, promised: promised.def }, &from, e, Named::Alike);
            }
            self.goes_on_at(start);
        }
        sources
    }
    fn exist(&mut self, gaps: Option<Vec<Gap>>, given: &[T], within: ExprId) {
        self.flush();
        for g in gaps.into_iter().flatten() {
            let given = self.o.ar.and(given);
            let goal = self.o.ar.implies(given, g.cond);
            self.owes(goal, Why::Exists { at: g.at, lack: g.lack, within }, |_| None);
        }
    }
    fn state(&mut self, e: ExprId, within: ExprId) -> T {
        self.o.gaps = Some(vec![]);
        let v = self.o.eval(&mut self.fr, e);
        let gaps = self.o.gaps.take();
        self.exist(gaps, &[], within);
        v
    }
    pub fn exists(&mut self, e: ExprId) {
        self.o.gaps = Some(vec![]);
        self.o.eval(&mut self.fr, e);
        let mut gaps = self.o.gaps.take().unwrap();
        gaps.retain(|g| !matches!(g.lack, Lack::Result(_)));
        self.exist(Some(gaps), &[], ExprId::NONE);
    }
    fn state_in(&mut self, fr: &mut Frame<'p>, e: ExprId, given: &[T]) -> T {
        self.o.gaps = Some(vec![]);
        let v = self.o.eval(fr, e);
        let gaps = self.o.gaps.take();
        self.exist(gaps, given, ExprId::NONE);
        v
    }
    pub fn stated_alone(&mut self) {
        let b = self.fr.body;
        for l in &b.params {
            let v = self.o.fresh(self.fr.local_ty(*l), b.locals[*l].name);
            self.fr.env[l.0 as usize] = v;
            self.trust_local(*l);
        }
        self.flush();
        self.fr.old = self.fr.env.clone();
        self.fr.math = true;
        for c in &b.requires {
            let v = self.state(*c, ExprId::NONE);
            self.assume(v);
        }
        if b.ensures.is_empty() {
            return;
        }
        for l in &b.params {
            if self.o.sh.p.fns.get(&self.fr.def).is_some_and(|s| s.params[l.0 as usize].mode == Mode::Mut) {
                let v = self.o.fresh(self.fr.local_ty(*l), b.locals[*l].name);
                self.fr.env[l.0 as usize] = v;
                self.trust_local(*l);
            }
        }
        if b.result_local.0.is_some() {
            let v = self.o.fresh(self.fr.local_ty(b.result_local.0), sym::EMPTY);
            self.fr.env[b.result_local.0.0 as usize] = v;
            self.trust_local(b.result_local.0);
        }
        self.flush();
        for c in &b.ensures {
            let v = self.state(*c, ExprId::NONE);
            self.assume(v);
        }
    }
    pub fn ghost(&mut self) {
        let b = self.fr.body;
        for l in &b.params {
            let v = self.o.fresh(self.fr.local_ty(*l), b.locals[*l].name);
            self.fr.env[l.0 as usize] = v;
            self.trust_local(*l);
        }
        self.flush();
        self.fr.old = self.fr.env.clone();
        let args: Vec<T> = b.params.iter().map(|l| self.fr.env[l.0 as usize]).collect();
        let mut promised = self.asks_no_more_than_promised(&args);
        promised.retain(|s| s.def != self.fr.def);
        let before = self.at;
        for c in &b.requires {
            let v = self.state(*c, ExprId::NONE);
            self.assume(v);
        }
        for s in promised.iter().filter(|s| s.requires) {
            for (c, _) in self.clauses(s, &args, &s.body.requires).1 {
                self.assume(c);
            }
        }
        self.believes(before, &b.requires, Belief::Required);
        let mut result = T::NONE;
        if b.value.0.is_some() {
            (self.o.proving, self.o.in_body) = (Some(self.fr.def), true);
            self.o.family = self.o.sh.family(self.fr.def).clone();
            self.reasons = b.exprs[b.value.0].ty == Ty::UNIT || b.stmts.raw.iter().any(|s| matches!(s.kind, StmtKind::Assert { .. } | StmtKind::Expr(_)));
            let v = if self.reasons { self.ex(b.value.0) } else { self.state(b.value.0, ExprId::NONE) };
            self.o.in_body = false;
            self.flush();
            if b.result_local.0.is_some() {
                self.fr.env[b.result_local.0.0 as usize] = v;
            }
            result = v;
        }
        for c in &b.ensures {
            let v = self.state(*c, ExprId::NONE);
            let clause = b.exprs[*c].span;
            self.oblige_own(v, Why::Ensures { at: clause, clause, promised: self.fr.def }, *c);
        }
        for s in &promised {
            let (from, clauses) = self.promises(s, &args, &args, result);
            for (c, e) in clauses {
                self.oblige_clause(c, Why::Ensures { at: self.o.sh.p.defs[self.fr.def].span, clause: s.body.exprs[e].span, promised: s.def }, &from, e, Named::Alike);
            }
        }
    }
    pub fn clauses(&mut self, s: &Source<'p>, args: &[T], which: &[ExprId]) -> (Rc<Frame<'p>>, Vec<(T, ExprId)>) {
        let mut fr = self.o.frame(s, args);
        let values = which
            .iter()
            .map(|c| {
                let v = self.o.eval(&mut fr, *c);
                self.flush();
                (v, *c)
            })
            .collect();
        (Rc::new(fr), values)
    }

    pub fn flush(&mut self) {
        for i in 0..self.o.side.len() {
            self.at = self.tree.push(self.at, NodeKind::Fact(self.o.side[i]));
        }
        self.o.side.clear();
    }
    pub fn goes_on_at(&mut self, node: u32) {
        self.o.memory.parts_at(self.at);
        self.o.memory.parts_at(node);
        self.at = node;
    }
    pub fn leaves_from(&mut self) -> u32 {
        self.o.memory.parts_at(self.at);
        self.at
    }
    fn believes(&mut self, before: u32, clauses: &[ExprId], what: Belief) {
        let b = self.fr.body;
        if let [first, .., last] | [first @ last] = clauses
            && !clauses.iter().any(|c| matches!(b.exprs[*c].kind, ExprKind::Bool(false)))
        {
            self.believed.push(Believed { before, after: self.at, at: b.exprs[*first].span.to(b.exprs[*last].span), what });
        }
    }
    pub fn assume(&mut self, f: T) {
        self.flush();
        self.at = self.tree.push(self.at, NodeKind::Fact(f));
        self.o.is_sure_of(f, self.at);
    }
    pub fn oblige(&mut self, goal: T, why: Why) {
        self.owes(goal, why, |_| None);
    }
    pub fn oblige_own(&mut self, goal: T, why: Why, e: ExprId) {
        self.owes(goal, why, |own| Some(Clause::of(own, e, Named::Alike)));
    }
    fn oblige_clause(&mut self, goal: T, why: Why, from: &Rc<Frame<'p>>, e: ExprId, named: Named) {
        self.owes(goal, why, |_| Some(Clause::of(from, e, named)));
    }
    pub fn owes(&mut self, goal: T, why: Why, clause: impl FnOnce(&Rc<Frame<'p>>) -> Option<Clause<'p>>) {
        self.flush();
        let scene = if why.is_contract() && goal != Arena::TRUE {
            let own = Rc::new(self.fr.now());
            let clause = clause(&own);
            self.scenes.push(Scene { own, clause });
            self.scenes.len() as u32 - 1
        } else {
            u32::MAX
        };
        self.obligations.push(Obligation { node: self.at, goal, why, scene, runs_with: self.runs_with });
    }
    fn check(&mut self, e: ExprId, bits: u8, f: impl FnOnce(&mut Ops<'p>) -> T) -> T {
        self.expected.push((e, bits));
        self.o.needs = Some(vec![]);
        let v = f(self.o);
        let needs = self.o.needs.take().unwrap();
        self.flush();
        for (n, c) in needs {
            self.obligations.push(Obligation { node: self.at, goal: c, why: Why::Check(e, n), scene: u32::MAX, runs_with: ExprId::NONE });
            self.assume(c);
        }
        v
    }

    fn undo(&mut self, mark: usize) -> Vec<(LocalId, T)> {
        let mut delta: Vec<(LocalId, T)> = vec![];
        for i in mark..self.fr.log.len() {
            let l = self.fr.log[i].0;
            if !delta.iter().any(|d| d.0 == l) {
                delta.push((l, self.fr.env[l.0 as usize]));
            }
        }
        while self.fr.log.len() > mark {
            let (l, v) = self.fr.log.pop().unwrap();
            self.fr.env[l.0 as usize] = v;
        }
        self.sync_memory();
        delta
    }
    fn branch(&mut self, base: u32, cond: T, exits: &mut Vec<Exit>, f: impl FnOnce(&mut Self) -> T) {
        let mark = self.fr.log.len();
        self.goes_on_at(base);
        self.assume(cond);
        let start = self.at;
        let value = f(self);
        self.flush();
        let delta = self.undo(mark);
        if !self.dead {
            exits.push(Exit { cond, at: self.leaves_from(), delta, value, plain: self.at == start });
        }
        self.dead = false;
        self.goes_on_at(base);
    }
    fn merge(&mut self, base: u32, mut exits: Vec<Exit>) -> T {
        let Some(mut last) = exits.pop() else {
            self.dead = true;
            return JUNK;
        };
        if exits.is_empty() {
            self.goes_on_at(last.at);
            for (l, v) in last.delta {
                self.fr.set(l, v);
            }
            self.sync_memory();
            return last.value;
        }
        let plain = last.plain && exits.iter().all(|e| e.plain);
        let mut locals: Vec<LocalId> = last.delta.iter().chain(exits.iter().flat_map(|e| &e.delta)).map(|d| d.0).collect();
        locals.sort();
        locals.dedup();
        let slot = self.memory_slot();
        let (mut whole, mut valid) = (vec![], vec![]);
        for l in locals {
            let old = self.fr.env[l.0 as usize];
            let of = |e: &Exit| e.delta.iter().find(|d| d.0 == l).map_or(old, |d| d.1);
            let mut v = of(&last);
            for e in exits.iter().rev() {
                let x = of(e);
                v = if v.is_none() || x == v {
                    x
                } else if x.is_none() {
                    v
                } else {
                    self.o.choose(e.cond, x, v)
                };
            }
            if l < slot && self.o.memory.on {
                let left = |e: &Exit| e.delta.iter().find(|d| d.0 == slot).map_or(self.fr.env[slot.0 as usize], |d| d.1);
                let all: Vec<(T, u32, T)> = exits.iter().chain([&last]).map(|e| (of(e), e.at, left(e))).collect();
                whole.extend(self.whole_in_all(l, &all).map(|surely| (l, v, surely)));
            }
            if v != old {
                self.fr.set(l, v);
            }
            if l < slot && exits.iter().any(|e| of(e) != of(&last)) {
                let all: Vec<(T, u32)> = exits.iter().chain([&last]).map(|e| (of(e), e.at)).collect();
                valid.extend(self.valid_in_all(l, &all).map(|kept| (l, v, kept)));
            }
        }
        while let Some(e) = exits.pop() {
            last.value = self.o.choose(e.cond, e.value, last.value);
            if !plain {
                last.at = self.tree.push(base, NodeKind::Join { cond: e.cond, a: e.at, b: last.at });
            }
        }
        self.goes_on_at(if plain { base } else { last.at });
        self.sync_memory();
        for (l, v, surely) in whole {
            self.is_whole(v, self.fr.local_ty(l), surely);
        }
        for (l, v, kept) in valid {
            self.trust_once(v, self.fr.local_ty(l), kept);
        }
        last.value
    }
    fn valid_in_all(&mut self, l: LocalId, exits: &[(T, u32)]) -> Option<Vec<(u32, T)>> {
        let t = self.fr.local_ty(l);
        if !self.guarded || self.o.memory.on || !self.o.carries(t) || exits.iter().any(|x| x.0.is_none()) {
            return None;
        }
        let before = std::mem::take(&mut self.o.side);
        let mut kept = vec![];
        let is_changed = |o: &Ops, v: T| matches!(o.ar.op(v), Op::Upd | Op::Mk);
        let (last, first): (Vec<_>, Vec<_>) = exits.iter().partition(|x| is_changed(self.o, x.0));
        let is_known = first.into_iter().chain(last).all(|(v, at)| {
            let valid = self.o.valid(v, t);
            let of_all = std::mem::take(&mut self.o.side);
            self.is_known_once(at, valid, &of_all, &mut kept).is_some()
        });
        self.o.side = before;
        is_known.then_some(kept)
    }
    fn is_known_once(&self, at: u32, goal: T, of_all: &[T], kept: &mut Vec<(u32, T)>) -> Option<()> {
        let ar = &self.o.ar;
        let mut open = ar.all_of(goal);
        let because = |open: &mut Vec<T>, f: T| {
            let known = ar.all_of(f);
            open.retain(|x| !known.contains(x));
            for x in open.iter_mut() {
                *x = ar.premise_of(f, *x).unwrap_or(*x);
            }
        };
        of_all.iter().for_each(|f| because(&mut open, *f));
        let mut here = at;
        while here != ROOT && !open.is_empty() {
            match self.tree.nodes[here as usize].kind {
                NodeKind::Fact(f) => because(&mut open, f),
                NodeKind::Head(l) => {
                    let heads = &self.loops[l as usize].heads;
                    open.retain(|x| {
                        let is_of_this = ar.speaks_of(*x, heads);
                        if is_of_this && !kept.contains(&(l, *x)) {
                            kept.push((l, *x));
                        }
                        !is_of_this
                    });
                }
                NodeKind::Once(i) => {
                    let (once, before) = (&self.tree.once[i as usize], open.len());
                    let known = ar.all_of(once.then);
                    open.retain(|x| !known.contains(x));
                    if open.len() < before {
                        once.kept.iter().filter(|k| !kept.contains(k)).copied().collect::<Vec<_>>().into_iter().for_each(|k| kept.push(k));
                    }
                }
                NodeKind::Root | NodeKind::Join { .. } => {}
            }
            here = self.tree.nodes[here as usize].prev;
        }
        (open.is_empty() && kept.len() <= MOST_LEFT_TO_LOOPS).then_some(())
    }
    fn stepped(&mut self, place: &Place, v: T, t: Ty, span: Span) -> T {
        self.owe(v, t, span, When::Passed, sym::EMPTY);
        let n = self.o.fresh(t, sym::EMPTY);
        self.o.takes_over(n, t, &[v]);
        self.write(place, n, span);
        self.trust(n, t);
        n
    }
    fn unreachable(&mut self, e: ExprId) {
        self.obligations.push(Obligation { node: self.at, goal: Arena::FALSE, why: Why::Unreachable(e), scene: u32::MAX, runs_with: ExprId::NONE });
    }

    fn values_of(&mut self, all: &[(LocalId, Change)]) -> Vec<T> {
        if !self.o.memory.on {
            return vec![];
        }
        all.iter().filter(|x| self.fr.env[x.0.0 as usize].is_some() || self.fr.alias.contains_key(&x.0)).map(|x| x.0).collect::<Vec<_>>().into_iter().map(|l| self.o.local(&self.fr, l)).collect()
    }
    fn havoc(&mut self, l: LocalId, c: Change, from: &[T]) {
        let place = match self.fr.alias.get(&l) {
            Some(p) => p.clone(),
            None => Place { root: l, proj: vec![] },
        };
        let (cur, t) = (self.o.read(&self.fr, &place), self.fr.local_ty(l));
        let v = self.changed(cur, t, c, self.fr.body.locals[l].name);
        self.o.takes_over(v, t, from);
        self.o.write(&mut self.fr, &place, v);
        self.flush();
    }
    pub fn changed(&mut self, cur: T, t: Ty, c: Change, name: Symbol) -> T {
        if let Some(x) = self.o.sh.ghost(t) {
            return if matches!(c, Change::Elements | Change::Contents) { self.changed(cur, x, c, name) } else { self.o.fresh(t, name) };
        }
        match c {
            Change::Whole => self.like(cur, t, name),
            Change::Field(i) | Change::ElementsOf(i) => {
                let p = self.o.field_proj(t, 0, i);
                let old = self.o.get(cur, p);
                let ft = self.o.field_ty(t, 0, i);
                let name = self.o.field_name(t, i);
                let new = if matches!(c, Change::ElementsOf(_)) { self.changed(old, ft, Change::Elements, name) } else { self.like(old, ft, name) };
                self.o.put(cur, &[p], new)
            }
            Change::Elements | Change::Contents if self.o.is_vec(t) => {
                let k = self.o.vec_kind(t);
                let old = self.o.get(cur, Proj::VecSeq(k));
                let new = self.same_length(old);
                self.o.put(cur, &[Proj::VecSeq(k)], new)
            }
            Change::Elements | Change::Contents if self.o.ar.is_seq(cur) => self.same_length(cur),
            Change::Contents if self.o.is_one_shape(t) => {
                let mut cur = cur;
                for i in 0..self.o.field_count(t, 0) {
                    let ft = self.o.field_ty(t, 0, i);
                    if crate::shared::holds_elements(self.o.sh.p, ft) {
                        let p = self.o.field_proj(t, 0, i);
                        let old = self.o.get(cur, p);
                        let new = self.changed(old, ft, c, self.o.field_name(t, i));
                        cur = self.o.put(cur, &[p], new);
                    }
                }
                cur
            }
            Change::Elements | Change::Contents => self.o.fresh(t, name),
        }
    }
    fn like(&mut self, cur: T, t: Ty, name: Symbol) -> T {
        if self.o.ar.is_seq(cur) && matches!(self.o.bare(t).kind(), TyKind::Array(..)) { self.same_length(cur) } else { self.o.fresh(t, name) }
    }
    pub fn lent(&self, t: Ty) -> Change {
        if matches!(self.o.bare(t).kind(), TyKind::Slice(_)) { Change::Elements } else { Change::Whole }
    }
    fn same_length(&mut self, old: T) -> T {
        let k = self.o.ar.node(old).k;
        let s = self.o.ar.sym(k, self.o.ar.hint(old).unwrap_or(sym::EMPTY));
        let (n, m) = (self.o.ar.seq_len(s), self.o.ar.seq_len(old));
        let f = self.o.ar.eq(n, m);
        self.o.fact(f);
        s
    }

    pub fn trust(&mut self, v: T, t: Ty) {
        if self.o.memory.on {
            self.trust_pointers(v, t);
            self.only_lent(v, t);
        }
        self.trust_values(v, t);
    }
    fn trust_values(&mut self, v: T, t: Ty) {
        if self.guarded && self.o.carries(t) {
            let f = self.o.valid(v, t);
            self.assume(f);
            if let Some(inside) = self.inside_of(f, v, t) {
                self.assume(inside);
            }
        }
    }
    fn inside_of(&mut self, whole: T, v: T, t: Ty) -> Option<T> {
        if self.o.ar.op(whole) != Op::App {
            return None;
        }
        let inside: Vec<T> = self.o.owed(v, t, sym::EMPTY).into_iter().map(|p| p.goal).collect();
        Some(self.o.ar.and(&inside))
    }
    fn trust_once(&mut self, v: T, t: Ty, kept: Vec<(u32, T)>) {
        self.flush();
        let whole = self.o.valid(v, t);
        let inside = self.inside_of(whole, v, t);
        self.o.side.clear();
        let then = inside.map_or(whole, |inside| self.o.ar.and(&[whole, inside]));
        self.tree.once.push(Once { kept, then });
        self.at = self.tree.push(self.at, NodeKind::Once(self.tree.once.len() as u32 - 1));
    }
    pub fn plainly<R>(&mut self, plain: bool, f: impl FnOnce(&mut Self) -> R) -> R {
        let was = std::mem::replace(&mut self.o.memory.plain, plain);
        let r = f(self);
        self.o.memory.plain = was;
        r
    }
    pub fn trust_local(&mut self, l: LocalId) {
        let t = self.fr.local_ty(l);
        if self.guarded && (self.o.memory.on || self.o.carries(t)) {
            let v = self.o.local(&self.fr, l);
            let plain = matches!(self.fr.body.locals[l].kind, LocalKind::Param(Mode::Read) | LocalKind::Borrow);
            self.plainly(plain, |x| x.trust(v, t));
        }
    }
    pub fn owe(&mut self, v: T, t: Ty, at: Span, when: When, path: Symbol) {
        if self.o.memory.on && !self.o.memory.only_asks {
            self.owe_pointers(v, t, at, when);
        }
        self.owe_invariants(v, t, at, when, path);
    }
    fn owe_invariants(&mut self, v: T, t: Ty, at: Span, when: When, path: Symbol) {
        if !self.guarded || !self.o.carries(t) {
            return;
        }
        let whole = self.o.valid(v, t);
        self.flush();
        self.o.lay_a_stone(v, t, self.at);
        self.flush();
        let is_new = self.o.is_put_together(v);
        for p in self.o.owed(v, t, path) {
            let goal = if is_new && self.o.ar.op(whole) != Op::App { p.goal } else { self.o.is_whole_or(whole, v, t, p.goal) };
            self.owes(goal, Why::Valid { at, clause: p.clause, of: p.of, path: p.path, when }, |_| p.from);
        }
        self.trust_values(v, t);
    }
    pub fn owe_local(&mut self, l: LocalId, at: Span, when: When) {
        let t = self.fr.local_ty(l);
        if self.guarded && (self.o.memory.on || self.o.carries(t)) {
            let v = self.o.local(&self.fr, l);
            self.owe(v, t, at, when, self.fr.body.locals[l].name);
        }
    }
    fn write(&mut self, p: &Place, v: T, at: Span) {
        let v = self.o.ranged(&self.fr, v, p);
        self.keep_elements(p, v, at);
        self.o.write(&mut self.fr, p, v);
        if let Some(i) = p.proj.iter().position(|x| matches!(x, Proj::Behind(..)))
            && let Proj::Behind(t, _) = p.proj[i]
        {
            let hidden = self.o.read(&self.fr, &Place { root: p.root, proj: p.proj[..i].to_vec() });
            self.trust(hidden, t);
        }
        if self.o.memory.on && (p.proj.iter().any(|x| matches!(x, Proj::VecSeq(_) | Proj::VecRep(..) | Proj::Sub(..))) || self.may_be_seen(p.root)) {
            self.contents_change();
        }
        self.lies_there_again(p);
        self.unsettles(p);
        self.flush();
        if self.guarded {
            self.keep_views(p, at);
        }
    }
    fn within(&mut self, bare: Ty, step: Proj) -> Option<Ty> {
        Some(match (step, bare.kind()) {
            (Proj::Field { i, .. }, _) => self.o.field_ty(bare, 0, i),
            (Proj::Part { variant, i, .. }, _) => self.o.field_ty(bare, variant, i),
            (Proj::VecSeq(_), TyKind::Adt(_, args)) if !args.is_empty() => Ty::slice(args[0]),
            (Proj::Index(_), TyKind::Slice(x) | TyKind::Array(x, _)) => x,
            (Proj::Sub(..), _) => bare,
            _ => return None,
        })
    }
    fn keep_elements(&mut self, p: &Place, new: T, at: Span) {
        if !self.o.memory.on || self.o.memory.only_asks {
            return;
        }
        let mut t = self.fr.local_ty(p.root);
        let mut here = Place { root: p.root, proj: vec![] };
        for (i, step) in p.proj.iter().enumerate() {
            let bare = self.o.bare(t);
            let Some(x) = self.within(bare, *step) else { return };
            t = x;
            here = here.then(*step);
            if matches!(step, Proj::Index(_)) && self.o.points(t) {
                let old = self.o.read(&self.fr, &here);
                let new = self.o.put(old, &p.proj[i + 1..], new);
                self.keep_pointers(old, new, t, at);
            }
        }
    }
    fn keep_views(&mut self, p: &Place, at: Span) {
        let b = self.fr.body;
        let mut t = self.fr.local_ty(p.root);
        let mut here = Place { root: p.root, proj: vec![] };
        let mut steps = p.proj.iter();
        let mut view = b.locals[p.root].kind == LocalKind::MutBorrow;
        loop {
            if view || matches!(t.kind(), TyKind::MutRef(_)) {
                let v = self.o.read(&self.fr, &here);
                self.owe(v, t, at, When::Lent, b.locals[p.root].name);
            }
            view = false;
            let Some(step) = steps.next() else { return };
            let bare = self.o.bare(t);
            let Some(x) = self.within(bare, *step) else { return };
            t = x;
            here = here.then(*step);
        }
    }

    fn changed_unseen(&mut self, place: ExprId, new: Option<T>) {
        if !self.o.memory.on {
            return self.part_lent(place, new);
        }
        let b = self.fr.body;
        let mut at = place;
        while self.guarded {
            if self.o.carries(self.fr.ty(at)) {
                return self.oblige(Arena::FALSE, Why::Unsupported(b.exprs[place].span, "a value with an `invariant` is changed here through a view the prover cannot follow"));
            }
            at = match b.exprs[at].kind {
                ExprKind::Field(a, _) | ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(_, a) => a,
                _ => return,
            }
        }
    }
    fn is_promised(&self, whole: Ty, i: u32) -> bool {
        fn speaks(b: &Body, e: ExprId, i: u32) -> bool {
            match b.exprs[e].kind {
                ExprKind::Closure(_) => return true,
                ExprKind::Local(l) => return l == b.params[0] || b.params.get(i as usize + 1) == Some(&l),
                ExprKind::Field(x, j) if matches!(b.exprs[x].kind, ExprKind::Local(l) if l == b.params[0]) => return i == j,
                _ => {}
            }
            let mut found = false;
            children(b, e, &mut |x| found = found || speaks(b, x, i));
            found
        }
        let TyKind::Adt(d, _) = self.o.bare(whole).kind() else { return false };
        let sh = self.o.sh;
        sh.p.adts[&d].invariant.and_then(|def| sh.p.contract(def)).is_some_and(|b| b.requires.iter().chain(b.raw_requires.iter().filter(|_| self.o.memory.on)).any(|c| speaks(b, *c, i)))
    }
    fn lent_unseen(&mut self, at: Span) {
        self.oblige(Arena::FALSE, Why::Unsupported(at, "this lends a part of a value with an `invariant`, and the prover cannot follow where that value lies: give the whole value a name first (`let x = mut ..`, `for mut x in ..`) and change the part through that name"));
    }
    fn remember_whole(&mut self, e: ExprId, v: T) {
        let t = self.fr.ty(e);
        if self.guarded && !self.o.memory.on && matches!(t.kind(), TyKind::MutRef(_)) && self.o.carries(t) {
            self.wholes.insert(e, v);
        }
    }
    fn step_of(&mut self, e: ExprId) -> Option<Vec<Proj>> {
        Some(match self.fr.body.exprs[e].kind {
            ExprKind::Field(a, i) => vec![self.o.field_proj(self.fr.ty(a), 0, i)],
            ExprKind::Index(..) => vec![Proj::Index(*self.steps.get(&e)?)],
            ExprKind::Coerce(Coercion::FromGhost | Coercion::ArrayToSlice, _) => vec![],
            ExprKind::Coerce(Coercion::VecToSlice, a) => vec![Proj::VecSeq(self.o.vec_kind(self.fr.ty(a)))],
            _ => return None,
        })
    }
    fn part_lent(&mut self, place: ExprId, new: Option<T>) {
        let b = self.fr.body;
        if !self.guarded || self.o.memory.on && self.leads_to_memory(place) {
            return;
        }
        let at = b.exprs[place].span;
        let (mut e, mut promised, mut way, mut new) = (place, false, Some(vec![]), new);
        while let ExprKind::Field(a, _) | ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(_, a) = b.exprs[e].kind {
            let t = self.fr.ty(a);
            promised = promised || matches!(b.exprs[e].kind, ExprKind::Field(_, i) if self.is_promised(t, i));
            way = way.zip(self.step_of(e)).map(|(way, step)| [step, way].concat());
            if promised && matches!(t.kind(), TyKind::MutRef(_)) {
                let (Some(old), Some(steps), Some(v)) = (self.wholes.get(&a).copied(), way, new) else { return self.lent_unseen(at) };
                let whole = self.o.put(old, &steps, v);
                self.owe(whole, t, at, When::Lent, sym::EMPTY);
                (way, new) = (Some(vec![]), Some(whole));
            }
            e = a;
        }
    }
    fn part_lent_for_good(&mut self, place: ExprId, now: T, by_rows: bool) {
        if self.guarded && !self.o.memory.on {
            let t = self.fr.ty(place);
            let n = self.changed(now, t, if by_rows && self.o.is_vec(t) { Change::Elements } else { self.lent(t) }, sym::EMPTY);
            self.trust(n, t);
            self.part_lent(place, Some(n));
        } else {
            self.part_lent(place, None);
        }
    }
    fn opened(&mut self, pat: PatId, place: Option<&Place>, from: ExprId, now: T) {
        let b = self.fr.body;
        if !self.guarded || !b.lends(pat) {
            return;
        }
        if from.is_some() && place.is_none() {
            self.part_lent_for_good(from, now, matches!(b.pats[pat].kind, PatKind::Seq { .. }));
        }
        if self.lends_a_part(pat, false, place.is_some()) {
            self.lent_unseen(b.pats[pat].span);
        }
    }
    fn lends_a_part(&self, pat: PatId, within: bool, seen: bool) -> bool {
        if pat.is_none() {
            return false;
        }
        let b = self.fr.body;
        let q = b.pats[pat];
        let any = |all: &[PatId], seen: bool| all.iter().any(|p| self.lends_a_part(*p, within, seen));
        match q.kind {
            PatKind::Bind { local, sub } => within && !seen && b.locals[local].kind == LocalKind::MutBorrow || self.lends_a_part(sub, within, seen),
            PatKind::Struct { fields } => {
                let t = self.fr.subst(q.ty);
                b.field_pats[fields].iter().any(|f| self.lends_a_part(f.1, within || self.is_promised(t, f.0), seen))
            }
            PatKind::Variant { fields, .. } => b.field_pats[fields].iter().any(|f| any(&[f.1], seen)),
            PatKind::Tuple(l) | PatKind::Or(l) => any(&b.pat_lists[l], seen),
            PatKind::IterSeq { items, .. } => any(&b.pat_lists[items], false),
            PatKind::ErrorCase { pat, .. } => any(&[pat], false),
            PatKind::Seq { before, rest, after, .. } => any(&b.pat_lists[before], seen) || any(&b.pat_lists[after], seen) || any(&[rest], seen),
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => false,
        }
    }
    fn carried_in(&mut self, e: ExprId) -> bool {
        let mut found = self.o.carries(self.fr.ty(e));
        children(self.fr.body, e, &mut |c| found = found || self.carried_in(c));
        found
    }
    fn aside(&mut self, e: ExprId) {
        let (at, mark, math) = (self.at, self.fr.log.len(), std::mem::replace(&mut self.fr.math, false));
        let r = self.ex(e);
        if !std::mem::take(&mut self.dead) {
            self.owe(r, self.fr.ty(e), self.fr.body.exprs[e].span, When::Passed, sym::EMPTY);
        }
        self.fr.math = math;
        self.undo(mark);
        self.goes_on_at(at);
    }
    fn asks_when_it_runs(&mut self, cond: ExprId) -> bool {
        fn asks(x: &mut Exec, e: ExprId) -> bool {
            let b = x.fr.body;
            let mut found = match b.exprs[e].kind {
                ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, args, .. } => x.o.sh.demands(def) || x.guarded && b.args[args].iter().any(|a| x.o.carries(x.fr.ty(a.value))),
                _ => false,
            };
            children(b, e, &mut |c| found = found || asks(x, c));
            found
        }
        crate::report::checkable(self.o.sh, self.fr.body, cond) && asks(self, cond)
    }
    fn relied_on(&mut self, e: ExprId, live: &[LocalId]) -> Vec<LocalId> {
        fn mentioned(b: &Body, e: ExprId, out: &mut Vec<LocalId>) {
            if let ExprKind::Local(l) = b.exprs[e].kind
                && !out.contains(&l)
            {
                out.push(l);
            }
            children(b, e, &mut |c| mentioned(b, c, out));
        }
        let mut all = vec![];
        mentioned(self.fr.body, e, &mut all);
        all.retain(|l| live.contains(&self.fr.alias.get(l).map_or(*l, |p| p.root)) && self.o.carries(self.fr.local_ty(*l)));
        all
    }
    fn leave_values(&mut self, how: When) {
        let b = self.fr.body;
        let at = self.leaving;
        self.run_deferred(0);
        self.end_of_all();
        let changed: Vec<LocalId> = match self.closures.last() {
            Some((c, _)) => {
                let c = &b.closures[*c];
                let params = c.params.iter().filter(|p| p.mode == Mode::Mut).map(|p| p.local);
                params.chain(c.captures.iter().filter(|x| x.mode == Mode::Mut).map(|x| x.local)).collect()
            }
            None => b.params.iter().copied().filter(|l| b.locals[*l].kind == LocalKind::Param(Mode::Mut)).collect(),
        };
        for l in changed {
            self.giving(true, |x| x.owe_local(l, at, how));
        }
        self.owe_what_was_taken(at, how);
    }
    fn fail_out(&mut self) {
        if !self.guarded {
            return;
        }
        let kept = self.deferred.clone();
        let mark = self.fr.log.len();
        let whose = self.o.memory.whose();
        self.leave_values(When::Failed);
        self.undo(mark);
        self.o.memory.nothing_is_passed();
        self.o.memory.belongs_again(whose);
        self.deferred = kept;
    }
    fn propagate(&mut self, failing: Failing) {
        if !self.guarded {
            return;
        }
        let at = self.leaves_from();
        self.goes_on_at(failing.at);
        let env = std::mem::replace(&mut self.fr.env, failing.env);
        self.sync_memory();
        self.fail_out();
        self.fr.env = env;
        self.sync_memory();
        self.goes_on_at(at);
    }

    fn leaves_by_a_callback(&mut self, e: ExprId) {
        let left = Failing { at: self.leaves_from(), env: self.fr.env.clone() };
        let leaving = std::mem::replace(&mut self.leaving, self.fr.body.exprs[e].span);
        self.propagate(left);
        self.leaving = leaving;
    }

    fn owe_result(&mut self, value: T, ret: Ty) {
        let looks = self.o.memory.plain || matches!(ret.kind(), TyKind::View(_));
        self.plainly(looks, |x| x.giving(!looks, |x| x.owe(value, ret, x.leaving, When::Returned, sym::EMPTY)));
    }
    fn leave(&mut self, value: T) {
        let b = self.fr.body;
        if let Some(&(c, first)) = self.closures.last() {
            let ret = self.fr.subst(b.closures[c].ret);
            if self.guarded {
                self.leave_values(When::Left);
                self.owe_result(value, ret);
            }
            if self.o.memory.on && b.closures[c].kind != FnKind::Once {
                self.gives_again(first, self.leaving, "run of this closure");
            }
            self.dead = true;
            return;
        }
        if self.guarded {
            self.leave_values(When::Left);
            let ret = self.o.sh.p.fns.get(&self.fr.def).map_or(b.exprs[b.value.0].ty, |s| if s.generator.is_some() { Ty::UNIT } else { s.ret });
            let ret = self.fr.subst(ret);
            self.owe_result(value, ret);
        } else {
            self.run_deferred(0);
        }
        self.deferred.clear();
        let (b, span) = (self.fr.body, self.fr.body.exprs[self.fr.body.value.0].span);
        let args: Vec<T> = b.params.iter().map(|l| self.fr.env[l.0 as usize]).collect();
        let old: Vec<T> = b.params.iter().map(|l| self.fr.old[l.0 as usize]).collect();
        for s in self.sources.clone() {
            let mut fr = self.o.frame(&s, &args);
            fr.old = vec![T::NONE; s.body.locals.len()];
            for (l, v) in s.body.params.iter().zip(&old[s.skip..]) {
                fr.old[l.0 as usize] = *v;
            }
            if s.body.result_local.0.is_some() {
                fr.env[s.body.result_local.0.0 as usize] = value;
                if s.def == self.fr.def {
                    self.fr.env[b.result_local.0.0 as usize] = value;
                }
            }
            let (from, mut before) = (Rc::new(fr.clone()), vec![]);
            for c in &s.body.ensures {
                let v = if s.def == self.fr.def { self.state_in(&mut fr, *c, &before) } else { self.o.eval(&mut fr, *c) };
                before.push(v);
                self.oblige_clause(v, Why::Ensures { at: span, clause: s.body.exprs[*c].span, promised: s.def }, &from, *c, Named::Alike);
            }
        }
        self.owes_what_is_stated(&args, value, self.leaving);
        if b.result_local.0.is_some() {
            self.fr.env[b.result_local.0.0 as usize] = T::NONE;
        }
        self.dead = true;
    }
    fn exit_function(&mut self, value: T) {
        let kept = self.deferred.clone();
        let mark = self.fr.log.len();
        self.leave(value);
        self.undo(mark);
        self.deferred = kept;
    }

    fn is_a_place(&self, e: ExprId) -> bool {
        match self.fr.body.exprs[e].kind {
            ExprKind::Local(_) => true,
            ExprKind::Field(a, _) | ExprKind::Index(a, _) | ExprKind::Slice { base: a, .. } | ExprKind::Coerce(Coercion::FromGhost | Coercion::ArrayToSlice | Coercion::VecToSlice | Coercion::Behind | Coercion::StringToStr, a) => self.is_a_place(a),
            _ => false,
        }
    }
    fn place(&mut self, e: ExprId) -> Option<Place> {
        if !self.is_a_place(e) {
            return None;
        }
        let b = self.fr.body;
        match b.exprs[e].kind {
            ExprKind::Local(l) => Some(match self.fr.alias.get(&l) {
                Some(p) => p.clone(),
                None => Place { root: l, proj: vec![] },
            }),
            ExprKind::Field(a, i) => {
                let p = self.place(a)?;
                let t = self.fr.ty(a);
                Some(p.then(self.o.field_proj(t, 0, i)))
            }
            ExprKind::Index(a, _) => {
                let ops = self.operands(e, true)?;
                let (s, i) = (ops[0].value, ops[1].value);
                self.bounds(e, s, self.fr.ty(a), i);
                Some(ops[0].place.clone()?.then(Proj::Index(i)))
            }
            ExprKind::Slice { base, lo, hi, inclusive } => {
                let ops = self.operands(e, true)?;
                let (_, lo, hi, n) = self.range(e, &ops, base, lo, hi, inclusive);
                let p = ops[0].place.clone()?;
                Some(if self.o.ar.as_int(lo) == Some(0) && hi == n { p } else { p.then(Proj::Sub(lo, hi)) })
            }
            ExprKind::Coerce(Coercion::FromGhost, a) => self.place(a),
            ExprKind::Coerce(Coercion::ArrayToSlice, a) => {
                let p = self.place(a)?;
                let v = self.o.read(&self.fr, &p);
                self.o.array_len(v, self.fr.ty(a));
                self.flush();
                Some(p)
            }
            ExprKind::Coerce(Coercion::VecToSlice, a) => {
                let p = self.place(a)?;
                Some(p.then(Proj::VecSeq(self.o.vec_kind(self.fr.ty(a)))))
            }
            ExprKind::Coerce(Coercion::Behind, a) => {
                let p = self.place(a)?;
                let t = self.o.bare(self.fr.ty(a));
                let to = self.o.bare(self.fr.ty(e));
                if self.guarded && (self.o.memory.on || self.o.carries(t)) {
                    let v = self.o.read(&self.fr, &p);
                    self.owe(v, t, self.fr.body.exprs[a].span, When::Passed, sym::EMPTY);
                }
                Some(if dream_sema::any::widens(t, to) { p } else { p.then(Proj::Behind(t, to)) })
            }
            ExprKind::Coerce(Coercion::StringToStr, a) => Some(self.place(a)?.then(Proj::Field { i: 0, k: K::VAL }).then(Proj::VecSeq(K::STR))),
            _ => None,
        }
    }
    pub fn bounds_of(&mut self, e: ExprId, n: T, i: T) {
        self.check(e, fact::IN_BOUNDS, |o| {
            let z = o.ar.int(0);
            let ok = [o.ar.le(z, i), o.ar.lt(i, n)];
            let ok = o.ar.and(&ok);
            o.need(Need::InBounds, ok);
            JUNK
        });
    }
    fn bounds(&mut self, e: ExprId, s: T, t: Ty, i: T) {
        self.check(e, fact::IN_BOUNDS, |o| {
            let n = o.length(s, t, true);
            let z = o.ar.int(0);
            let ok = [o.ar.le(z, i), o.ar.lt(i, n)];
            let ok = o.ar.and(&ok);
            o.need(Need::InBounds, ok);
            JUNK
        });
    }
    fn range(&mut self, e: ExprId, ops: &[Operand], base: ExprId, lo: ExprId, hi: ExprId, inclusive: bool) -> (T, T, T, T) {
        let v = ops[0].value;
        self.o.array_len(v, self.fr.ty(base));
        let l = if lo.is_some() { ops[1].value } else { self.o.ar.int(0) };
        let h = hi.is_some().then(|| ops[2].value);
        let t = self.fr.ty(base);
        let n = self.o.length(v, t, true);
        let h = match h {
            Some(h) if inclusive => self.o.ar.add_k(h, 1),
            Some(h) => h,
            None => n,
        };
        self.check(e, fact::IN_BOUNDS, |o| {
            o.range_need(l, h, n);
            JUNK
        });
        let s = self.o.seq_of(v, t);
        if self.o.is_written_in_parts(s) {
            let part = self.o.ar.sub_seq(s, l, h);
            let (made, plain) = (self.o.ar.seq_len(part), self.o.ar.sub(h, l));
            let f = self.o.ar.eq(made, plain);
            self.assume(f);
        }
        if self.o.bare(t) == Ty::STR {
            self.check(e, fact::BETWEEN_CHARS, |o| {
                for at in [l, h] {
                    let whole = o.between_chars(v, at, n);
                    o.need(Need::BetweenChars, whole);
                }
                JUNK
            });
        }
        (v, l, h, n)
    }
    pub fn ex(&mut self, e: ExprId) -> T {
        let v = self.carry_out(e);
        if self.o.memory.on && crate::shared::makes_room(self.fr.body, e) {
            self.contents_change();
        }
        v
    }
    fn carry_out(&mut self, e: ExprId) -> T {
        if self.reasons && !matches!(self.fr.body.exprs[e].kind, ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. }) {
            if let ExprKind::Call { callee: Callee::Fn { def, .. } | Callee::Trait { method: def, .. }, .. } = self.fr.body.exprs[e].kind
                && self.o.sh.p.fns.get(&def).is_some_and(|f| f.flavor == FnFlavor::Ghost && f.ret == Ty::UNIT)
            {
                self.lemma(e);
                return self.o.unit();
            }
            return self.known(e);
        }
        let b = self.fr.body;
        let x = b.exprs[e];
        let ty = self.fr.subst(x.ty);
        match x.kind {
            ExprKind::Local(l) => {
                self.runs_closure(e);
                self.o.local(&self.fr, l)
            }
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Wide(_) | ExprKind::Float(_) | ExprKind::Const(..) | ExprKind::ConstParam(_) | ExprKind::FnItem(..) => {
                if let ExprKind::FnItem(def, args) = x.kind {
                    if self.o.memory.on {
                        self.asks_by_address(def, args, model_of(ty), x.span);
                    }
                    self.any_call(def, args, x.span, model_of(ty));
                }
                let v = self.o.eval(&mut self.fr, e);
                self.flush();
                if matches!(x.kind, ExprKind::Const(..)) {
                    self.trust(v, ty);
                }
                v
            }
            ExprKind::Comptime(_) | ExprKind::Quant { .. } | ExprKind::Old(_) => {
                if let ExprKind::Comptime(inside) = x.kind
                    && self.guarded
                    && self.carried_in(inside)
                {
                    self.aside(inside);
                }
                self.fr.math = true;
                let v = self.o.eval(&mut self.fr, e);
                self.flush();
                if matches!(x.kind, ExprKind::Comptime(_)) {
                    self.trust(v, ty);
                }
                v
            }
            ExprKind::Error => self.o.fresh(ty, sym::EMPTY),
            ExprKind::Unary(op, ov, a) => {
                let v = ev!(self, a);
                let traps = op == UnOp::Neg && ov == Overflow::Trap && self.o.bare(ty).is_int();
                self.check(e, if traps { fact::NO_OVERFLOW } else { 0 }, |o| o.unary(op, ov, v, ty, false))
            }
            ExprKind::Binary(op, ov, p, q) => {
                let Some([u, v]) = self.pair(e) else { return JUNK };
                let operand = self.fr.ty(p);
                self.owe(u, operand, x.span, When::Passed, sym::EMPTY);
                self.owe(v, self.fr.ty(q), x.span, When::Passed, sym::EMPTY);
                self.operate(e, op, ov, u, v, operand, ty)
            }
            ExprKind::Logic(op, p, q) => {
                let u = ev!(self, p);
                self.flush();
                let (base, mark) = (self.at, self.fr.log.len());
                let given = if op == LogicOp::Or { self.o.ar.not(u) } else { u };
                self.assume(given);
                let start = self.at;
                let v = self.ex(q);
                self.flush();
                let r = match op {
                    LogicOp::And => self.o.ar.and(&[u, v]),
                    LogicOp::Or => self.o.ar.or(&[u, v]),
                    LogicOp::Implies => self.o.ar.implies(u, v),
                };
                if !self.dead && self.at == start {
                    self.goes_on_at(base);
                    if !self.fr.log[mark..].iter().any(|x| x.1.is_some()) {
                        return r;
                    }
                }
                let dead = std::mem::take(&mut self.dead);
                let (end, delta) = (self.leaves_from(), self.undo(mark));
                let other = self.o.ar.not(given);
                self.goes_on_at(base);
                self.assume(other);
                let mut exits = vec![];
                if !dead {
                    exits.push(Exit { cond: given, at: end, delta, value: v, plain: end == start || end == base });
                }
                let skipped = Arena::boolean(op != LogicOp::And);
                exits.push(Exit { cond: other, at: self.leaves_from(), delta: vec![], value: skipped, plain: true });
                let m = self.merge(base, exits);
                if dead { m } else { r }
            }
            ExprKind::Cast(a) => {
                let v = ev!(self, a);
                let from = self.fr.ty(a);
                let r = self.o.cast(v, from, ty);
                if let (TyKind::Int(_), TyKind::Int(i)) = (self.o.bare(from).kind(), self.o.bare(ty).kind()) {
                    self.expected.push((e, fact::CAST_EXACT));
                    if r != v {
                        let ok = self.o.in_range(i, v);
                        self.obligations.push(Obligation { node: self.at, goal: ok, why: Why::Exact(e), scene: u32::MAX, runs_with: ExprId::NONE });
                    }
                }
                self.flush();
                r
            }
            ExprKind::Coerce(Coercion::ToGhost, a) => self.known(a),
            ExprKind::Coerce(Coercion::NeverToAny, a) => {
                self.ex(a);
                self.dead = true;
                JUNK
            }
            ExprKind::Coerce(Coercion::ToMut, a) => {
                let place = self.place(a);
                if self.dead {
                    return JUNK;
                }
                let t = self.fr.ty(a);
                match place {
                    Some(p) => {
                        let now = self.o.read(&self.fr, &p);
                        let n = self.changed(now, t, self.lent(t), sym::EMPTY);
                        self.trust(n, t);
                        self.write(&p, n, x.span);
                    }
                    None => {
                        let v = ev!(self, a);
                        if self.o.memory.on { self.changed_unseen(a, None) } else { self.part_lent_for_good(a, v, false) }
                        self.written_at_a_place(a, None, x.span);
                    }
                }
                let r = self.o.fresh(ty, sym::EMPTY);
                self.flush();
                self.trust(r, ty);
                r
            }
            ExprKind::Coerce(Coercion::Through, a) => {
                ev!(self, a);
                let r = self.o.fresh(ty, sym::EMPTY);
                self.flush();
                self.trust(r, ty);
                r
            }
            ExprKind::Coerce(c, a) => {
                let v = ev!(self, a);
                if matches!(c, Coercion::Behind | Coercion::Boxed) {
                    self.owe(v, self.fr.ty(a), b.exprs[a].span, When::Passed, sym::EMPTY);
                }
                let r = self.o.coerce(c, v, self.fr.ty(a), ty);
                self.flush();
                r
            }
            ExprKind::Is(a, mode, p) => {
                let counts = b.steps(p);
                let place = if counts || mode == Mode::Mut { self.place(a) } else { None };
                if self.dead {
                    return JUNK;
                }
                let v = match &place {
                    Some(p) => self.o.read(&self.fr, p),
                    None => ev!(self, a),
                };
                let from = if mode == Mode::Mut { a } else { ExprId::NONE };
                self.opened(p, if counts { None } else { place.as_ref() }, from, v);
                let c = self.o.pattern(&mut self.fr, p, v, if counts { None } else { place.as_ref() });
                if counts && let Some(pl) = place {
                    self.stepped(&pl, v, self.fr.ty(a), x.span);
                }
                self.flush();
                c
            }
            ExprKind::Field(a, i) => {
                self.looks_at_a_field(e);
                let v = ev!(self, a);
                self.remember_whole(a, v);
                let p = self.o.field_proj(self.fr.ty(a), 0, i);
                let r = self.o.get(v, p);
                self.o.array_len(r, ty);
                self.flush();
                r
            }
            ExprKind::Len(a) => {
                let v = ev!(self, a);
                self.o.length(v, self.fr.ty(a), true)
            }
            ExprKind::Index(a, _) => {
                let Some([v, i]) = self.pair(e) else { return JUNK };
                let t = self.fr.ty(a);
                self.steps.insert(e, i);
                self.bounds(e, v, t, i);
                let r = if self.fr.knows_elements(a) { self.o.ar.sel_valid(v, i) } else { self.o.element(v, i) };
                if self.o.memory.on {
                    self.plainly(true, |x| {
                        x.trust_pointers(r, ty);
                        x.only_lent(r, ty);
                    });
                }
                r
            }
            ExprKind::Slice { base, lo, hi, inclusive } => {
                let Some(ops) = self.operands(e, false) else { return JUNK };
                let (v, l, h, n) = self.range(e, &ops, base, lo, hi, inclusive);
                self.o.slice(v, l, h, n)
            }
            ExprKind::Adt { variant, fields, base } => {
                let Some(ops) = self.operands(e, false) else { return JUNK };
                let base = base.is_some().then(|| ops.last().unwrap().value);
                let mut vals = vec![];
                for (f, op) in b.field_inits[fields].iter().zip(ops) {
                    let Some(p) = op.place else {
                        vals.push((f.field, op.value));
                        continue;
                    };
                    let (v, t) = (self.o.read(&self.fr, &p), self.fr.ty(f.value));
                    vals.push((f.field, v));
                    self.owe(v, t, x.span, When::Passed, sym::EMPTY);
                    let n = self.changed(v, t, self.lent(t), sym::EMPTY);
                    self.write(&p, n, x.span);
                    self.trust(n, t);
                }
                let r = self.o.build(ty, variant, &vals, base);
                self.flush();
                if self.guarded {
                    let mut own = vec![];
                    self.o.own_parts(r, self.o.bare(ty), sym::EMPTY, &mut own);
                    if self.o.memory.on {
                        self.owe_pointers(r, ty, x.span, When::Built);
                    }
                    for p in &own {
                        self.owes(p.goal, Why::Valid { at: x.span, clause: p.clause, of: p.of, path: p.path, when: When::Built }, |_| p.from.clone());
                    }
                    own.iter().for_each(|p| self.assume(p.goal));
                }
                r
            }
            ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::VecLit(_) => {
                let Some(v) = self.values(e) else { return JUNK };
                if let ExprKind::Array(l) | ExprKind::VecLit(l) = x.kind {
                    for (v, e) in v.iter().zip(&b.expr_lists[l]) {
                        self.stored_away(*v, self.fr.ty(*e), x.span);
                    }
                }
                if matches!(x.kind, ExprKind::Tuple(_)) {
                    return self.o.ar.mk(0, 1, &v);
                }
                let r = self.o.sequence(&v, ty);
                if self.o.memory.on && matches!(x.kind, ExprKind::VecLit(_)) {
                    self.trust_pointers(r, ty);
                }
                r
            }
            ExprKind::Repeat(a, n) => {
                let v = ev!(self, a);
                let n = self.o.const_ty(self.fr.subst(n));
                let r = self.o.repeat(v, n, ty);
                self.flush();
                r
            }
            ExprKind::VecRepeat(a, _) => {
                let Some([v, n]) = self.pair(e) else { return JUNK };
                self.owe(v, self.fr.ty(a), x.span, When::Passed, sym::EMPTY);
                let r = self.o.repeat(v, n, ty);
                self.flush();
                if self.o.memory.on {
                    self.trust_pointers(r, ty);
                }
                r
            }
            ExprKind::Range { .. } => {
                let Some(v) = self.values(e) else { return JUNK };
                self.o.ar.mk(0, 1, &v)
            }
            ExprKind::Interp { parts, .. } => {
                let Some(ops) = self.operands(e, false) else { return JUNK };
                for (p, op) in b.interp[parts].iter().zip(ops) {
                    if let InterpPart::Expr { value, .. } = p {
                        self.owe(op.value, self.fr.ty(*value), b.exprs[*value].span, When::Passed, sym::EMPTY);
                    }
                }
                let r = self.o.fresh(ty, sym::EMPTY);
                if self.o.memory.on && ty != Ty::STR {
                    self.trust_pointers(r, ty);
                }
                r
            }
            ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } if let Some(v) = self.runs_here(e, def, targs, args) => v,
            ExprKind::Call { callee, args, fails, .. } => self.call(e, callee, &b.args[args], fails, ty),
            ExprKind::Intrinsic { op, targs, args } => {
                if self.o.memory.on
                    && op.is_address()
                    && let Some(p) = self.address_in_memory(b.expr_lists[args][0])
                {
                    return if self.dead { JUNK } else { p };
                }
                let Some(v) = self.values(e) else { return JUNK };
                if self.o.memory.on
                    && let Some(r) = self.raw_operation(op, targs, &v, ty, &b.expr_lists[args], x.span, e)
                {
                    return r;
                }
                self.intrinsic(op, targs, &v, ty)
            }
            ExprKind::Block { stmts, tail } => {
                let depth = self.deferred.len();
                for s in &b.stmts[stmts] {
                    self.stmt(s);
                    if self.dead {
                        self.deferred.truncate(depth);
                        return JUNK;
                    }
                    self.freed_after(s);
                }
                let v = if tail.is_some() { self.ex(tail) } else { self.o.unit() };
                if !self.dead {
                    self.run_deferred(depth);
                    self.end_of_what_is_bound(e);
                }
                self.deferred.truncate(depth);
                v
            }
            ExprKind::If { cond, then, els } => {
                let c = ev!(self, cond);
                self.flush();
                let base = self.at;
                let mut exits = vec![];
                self.branch(base, c, &mut exits, |s| {
                    s.unreachable(then);
                    s.ex(then)
                });
                let n = self.o.ar.not(c);
                self.branch(base, n, &mut exits, |s| {
                    if els.is_some() {
                        s.unreachable(els);
                        s.ex(els)
                    } else {
                        s.o.unit()
                    }
                });
                self.merge(base, exits)
            }
            ExprKind::Match { scrut, mode, arms } => {
                let place = if mode == Mode::Mut { self.place(scrut) } else { None };
                if self.dead {
                    return JUNK;
                }
                let v = match &place {
                    Some(p) => self.o.read(&self.fr, p),
                    None => ev!(self, scrut),
                };
                let (v, place) = match place {
                    Some(p) if b.arms[arms].iter().any(|a| b.steps(a.pat)) => (self.stepped(&p, v, self.fr.ty(scrut), x.span), None),
                    place => (v, place),
                };
                if mode == Mode::Mut && place.is_none() && b.arms[arms].iter().any(|a| b.lends(a.pat)) {
                    let by_rows = b.arms[arms].iter().all(|a| !b.lends(a.pat) || matches!(b.pats[a.pat].kind, PatKind::Seq { .. }));
                    self.part_lent_for_good(scrut, v, by_rows);
                }
                self.flush();
                let base = self.at;
                let mut exits = vec![];
                self.arms(base, &b.arms[arms], v, place.as_ref(), true, &mut exits);
                self.merge(base, exits)
            }
            ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } => self.looped(e),
            ExprKind::Break { id, value } => {
                let v = if value.is_some() { ev!(self, value) } else { self.o.unit() };
                self.flush();
                let i = self.targets.iter().rposition(|t| t.id == id).unwrap();
                self.run_deferred(self.targets[i].deferred);
                self.end_of_what_is_bound(self.targets[i].body);
                let cells = self.targets[i].cells.clone();
                let exit = self.exit(&cells, v);
                self.targets[i].exits.push(exit);
                self.dead = true;
                JUNK
            }
            ExprKind::Continue { id } => {
                let i = self.targets.iter().rposition(|t| t.id == id).unwrap();
                self.run_deferred(self.targets[i].deferred);
                self.end_of_what_is_bound(self.targets[i].body);
                self.back_edge(i);
                self.dead = true;
                JUNK
            }
            ExprKind::Return(v) => {
                let r = if v.is_some() { ev!(self, v) } else { self.o.unit() };
                self.leaving = x.span;
                self.exit_function(r);
                JUNK
            }
            ExprKind::Fail { value, .. } => {
                let v = ev!(self, value);
                self.owe(v, self.fr.ty(value), x.span, When::Failed, sym::EMPTY);
                self.leaving = x.span;
                self.fail_out();
                self.dead = true;
                JUNK
            }
            ExprKind::Yield(v) => {
                let r = ev!(self, v);
                if self.guarded {
                    self.owe(r, self.fr.ty(v), x.span, When::Yielded, sym::EMPTY);
                    for l in b.params.iter().filter(|l| b.locals[**l].kind == LocalKind::Param(Mode::Mut)) {
                        self.owe_local(*l, x.span, When::Yielded);
                    }
                    let relied: Vec<LocalId> = self.deferred.iter().flat_map(|d| &d.relies_on).copied().collect();
                    for l in relied {
                        self.owe_local(l, x.span, When::Deferred);
                    }
                }
                if self.o.sh.p.handler_that_waits(self.fr.def).is_some() {
                    let from = self.values_of(&[(b.params[0], Change::Whole)]);
                    self.havoc(b.params[0], Change::Whole, &from);
                    self.trust_local(b.params[0]);
                }
                self.o.unit()
            }
            ExprKind::Propagate { call, .. } => {
                let v = self.ex(call);
                if let Some(failing) = self.fail_at.take() {
                    self.leaving = x.span;
                    self.propagate(failing);
                }
                v
            }
            ExprKind::PropagateOption(a) => {
                let v = ev!(self, a);
                self.flush();
                let t = self.fr.ty(a);
                let base = self.at;
                let (k, one) = (self.o.ar.tag(v, 2), self.o.ar.int(1));
                let some = self.o.ar.eq(k, one);
                let none = self.o.ar.not(some);
                self.assume(none);
                let r = self.o.ar.mk(0, 2, &[]);
                self.leaving = x.span;
                self.exit_function(r);
                self.dead = false;
                self.goes_on_at(base);
                self.assume(some);
                let p = self.o.field_proj(t, 1, 0);
                self.o.get(v, p)
            }
            ExprKind::PropagateResult { value, .. } => {
                let v = ev!(self, value);
                let (k, zero) = (self.o.ar.tag(v, 2), self.o.ar.int(0));
                let ok = self.o.ar.eq(k, zero);
                if self.guarded {
                    let (at, t) = (self.at, self.fr.ty(value));
                    let failed = self.o.ar.not(ok);
                    self.assume(failed);
                    let p = self.o.field_proj(t, 1, 0);
                    let err = self.o.get(v, p);
                    self.owe(err, self.o.field_ty(t, 1, 0), x.span, When::Failed, sym::EMPTY);
                    self.leaving = x.span;
                    self.fail_out();
                    self.goes_on_at(at);
                }
                self.assume(ok);
                let p = self.o.field_proj(self.fr.ty(value), 0, 0);
                self.o.get(v, p)
            }
            ExprKind::ToResult(a) => {
                let base = self.at;
                let v = self.ex(a);
                let failed = self.fail_at.take().map_or(base, |f| f.at);
                let dead = std::mem::take(&mut self.dead);
                self.flush();
                let et = self.o.field_ty(ty, 1, 0);
                let why = self.o.fresh(et, sym::EMPTY);
                let err = self.o.ar.mk(1, 2, &[why]);
                let ran = self.at;
                self.goes_on_at(failed);
                self.trust(why, et);
                let failed = self.at;
                self.goes_on_at(ran);
                if dead {
                    self.goes_on_at(failed);
                    return err;
                }
                let ok = self.o.ar.mk(0, 2, &[v]);
                let sel = self.o.ar.sym(K::BOOL, sym::EMPTY);
                self.at = self.tree.push(failed, NodeKind::Join { cond: sel, a: self.at, b: failed });
                self.o.choose(sel, ok, err)
            }
            ExprKind::Catch { value, .. } | ExprKind::ElseFail { value, .. } => {
                let base = self.at;
                let v = self.ex(value);
                self.flush();
                let failed = self.fail_at.take().map_or(base, |f| f.at);
                let sel = self.o.ar.sym(K::BOOL, sym::EMPTY);
                let mut exits = vec![];
                if !std::mem::take(&mut self.dead) {
                    exits.push(Exit { cond: sel, at: self.leaves_from(), delta: vec![], value: v, plain: false });
                }
                let n = self.o.ar.not(sel);
                self.branch(failed, n, &mut exits, |s| match x.kind {
                    ExprKind::Catch { arms, .. } => {
                        let err = s.o.ar.sym(K::VAL, sym::EMPTY);
                        if let Some(a) = b.arms[arms].first() {
                            s.trust(err, s.fr.subst(b.pats[a.pat].ty));
                        }
                        let (at, mut inner) = (s.at, vec![]);
                        s.arms(at, &b.arms[arms], err, None, true, &mut inner);
                        s.merge(at, inner)
                    }
                    ExprKind::ElseFail { block, .. } => s.ex(block),
                    _ => unreachable!(),
                });
                self.merge(failed, exits)
            }
            ExprKind::CatchResult { value, .. } | ExprKind::ElseResult { value, .. } | ExprKind::ElseOption { value, .. } => {
                let v = ev!(self, value);
                self.flush();
                let t = self.fr.ty(value);
                let good = if matches!(x.kind, ExprKind::ElseOption { .. }) { 1 } else { 0 };
                let base = self.at;
                let (k, g) = (self.o.ar.tag(v, 2), self.o.ar.int(good as i128));
                let ok = self.o.ar.eq(k, g);
                let mut exits = vec![];
                self.branch(base, ok, &mut exits, |s| {
                    let p = s.o.field_proj(t, good, 0);
                    s.o.get(v, p)
                });
                let bad = self.o.ar.not(ok);
                self.branch(base, bad, &mut exits, |s| match x.kind {
                    ExprKind::CatchResult { arms, .. } => {
                        let p = s.o.field_proj(t, 1, 0);
                        let err = s.o.get(v, p);
                        let (at, mut inner) = (s.at, vec![]);
                        s.arms(at, &b.arms[arms], err, None, true, &mut inner);
                        s.merge(at, inner)
                    }
                    ExprKind::ElseResult { block, .. } | ExprKind::ElseOption { block, .. } => s.ex(block),
                    _ => unreachable!(),
                });
                self.merge(base, exits)
            }
            ExprKind::Closure(c) => self.closure(c),
            ExprKind::Assign { place, .. } => {
                self.changes_at_once(place);
                let Some(ops) = self.operands(e, false) else { return JUNK };
                match &ops[0].place {
                    Some(p) => {
                        self.write(p, ops[1].value, x.span);
                        if matches!(b.exprs[place].kind, ExprKind::Index(..)) {
                            self.stored_away(ops[1].value, self.fr.ty(place), x.span);
                        }
                    }
                    None => {
                        self.changed_unseen(place, Some(ops[1].value));
                        if !self.o.memory.on {
                            self.owe(ops[1].value, self.fr.ty(place), x.span, When::Passed, sym::EMPTY);
                        }
                        self.written_at_a_place(place, Some(ops[1].value), x.span);
                    }
                }
                self.flush();
                self.o.unit()
            }
            ExprKind::AssignOp { op, ov, place, .. } => {
                let t = self.fr.ty(place);
                self.changes_at_once(place);
                let Some(ops) = self.operands(e, false) else { return JUNK };
                let (p, by) = (&ops[0].place, ops[1].value);
                let old = match p {
                    Some(p) => self.o.read(&self.fr, p),
                    None => ops[0].value,
                };
                let v = self.operate(e, op, ov, old, by, t, t);
                if self.dead {
                    return JUNK;
                }
                match p {
                    Some(p) => self.write(p, v, x.span),
                    None => {
                        self.changed_unseen(place, Some(v));
                        self.written_at_a_place(place, Some(v), x.span);
                    }
                }
                self.flush();
                self.o.unit()
            }
        }
    }
    fn operands(&mut self, e: ExprId, lend: bool) -> Option<Vec<Operand>> {
        let b = self.fr.body;
        let mut out: Vec<Operand> = vec![];
        let empty = || Operand { value: JUNK, place: None };
        order::turns(b, e, &mut |k, turn, x| {
            if self.dead {
                return;
            }
            let holds_ref = matches!(b.exprs[e].kind, ExprKind::Call { .. }) && self.fr.ty(x).any(&mut |t| matches!(t.kind(), TyKind::MutRef(_)));
            let place = if turn == Turn::Place || holds_ref || lend && turn == Turn::Elements { self.place(x) } else { None };
            if self.dead {
                return;
            }
            let value = match &place {
                Some(p) if turn == Turn::Elements => self.o.read(&self.fr, p),
                Some(_) => JUNK,
                None => self.ex(x),
            };
            if k == order::CALLEE {
                return;
            }
            if turn == Turn::Place && place.is_none() && !matches!(b.exprs[e].kind, ExprKind::Assign { .. } | ExprKind::AssignOp { .. } | ExprKind::Call { .. }) {
                self.part_lent_for_good(x, value, false);
            }
            if out.len() <= k {
                out.resize_with(k + 1, empty);
            }
            out[k] = Operand { value, place };
        });
        (!self.dead).then_some(out)
    }
    fn values(&mut self, e: ExprId) -> Option<Vec<T>> {
        Some(self.operands(e, false)?.into_iter().map(|o| o.value).collect())
    }
    fn pair(&mut self, e: ExprId) -> Option<[T; 2]> {
        let ops = self.operands(e, false)?;
        Some([ops[0].value, ops[1].value])
    }
    #[allow(clippy::too_many_arguments)]
    fn operate(&mut self, e: ExprId, op: BinOp, ov: Overflow, u: T, v: T, operand: Ty, ty: Ty) -> T {
        let int = if let TyKind::Int(i) = self.o.bare(operand).kind() { Some(i) } else { None };
        let bits = match (op, int) {
            (_, None) => 0,
            (BinOp::Add | BinOp::Sub | BinOp::Mul, _) if ov == Overflow::Trap => fact::NO_OVERFLOW,
            (BinOp::Div | BinOp::Rem, Some(i)) => fact::NONZERO | if i.signed() { fact::NO_OVERFLOW } else { 0 },
            (BinOp::Shl | BinOp::Shr, _) if ov != Overflow::Wrap => fact::SHIFT_OK,
            _ => 0,
        };
        if bits == 0 {
            let r = self.o.binary(op, ov, u, v, operand, ty, false);
            self.flush();
            return r;
        }
        self.check(e, bits, |o| o.binary(op, ov, u, v, operand, ty, false))
    }
    fn arms(&mut self, base: u32, arms: &[Arm], v: T, place: Option<&Place>, exhaustive: bool, exits: &mut Vec<Exit>) {
        let mut at = base;
        let mut stale = vec![];
        for a in arms {
            self.opened(a.pat, place, ExprId::NONE, v);
        }
        for (a, way) in crate::spec::ways(self.fr.body, arms) {
            let last = exhaustive && a.guard.is_none() && std::ptr::eq(a, arms.last().unwrap());
            let mark = self.fr.log.len();
            self.goes_on_at(at);
            let from = self.values_of(&stale);
            for &(l, c) in &stale {
                self.havoc(l, c, &from);
            }
            let v = match place {
                Some(p) if !stale.is_empty() => self.o.read(&self.fr, p),
                _ => v,
            };
            let again = way == crate::spec::Way::Unknown;
            let c = self.o.way(&mut self.fr, a.pat, v, place, way);
            self.assume(c);
            let mut cond = c;
            let start = self.at;
            if a.guard.is_some() {
                let mut changed = Changes::within(self.fr.body, a.guard);
                self.adds_what_is_stirred(a.guard, &mut changed);
                for (l, c) in changed {
                    match self.fr.alias.get(&l) {
                        Some(p) => stale.push((p.root, Change::Whole)),
                        None if self.fr.env[l.0 as usize].is_some() => stale.push((l, c)),
                        None => {}
                    }
                }
                if again {
                    let from = self.values_of(&stale);
                    stale.iter().for_each(|&(l, c)| self.havoc(l, c, &from));
                }
                let g = self.ex(a.guard);
                cond = self.o.ar.and(&[c, g]);
                self.assume(g);
            }
            if !self.dead {
                self.unreachable(a.body);
            }
            let from = self.at;
            let value = if self.dead { JUNK } else { self.ex(a.body) };
            self.flush();
            let delta = self.undo(mark);
            if !std::mem::take(&mut self.dead) {
                exits.push(Exit { cond, at: self.leaves_from(), delta, value, plain: self.at == from && (a.guard.is_none() || from == start) });
            }
            if !last {
                self.goes_on_at(at);
                let n = self.o.ar.not(cond);
                self.assume(n);
                at = self.at;
            }
        }
        self.goes_on_at(base);
    }

    pub fn stmt(&mut self, s: &Stmt) {
        let b = self.fr.body;
        match s.kind {
            StmtKind::Let { pat, init, els, .. } => {
                if init.is_none() {
                    pat_nodes(b, pat, &mut |q| {
                        if let PatKind::Bind { local, .. } = b.pats[q].kind {
                            let v = self.o.fresh(self.fr.local_ty(local), b.locals[local].name);
                            self.fr.set(local, v);
                        }
                    });
                    self.begins(pat);
                    return self.flush();
                }
                let place = if b.lends(pat) { self.place(init) } else { None };
                let v = match &place {
                    Some(p) => self.o.read(&self.fr, p),
                    None => self.ex(init),
                };
                if self.dead {
                    return;
                }
                self.opened(pat, place.as_ref(), init, v);
                let c = self.o.pattern(&mut self.fr, pat, v, place.as_ref());
                self.begins(pat);
                self.flush();
                if els.is_some() {
                    let base = self.at;
                    let n = self.o.ar.not(c);
                    self.branch(base, n, &mut vec![], |s| {
                        s.unreachable(els);
                        s.ex(els)
                    });
                }
                self.assume(c);
            }
            StmtKind::Ghost(e) => self.ghostly(e),
            StmtKind::Expr(e) => {
                self.ex(e);
            }
            StmtKind::Provide { service, handler, value } => {
                if !self.is_handled(service, self.fr.ty(value)) {
                    self.oblige(Arena::FALSE, Why::Handled { at: b.exprs[value].span, service, by: self.fr.ty(value) });
                }
                let place = self.place(value);
                let v = match &place {
                    Some(p) => self.o.read(&self.fr, p),
                    None => self.ex(value),
                };
                if self.dead {
                    return;
                }
                let t = self.fr.ty(value);
                self.owe(v, t, b.exprs[value].span, When::Passed, sym::EMPTY);
                self.fr.set(handler, v);
                if let Some(p) = place.filter(|_| self.o.memory.on) {
                    let n = self.o.fresh(t, sym::EMPTY);
                    self.o.takes_over(n, t, &[v]);
                    self.write(&p, n, b.exprs[value].span);
                    self.trust(n, t);
                }
                self.flush();
            }
            StmtKind::Defer(e) if self.o.memory.on => self.deferred.push(Deferred { does: e, changes: vec![], relies_on: vec![], at: s.span }),
            StmtKind::Defer(e) => {
                let mut changed = Changes::within(b, e);
                self.adds_what_is_stirred(e, &mut changed);
                let (base, mark) = (self.at, self.fr.log.len());
                let live: Vec<LocalId> = (0..b.locals.len()).filter(|i| self.fr.env[*i].is_some() && b.locals.raw[*i].may_change()).map(|i| LocalId(i as u32)).collect();
                let relies_on: Vec<LocalId> = if self.guarded { self.relied_on(e, &live) } else { vec![] };
                let from = self.values_of(&live.iter().map(|l| (*l, Change::Whole)).collect::<Vec<_>>());
                for l in live {
                    self.havoc(l, Change::Whole, &from);
                }
                self.contents_go(&[]);
                for l in &relies_on {
                    self.trust_local(*l);
                }
                self.ex(e);
                if !self.dead {
                    for l in &relies_on {
                        self.owe_local(*l, s.span, When::Deferred);
                    }
                }
                self.dead = false;
                self.undo(mark);
                self.goes_on_at(base);
                self.deferred.push(Deferred { does: e, changes: changed, relies_on, at: s.span });
            }
            StmtKind::Assert { cond, by } => {
                let split = by.is_some() && self.o.speaks_of(self.fr.body, cond, by);
                if by.is_some() && !split {
                    self.lemma(by);
                }
                if self.asks_when_it_runs(cond) {
                    self.runs_with = cond;
                    self.aside(cond);
                    self.runs_with = ExprId::NONE;
                }
                let in_body = std::mem::replace(&mut self.o.in_body, false);
                if split {
                    self.each_case(cond, by, in_body);
                    self.o.in_body = in_body;
                    return;
                }
                self.fr.math = true;
                if self.asserts_of_memory(cond, b.exprs[cond].span) {
                    self.o.in_body = in_body;
                    return;
                }
                let c = self.state(cond, cond);
                if !self.o.sh.effect(b, cond).varies && !crate::shared::Shared::asserts_within(b, cond) {
                    self.expected.push((cond, fact::HOLDS));
                    self.oblige_own(c, Why::Assert(cond), cond);
                } else if !crate::report::checkable(self.o.sh, b, cond) {
                    self.oblige_own(c, Why::Assert(cond), cond);
                }
                self.assume(c);
                self.o.in_body = in_body;
            }
            StmtKind::Assume(c) => {
                self.fr.math = true;
                let v = self.supposing(|x| x.o.eval(&mut x.fr, c));
                self.assumptions.push(Assumption { span: s.span, owner: self.fr.def, what: Symbol::intern(&crate::words::Words { p: self.o.sh.p, b, names: &Default::default() }.whole(c)), raw: false, outside: None });
                self.flush();
                let before = self.at;
                self.assume(v);
                self.believes(before, &[c], Belief::Assumed);
            }
            StmtKind::Expect(c) => {
                let v = self.ex(c);
                if !self.dead {
                    self.assume(v);
                }
            }
        }
    }
    fn each_case(&mut self, cond: ExprId, by: ExprId, in_body: bool) {
        self.flush();
        let (base, math) = (self.at, std::mem::replace(&mut self.fr.math, true));
        let mut given = vec![];
        let rest = self.o.one_case(&mut self.fr, cond, &mut given);
        given.into_iter().for_each(|g| self.assume(g));
        self.o.in_body = in_body;
        self.lemma(by);
        self.o.in_body = false;
        let c = self.state(rest, cond);
        self.expected.push((cond, fact::HOLDS));
        self.oblige_own(c, Why::Assert(cond), rest);
        self.goes_on_at(base);
        let c = self.o.eval(&mut self.fr, cond);
        self.assume(c);
        self.fr.math = math;
    }
    fn known(&mut self, e: ExprId) -> T {
        let math = std::mem::replace(&mut self.fr.math, true);
        let v = self.state(e, ExprId::NONE);
        self.fr.math = math;
        self.flush();
        v
    }
    fn ghostly(&mut self, e: ExprId) {
        let b = self.fr.body;
        let ExprKind::Assign { place, value } = b.exprs[e].kind else { return };
        let v = self.known(value);
        let whole = matches!(b.exprs[place].kind, ExprKind::Coerce(Coercion::FromGhost, _));
        let v = if whole { v } else { self.o.stored(v, self.fr.ty(place), true) };
        match self.ghost_place(place) {
            Some(p) => self.write(&p, v, b.exprs[e].span),
            None => self.oblige(Arena::FALSE, Why::Unsupported(b.exprs[place].span, "the prover cannot follow which ghost value this changes")),
        }
        self.flush();
    }
    fn ghost_place(&mut self, e: ExprId) -> Option<Place> {
        let b = self.fr.body;
        Some(match b.exprs[e].kind {
            ExprKind::Coerce(Coercion::FromGhost, a) => return self.place(a),
            ExprKind::Field(a, i) => {
                let t = self.fr.ty(a);
                self.ghost_place(a)?.then(self.o.field_proj(t, 0, i))
            }
            ExprKind::Coerce(Coercion::ArrayToSlice, a) => self.ghost_place(a)?,
            ExprKind::Coerce(Coercion::VecToSlice, a) => {
                let k = self.o.vec_kind(self.fr.ty(a));
                self.ghost_place(a)?.then(Proj::VecSeq(k))
            }
            ExprKind::Index(a, i) => {
                let p = self.ghost_place(a)?;
                let i = self.known(i);
                let s = self.o.read(&self.fr, &p);
                let n = self.o.length(s, self.fr.ty(a), false);
                let z = self.o.ar.int(0);
                let ok = [self.o.ar.le(z, i), self.o.ar.lt(i, n)];
                let ok = self.o.ar.and(&ok);
                if ok != Arena::TRUE {
                    self.oblige(ok, Why::Unsupported(b.exprs[e].span, "this element of a ghost value is not known to exist"));
                }
                p.then(Proj::Index(i))
            }
            _ => return None,
        })
    }
    fn any_call(&mut self, def: DefId, targs: Tys, call: Span, like: DefId) {
        let targs: Vec<Ty> = targs.iter().map(|t| self.fr.subst(*t)).collect();
        let targs = intern_tys(&targs);
        let own = self.o.sh.contracts(def, targs);
        let model = if like.is_some() && like != def { self.o.sh.contracts(like, &[]) } else { vec![] };
        if own.iter().all(|s| s.body.requires.is_empty()) && model.iter().all(|s| s.body.ensures.is_empty()) || like == def {
            return;
        }
        self.flush();
        let here = self.leaves_from();
        self.at = ROOT;
        let sig = &self.o.sh.p.fns[&def];
        let mut vals: Vec<T> = sig.params.iter().map(|p| self.o.fresh(p.ty.subst(targs), p.name)).collect();
        for (v, p) in vals.iter().zip(&sig.params) {
            self.trust(*v, p.ty.subst(targs));
        }
        for s in model.iter().filter(|s| s.requires) {
            for (c, _) in self.clauses(s, &vals, &s.body.requires).1 {
                self.assume(c);
            }
        }
        for s in own.iter().filter(|s| s.requires) {
            let (from, clauses) = self.clauses(s, &vals, &s.body.requires);
            for (c, e) in clauses {
                self.oblige_clause(c, Why::Requires { call, clause: s.body.exprs[e].span, callee: def }, &from, e, Named::Alike);
                self.assume(c);
            }
        }
        if model.iter().any(|s| !s.body.ensures.is_empty()) {
            let old = vals.clone();
            for (v, p) in vals.iter_mut().zip(&sig.params) {
                if p.mode == Mode::Mut {
                    let ty = p.ty.subst(targs);
                    *v = self.changed(*v, ty, self.lent(ty), p.name);
                    self.trust(*v, ty);
                }
            }
            let ret = sig.ret.subst(targs);
            let result = self.o.fresh(ret, sym::EMPTY);
            self.trust(result, ret);
            if self.trusted(def, targs, call) {
                for s in &own {
                    for (c, _) in self.promises(s, &old, &vals, result).1 {
                        self.assume(c);
                    }
                }
            }
            for s in &model {
                let (from, clauses) = self.promises(s, &old, &vals, result);
                for (c, e) in clauses {
                    self.oblige_clause(c, Why::Ensures { at: call, clause: s.body.exprs[e].span, promised: like }, &from, e, Named::Alike);
                }
            }
        }
        self.flush();
        self.goes_on_at(here);
    }
    fn promises(&mut self, s: &Source<'p>, old: &[T], now: &[T], result: T) -> (Rc<Frame<'p>>, Vec<(T, ExprId)>) {
        let mut fr = self.o.frame(s, now);
        fr.old = vec![T::NONE; s.body.locals.len()];
        for (l, v) in s.body.params.iter().zip(&old[s.skip..]) {
            fr.old[l.0 as usize] = *v;
        }
        if s.body.result_local.0.is_some() {
            fr.env[s.body.result_local.0.0 as usize] = result;
        }
        let mut values = vec![];
        for c in &s.body.ensures {
            let v = self.o.eval(&mut fr, *c);
            self.flush();
            values.push((v, *c));
        }
        (Rc::new(fr), values)
    }
    pub fn lemma(&mut self, by: ExprId) {
        let b = self.fr.body;
        let (def, targs, args) = match b.exprs[by].kind {
            ExprKind::Call { callee: Callee::Fn { def, args: targs }, args, .. } => (def, targs, args),
            ExprKind::Call { callee: Callee::Trait { method, args: targs, .. }, args, .. } => {
                let (def, targs) = self.dispatch(method, targs);
                (def, targs, args)
            }
            _ => return self.oblige(Arena::FALSE, Why::Unsupported(b.exprs[by].span, "a lemma is a call of a law or a ghost function")),
        };
        self.fr.math = true;
        let vals: Vec<T> = b.args[args].iter().map(|a| self.o.eval(&mut self.fr, a.value)).collect();
        let span = b.exprs[by].span;
        if let Some(taken) = self.o.sh.p.body(def) {
            for ((v, l), a) in vals.iter().zip(&taken.params).zip(&b.args[args]) {
                let param = &taken.locals[*l];
                self.owe_invariants(*v, param.ty.subst(targs), b.exprs[a.value].span, When::Passed, param.name);
            }
        }
        if self.o.sh.p.defs[def].kind == DefKind::Law {
            if let Some(f) = crate::law::statement(self.o, def, targs, &vals) {
                self.assume(f);
            }
            return;
        }
        if self.o.sh.p.fns.get(&def).is_none_or(|s| s.flavor != FnFlavor::Ghost) {
            return self.oblige(Arena::FALSE, Why::Unsupported(span, "a lemma is a call of a law or a ghost function"));
        }
        for s in self.o.sh.contracts(def, targs) {
            let (from, clauses) = self.clauses(&s, &vals, &s.body.requires);
            for (c, e) in clauses {
                let given = Named::Arguments(b.args[args][s.skip..].iter().map(|a| a.value).collect());
                self.oblige_clause(c, Why::Requires { call: span, clause: s.body.exprs[e].span, callee: def }, &from, e, given);
                self.assume(c);
            }
            if !self.trusted(def, targs, span) {
                continue;
            }
            let fits = self.o.fits(s.body, s.targs, &vals);
            for (c, _) in self.clauses(&s, &vals, &s.body.ensures).1 {
                let c = self.o.ar.implies(fits, c);
                self.assume(c);
            }
        }
    }

    fn changed_by(&self, c: ClosureId, seen: &mut Vec<ClosureId>, out: &mut Vec<(LocalId, Change)>) {
        if seen.contains(&c) {
            return;
        }
        seen.push(c);
        let cl = &self.fr.body.closures[c];
        let inside = Changes::within(self.fr.body, cl.body);
        for x in &cl.captures {
            if x.mode == Mode::Mut {
                let whole = inside.contains(&(x.local, Change::Whole));
                out.push((x.local, if whole { Change::Whole } else { self.lent(self.fr.local_ty(x.local)) }));
            }
            if let Some(kept) = closure_of(self.fr.body, x.local) {
                self.changed_by(kept, seen, out);
            }
        }
    }
    fn runs_closure(&mut self, e: ExprId) {
        let b = self.fr.body;
        let c = match b.exprs[e].kind {
            ExprKind::Local(l) => closure_of(b, l),
            ExprKind::Coerce(_, x) => return self.runs_closure(x),
            ExprKind::Closure(c) if self.o.memory.on => Some(c),
            _ => None,
        };
        let Some(c) = c else { return };
        let mut changed = vec![];
        self.changed_by(c, &mut vec![], &mut changed);
        let from = self.values_of(&changed);
        for (l, c) in changed {
            self.havoc(l, c, &from);
            self.trust_local(l);
        }
    }

    fn closure(&mut self, c: ClosureId) -> T {
        let cl = &self.fr.body.closures[c];
        for &(pat, init) in &cl.copies {
            let v = self.ex(init);
            if !self.dead {
                self.o.pattern(&mut self.fr, pat, v, None);
                self.begins(pat);
            }
        }
        self.flush();
        let (base, mark) = (self.at, self.fr.log.len());
        let mut captured = vec![];
        self.changed_by(c, &mut vec![], &mut captured);
        let at = self.fr.body.exprs[cl.body].span;
        for &(l, _) in &captured {
            self.owe_local(l, at, When::Captured);
        }
        for x in cl.captures.iter().filter(|x| x.mode == Mode::Move) {
            let v = self.o.local(&self.fr, x.local);
            self.stored_away(v, self.fr.local_ty(x.local), at);
        }
        let base = if self.guarded { self.at } else { base };
        let from = self.values_of(&captured);
        for &(l, c) in &captured {
            self.havoc(l, c, &from);
            self.trust_local(l);
        }
        self.settles();
        self.memory_elsewhere();
        self.contents_go(&[]);
        let first = T(self.o.ar.len() as u32);
        if self.o.memory.on && cl.kind != FnKind::Once {
            self.memory_in_a_loop(cl.body, first);
            cl.captures.iter().filter(|x| x.mode == Mode::Mut).for_each(|x| self.trust_local(x.local));
        }
        for p in &cl.params {
            let v = self.o.fresh(self.fr.local_ty(p.local), self.fr.body.locals[p.local].name);
            self.fr.set(p.local, v);
            self.trust_local(p.local);
            if p.pat.is_some() {
                let place = Place { root: p.local, proj: vec![] };
                self.opened(p.pat, (p.mode == Mode::Mut).then_some(&place), ExprId::NONE, v);
                let c = self.o.pattern(&mut self.fr, p.pat, v, (p.mode == Mode::Mut).then_some(&place));
                self.assume(c);
            }
        }
        let taken = self.taken.len();
        self.closures.push((c, first));
        let leaving = self.leaving;
        let targets = std::mem::take(&mut self.targets);
        let deferred = std::mem::take(&mut self.deferred);
        let failed = self.fail_at.take();
        let v = self.ex(cl.body);
        if !self.dead {
            self.leaving = at;
            self.leave(v);
        }
        self.leaving = leaving;
        self.fail_at = failed;
        self.targets = targets;
        self.deferred = deferred;
        self.closures.pop();
        self.taken.truncate(taken);
        self.dead = false;
        self.undo(mark);
        self.goes_on_at(base);
        let from = self.values_of(&captured);
        for (l, c) in captured {
            self.havoc(l, c, &from);
            self.trust_local(l);
        }
        self.o.ar.sym(K::VAL, sym::EMPTY)
    }

    fn intrinsic(&mut self, op: Intrinsic, targs: Tys, v: &[T], ty: Ty) -> T {
        if matches!(op, Intrinsic::Trap | Intrinsic::TrapElsewhere | Intrinsic::Unreachable) {
            self.dead = true;
            return JUNK;
        }
        let r = match self.o.intrinsic(op, targs, v, ty) {
            Some(r) => r,
            None => {
                let r = self.o.fresh(ty, sym::EMPTY);
                self.o.takes_over(r, ty, v);
                if matches!(op, Intrinsic::SliceFromRaw | Intrinsic::MutSliceFromRaw) && self.o.ar.is_seq(r) {
                    let n = self.o.ar.seq_len(r);
                    let f = self.o.ar.eq(n, v[1]);
                    self.o.fact(f);
                }
                r
            }
        };
        self.flush();
        if ty == Ty::NEVER {
            self.dead = true;
        }
        if crate::shared::changes_contents(op) {
            self.contents_go(&[]);
        }
        r
    }
    fn contents_go(&mut self, given: &[LocalId]) {
        for (l, c) in self.stirrable() {
            if !given.contains(&l) {
                self.havoc(l, c, &[]);
            }
        }
    }
    fn adds_what_is_stirred(&mut self, e: ExprId, changed: &mut Vec<(LocalId, Change)>) {
        let b = self.fr.body;
        if self.o.sh.p.handler_that_waits(self.fr.def).is_some() && e.is_some() && crate::visit::yields_within(b, e) {
            changed.retain(|x| x.0 != b.params[0]);
            changed.push((b.params[0], Change::Whole));
        }
        if !self.o.raw || self.o.memory.on || e.is_none() || !self.stirs_within(e) {
            return;
        }
        for (l, c) in self.stirrable() {
            let t = self.fr.local_ty(l);
            let mut known = changed.iter().filter(|x| x.0 == l).peekable();
            if known.peek().is_some() && known.all(|x| matches!(x.1, Change::Field(_))) && !self.o.is_vec(t) && self.o.is_one_shape(t) {
                let fields = (0..self.o.field_count(t, 0)).filter(|i| crate::shared::holds_elements(self.o.sh.p, self.o.field_ty(t, 0, *i)));
                changed.extend(fields.map(|i| (l, Change::Field(i))));
            } else {
                changed.push((l, c));
            }
        }
    }

    fn call(&mut self, e: ExprId, callee: Callee, args: &[Arg], fails: Ty, ty: Ty) -> T {
        let b = self.fr.body;
        let loans = self.lends_to_a_call(args);
        let Some(ops) = self.operands(e, false) else { return JUNK };
        let mut vals = vec![];
        let mut outs: Vec<(usize, Option<Place>, Ty)> = vec![];
        for (i, op) in ops.into_iter().enumerate() {
            vals.push(match &op.place {
                Some(p) => self.o.read(&self.fr, p),
                None => op.value,
            });
            if op.place.is_some() || args[i].mode == Mode::Mut {
                outs.push((i, op.place, self.fr.ty(args[i].value)));
            }
        }
        self.flush();
        let p = self.o.sh.p;
        let target = match callee {
            Callee::Fn { def, args } => Some((def, args)),
            Callee::Trait { method, args, .. } => {
                let known = vals.first().filter(|_| outs.is_empty() && matches!(self.o.bare(args[0]).kind(), TyKind::Any(_))).and_then(|v| self.o.seen_behind(*v));
                match known {
                    Some((t, v)) => {
                        vals[0] = v;
                        let mut args = args.to_vec();
                        args[0] = t;
                        Some(self.dispatch(method, intern_tys(&args)))
                    }
                    None => Some(self.dispatch(method, args)),
                }
            }
            Callee::Service { method, args, .. } => Some((method, args)),
            Callee::Value(_) => None,
        };
        if let Some((def, targs)) = target
            && let Some(op) = p.fns.get(&def).and_then(|s| s.intrinsic)
            && outs.is_empty()
        {
            return self.intrinsic(op, targs, &vals, ty);
        }
        let span = b.exprs[e].span;
        if self.guarded {
            for (a, v) in args.iter().zip(&vals) {
                let name = if let ExprKind::Local(l) = b.exprs[a.value].kind { b.locals[l].name } else { sym::EMPTY };
                self.o.memory.passes = a.mode == Mode::Mut;
                self.plainly(a.mode == Mode::Read, |x| x.giving(a.mode == Mode::Move, |x| x.owe(*v, x.fr.ty(a.value), b.exprs[a.value].span, When::Passed, name)));
                self.o.memory.passes = false;
            }
        }
        let model = if let Callee::Value(f) = callee { model_of(self.o.bare(self.fr.ty(f))) } else { DefId::NONE };
        let promised = target.or(model.is_some().then_some((model, &[][..])));
        let sources = promised.map_or(vec![], |(d, a)| self.o.sh.contracts(d, a));
        let checked = matches!(callee, Callee::Fn { def, .. } | Callee::Trait { method: def, .. } if p.fns.get(&def).is_some_and(|s| s.checked));
        if checked {
            self.expected.push((e, fact::REQUIREMENTS_MET));
        }
        for s in &sources {
            if s.requires {
                let (from, clauses) = self.clauses(s, &vals, &s.body.requires);
                for (c, at) in clauses {
                    if checked {
                        self.oblige(c, Why::Checked(e));
                    } else {
                        let given = Named::Arguments(args[s.skip..].iter().map(|a| a.value).collect());
                        self.oblige_clause(c, Why::Requires { call: b.exprs[e].span, clause: s.body.exprs[at].span, callee: s.def }, &from, at, given);
                    }
                    self.assume(c);
                }
            }
        }
        let old = vals.clone();
        let (mut into, mut kept): (Vec<T>, Vec<T>) = (vec![], vec![]);
        let stated = if self.o.memory.on { promised.map_or(vec![], |(d, a)| self.o.sh.raw_contracts(d, a)) } else { vec![] };
        if self.o.memory.on {
            let mut given: Vec<ExprId> = args.iter().map(|a| a.value).collect();
            if let Callee::Value(f) = callee {
                given.push(f);
            }
            let mut passed: Vec<(T, Ty, Mode)> = args.iter().zip(&vals).map(|(a, v)| (*v, self.fr.ty(a.value), a.mode)).collect();
            let (used, looked) = self.captured_by(&given);
            passed.extend(used);
            given.truncate(args.len());
            self.settles();
            self.looks_beside(&passed, args.len());
            self.looks_on(&looked);
            let before = self.o.memory.now;
            for s in &stated {
                if s.requires {
                    self.asks_before(Asker::Contract, s, &vals, &given, span);
                }
            }
            self.asks_for_loans(loans, [&passed, &looked], args.len());
            self.gone_since(before);
            self.o.memory.earlier = before;
            self.memory_after(target, &passed, &looked, span);
            passed.extend(looked);
            passed.retain(|x| self.o.reaches(x.1));
            for (v, t, mode) in passed {
                if self.o.is_only_shown(t, mode) { into.push(v) } else { kept.push(v) }
            }
        }
        if self.o.raw && !target.is_some_and(|(d, targs)| self.is_still(d, targs)) {
            let given: Vec<LocalId> = outs.iter().filter_map(|x| x.1.as_ref()).filter(|p| p.proj.is_empty()).map(|p| p.root).collect();
            self.contents_go(&given);
        }
        let model = target.and_then(|(d, a)| self.model(d, a, &vals));
        let failable = !matches!(fails.kind(), TyKind::ErrorSet(l) if l.is_empty());
        for (i, pl, t) in &outs {
            let n = match model.as_ref().and_then(|m| m.0) {
                Some(v) if *i == 0 => v,
                _ => self.changed(vals[*i], *t, self.lent(*t), self.o.ar.hint(vals[*i]).unwrap_or(sym::EMPTY)),
            };
            vals[*i] = n;
            self.o.takes_over(n, *t, &kept);
            if self.o.memory.on && self.o.may_keep_what_it_is_shown(*t) {
                self.o.comes_from(n, *t, &into, true);
            }
            self.trust(n, *t);
            match pl {
                Some(pl) => self.write(pl, n, span),
                None if failable => self.part_lent(args[*i].value, Some(n)),
                None => {}
            }
        }
        if let Callee::Value(f) = callee {
            self.runs_closure(f);
        }
        for a in args {
            self.runs_closure(a.value);
            if a.mode == Mode::Mut {
                self.written_at_a_place(a.value, None, span);
            }
        }
        self.flush();
        if failable {
            self.fail_at = Some(Failing { at: self.leaves_from(), env: if self.guarded { self.fr.env.clone() } else { vec![] } });
        }
        if self.guarded && self.o.sh.fails_unseen(self.fr.def, b, e) {
            self.leaves_by_a_callback(e);
        }
        if ty == Ty::NEVER {
            self.dead = true;
            return JUNK;
        }
        let result = match (model.and_then(|m| m.1), target) {
            (Some(v), _) => v,
            (_, Some((def, targs))) if self.o.memory.on && let Some(v) = self.o.follow(def, targs, &vals, 4) => v,
            (_, Some((def, targs))) if outs.is_empty() && (!self.o.raw || args.iter().all(|a| matches!(self.o.bare(self.fr.ty(a.value)).kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char | TyKind::Ptr(_)))) => self.result(callee, def, targs, &vals, ty),
            _ => self.o.fresh(ty, sym::EMPTY),
        };
        self.flush();
        self.o.takes_over(result, ty, &kept);
        if self.o.memory.on && self.o.may_keep_what_it_is_shown(ty) {
            self.o.comes_from(result, ty, &into, true);
        }
        if target.is_some() {
            self.told_after(&stated, &vals, result);
        }
        self.trust(result, ty);
        let trusted = promised.is_some_and(|(def, targs)| self.trusted(def, targs, span));
        if trusted {
            self.promised(&sources, &old, &vals, result);
        }
        let unseen: Vec<usize> = outs.iter().filter(|x| x.1.is_none()).map(|x| x.0).collect();
        if ty.any(&mut |x| matches!(x.kind(), TyKind::MutRef(_))) {
            for (i, pl, t) in outs {
                let within = self.o.is_vec(t) && !ty.any(&mut |x| matches!(x.kind(), TyKind::MutRef(m) if self.o.bare(m) == self.o.bare(t)));
                let n = self.changed(vals[i], t, if within { Change::Elements } else { self.lent(t) }, self.o.ar.hint(vals[i]).unwrap_or(sym::EMPTY));
                self.trust(n, t);
                if let Some(pl) = pl {
                    self.write(&pl, n, span);
                }
                vals[i] = n;
            }
            self.flush();
            let part = ty.any(&mut |x| matches!(x.kind(), TyKind::MutRef(m) if matches!(m.kind(), TyKind::Slice(_))));
            let for_any_content = target.is_some_and(|(d, _)| !p.defs[d].raw && !p.traits.contains_key(&p.defs[d].parent));
            if trusted && for_any_content && !part {
                self.promised(&sources, &old, &vals, result);
            }
        }
        for i in unseen {
            self.part_lent(args[i].value, Some(vals[i]));
        }
        if let Some((def, targs)) = target
            && matches!(self.o.bare(ty).kind(), TyKind::Opaque(..))
            && let Some(i) = self.iterates(def, targs, &vals)
        {
            self.items.insert(result, i);
        }
        result
    }
    fn promised(&mut self, sources: &[Source<'p>], old: &[T], vals: &[T], result: T) {
        for s in sources {
            let mut fr = self.o.frame(s, vals);
            fr.old = vec![T::NONE; s.body.locals.len()];
            for (l, v) in s.body.params.iter().zip(&old[s.skip..]) {
                fr.old[l.0 as usize] = *v;
            }
            if s.body.result_local.0.is_some() {
                fr.env[s.body.result_local.0.0 as usize] = result;
            }
            for c in &s.body.ensures {
                let v = self.o.eval(&mut fr, *c);
                self.flush();
                if !self.o.raw || !self.reads_contents(v) {
                    self.assume(v);
                }
            }
        }
    }
    fn iterates(&mut self, def: DefId, targs: Tys, v: &[T]) -> Option<Items> {
        let p = self.o.sh.p;
        let (parent, name) = (p.defs[def].parent, p.defs[def].name.as_str());
        if !self.o.sh.is_std(def) || v.is_empty() {
            return None;
        }
        if parent == self.o.sh.ids.iter {
            let inner = self.items.get(&v[0])?.clone();
            return Some(match name {
                "enumerate" => Items::Enumerate(Box::new(inner)),
                "zip" => Items::Zip(Box::new(inner), Box::new(self.items.get(&v[1]).cloned())),
                "filter" | "take" | "skip" | "take_while" | "skip_while" | "step_by" | "inspect" | "dedup" => Items::Some(Box::new(inner)),
                _ => return None,
            });
        }
        let im = p.impls.get(&parent).filter(|i| matches!(i.of, ImplOf::Inherent))?;
        let t = self.o.bare(if targs.is_empty() { im.ty } else { im.ty.subst(targs) });
        match (t.kind(), name) {
            (TyKind::Slice(_), "iter") => Some(Items::Elements(v[0])),
            (TyKind::Slice(_), "rev") => Some(Items::Some(Box::new(Items::Elements(v[0])))),
            (TyKind::Slice(_), "windows") => Some(Items::Windows(v[0], v[1])),
            (TyKind::Str, "char_indices" | "char_indices_rev") => Some(Items::Some(Box::new(Items::Chars(v[0])))),
            (TyKind::Slice(_), "chunks") => Some(Items::Chunks(v[0], v[1])),
            (TyKind::Adt(d, a), "iter" | "rev" | "step_by") if d == self.o.sh.ids.range && self.o.bare(a[0]).is_int() => {
                let k = self.o.kind(a[0]);
                let r = Items::Range(self.o.ar.fld(0, 0, v[0], k), self.o.ar.fld(0, 1, v[0], k));
                Some(if name == "iter" { r } else { Items::Some(Box::new(r)) })
            }
            _ => None,
        }
    }
    fn item(&mut self, i: &Items) -> (T, Option<T>, Option<T>) {
        let o = &mut *self.o;
        let zero = o.ar.int(0);
        let at = |o: &mut Ops, n: T| {
            let j = o.ar.sym(K::MATH, sym::EMPTY);
            let f = [o.ar.le(zero, j), o.ar.lt(j, n)];
            let f = o.ar.and(&f);
            o.fact(f);
            j
        };
        match i {
            Items::Range(lo, hi) => {
                let n = o.ar.sub(*hi, *lo);
                let j = at(o, n);
                (o.ar.add(*lo, j), Some(j), Some(n))
            }
            Items::Elements(s) => {
                let n = o.ar.seq_len(*s);
                let j = at(o, n);
                (o.element(*s, j), Some(j), Some(n))
            }
            Items::Chars(s) => {
                let n = o.ar.seq_len(*s);
                let j = at(o, n);
                let c = o.fresh(Ty::CHAR, sym::EMPTY);
                let (ascii, here, begins) = (o.ar.int(0x80), o.ar.sel(*s, j), o.between_chars(*s, j, n));
                let short = [o.ar.le(ascii, c), o.ar.eq(here, c)];
                let f = [begins, o.ar.or(&short)];
                let f = o.ar.and(&f);
                o.fact(f);
                (o.ar.mk(0, 1, &[j, c]), None, Some(n))
            }
            Items::Windows(s, size) | Items::Chunks(s, size) => {
                let n = o.ar.seq_len(*s);
                let j = at(o, n);
                let size = match i {
                    Items::Chunks(..) => {
                        let m = o.ar.sym(K::MATH, sym::EMPTY);
                        let f = [o.ar.lt(zero, m), o.ar.le(m, *size)];
                        let f = o.ar.and(&f);
                        o.fact(f);
                        m
                    }
                    _ => *size,
                };
                let end = o.ar.add(j, size);
                let f = o.ar.le(end, n);
                o.fact(f);
                (o.ar.sub_seq(*s, j, end), matches!(i, Items::Windows(..)).then_some(j), Some(n))
            }
            Items::Enumerate(inner) => {
                let (x, j, n) = self.item(inner);
                let o = &mut *self.o;
                let i = match (j, n) {
                    (Some(j), _) => j,
                    (None, Some(n)) => at(o, n),
                    _ => o.ar.sym(K::int(IntTy::Usize), sym::EMPTY),
                };
                (o.ar.mk(0, 1, &[i, x]), Some(i), n)
            }
            Items::Some(inner) => {
                let (x, _, n) = self.item(inner);
                (x, None, n)
            }
            Items::Zip(a, b) => {
                let (x, i, n) = self.item(a);
                let y = match &**b {
                    Some(b) => {
                        let (y, j, _) = self.item(b);
                        if let (Some(i), Some(j)) = (i, j) {
                            let same = self.o.ar.eq(i, j);
                            self.o.fact(same);
                        }
                        y
                    }
                    None => return (self.o.ar.sym(K::VAL, sym::EMPTY), i, n),
                };
                (self.o.ar.mk(0, 1, &[x, y]), i, n)
            }
        }
    }
    fn reads_contents(&self, t: T) -> bool {
        matches!(self.o.ar.op(t), Op::Sel | Op::Sorted | Op::Perm | Op::Cnt | Op::Rank | Op::Forall) || self.o.ar.op(t) == Op::App && !self.o.ar.args(t).is_empty() && !self.o.is_measure(t) && !self.of_numbers(t) || self.o.ar.op(t) == Op::Eq && self.o.ar.is_seq(self.o.ar.arg(t, 0)) || self.o.ar.args(t).iter().any(|a| self.reads_contents(*a))
    }
    fn of_numbers(&self, t: T) -> bool {
        let given = self.o.ar.args(t);
        let raw = self.o.sh.p.is_trusted(self.fr.def) || self.o.sh.p.is_std(self.fr.def);
        raw && self.o.is_a_call(t) && !given.is_empty() && given.iter().all(|a| self.o.ar.sort(*a) == Sort::Int)
    }
    fn trusted(&mut self, def: DefId, targs: Tys, at: Span) -> bool {
        let is_told = self.o.is_told(def, targs);
        if !is_told {
            self.o.left_out.push(LeftOut { node: self.at, at, def, targs });
        }
        is_told
    }
    fn is_handled(&mut self, service: Ty, by: Ty) -> bool {
        let p = self.o.sh.p;
        let TyKind::Service(s, args) = service.kind() else { return true };
        if !p.service_promises(service) {
            return true;
        }
        let by = self.o.bare(by);
        resolve::find_impl_in(p, &self.o.bounds, s, by, args, 0).is_none_or(|(im, args)| self.o.orders_are_kept(&p.impls[&im].generics.bounds, args))
    }
    fn dispatch(&mut self, method: DefId, args: Tys) -> (DefId, Tys) {
        let p = self.o.sh.p;
        let trait_ = p.defs[method].parent;
        let n = p.traits[&trait_].generics.params.len();
        let of = self.o.bare(args[0]);
        match resolve::find_impl_in(p, &self.o.bounds, trait_, of, intern_tys(&args[1..n]), 0) {
            Some((im, iargs)) => match p.impls[&im].methods.get(&p.defs[method].name) {
                Some(f) => {
                    let mut v = iargs.to_vec();
                    v.extend_from_slice(&args[n..]);
                    (*f, intern_tys(&v))
                }
                None => (method, args),
            },
            None => (method, args),
        }
    }
    fn result(&mut self, callee: Callee, def: DefId, targs: Tys, vals: &[T], ty: Ty) -> T {
        let p = self.o.sh.p;
        if let Callee::Trait { method, args, .. } = callee {
            let t = args[0];
            if let Some(v) = self.o.comparison(p.defs[method].parent, p.defs[method].name, t, vals) {
                return v;
            }
        }
        if self.o.sh.is_std(def)
            && let Some(im) = p.impls.get(&p.defs[def].parent)
            && matches!(im.of, ImplOf::Trait(t) if t.def == self.o.sh.ids.clone)
            && let Some(v) = self.o.twin(vals[0], ty)
        {
            return v;
        }
        if def == self.o.sh.ids.is_boundary {
            return self.o.call(def, targs, vals, ty);
        }
        let [contents, unbox, new] = self.o.sh.ids.boxed;
        if def == new && !self.o.raw {
            let r = self.o.fresh(ty, sym::EMPTY);
            let held = self.o.named(contents, targs, &[r], targs[0]);
            let same = crate::law::identical(self.o, held, vals[0], targs[0], 0);
            self.assume(same);
            return r;
        }
        if [contents, unbox].contains(&def) && !self.o.raw {
            return self.o.named(contents, targs, vals, targs[0]);
        }
        let info = self.o.sh.info(def);
        if !info.deterministic || !self.o.runs(def, targs) {
            return if self.o.gives_the_same_again(def, targs) { self.o.call(def, targs, vals, ty) } else { self.o.fresh(ty, sym::EMPTY) };
        }
        if let Some((t, im)) = self.o.sh.comparison_impl(def)
            && let Some(v) = self.o.comparison(t, p.defs[def].name, im.ty.subst(targs), vals)
        {
            return v;
        }
        self.o.at_run_time = p.fns.get(&def).is_some_and(|s| s.flavor != FnFlavor::Ghost);
        let r = self.runs_to(def, targs, vals, ty, info);
        self.o.at_run_time = false;
        r
    }
    fn runs_to(&mut self, def: DefId, targs: Tys, vals: &[T], ty: Ty, info: FnInfo) -> T {
        if info.inline && !info.steps && !info.recursive && info.heavy && self.o.is_whole(ty) {
            let r = self.o.call(def, targs, vals, ty);
            let ran = self.o.ran(def, targs, vals);
            self.assume(ran);
            return r;
        }
        if info.inline && !info.steps && !info.recursive && !info.folded {
            let (v, ok) = self.o.open(def, targs, vals);
            self.assume(ok);
            return v;
        }
        self.o.ghost_calls = true;
        let r = self.o.call(def, targs, vals, ty);
        self.o.ghost_calls = false;
        r
    }
    fn model(&mut self, def: DefId, targs: Tys, v: &[T]) -> Option<(Option<T>, Option<T>)> {
        let p = self.o.sh.p;
        if !self.o.sh.is_std(def) || self.o.raw && !self.o.memory.speaks_of_each() || v.is_empty() {
            return None;
        }
        let im = p.impls.get(&p.defs[def].parent).filter(|i| matches!(i.of, ImplOf::Inherent))?;
        let t = if targs.is_empty() { im.ty } else { im.ty.subst(targs) };
        let name = p.defs[def].name.as_str();
        let o = &mut *self.o;
        if o.is_vec(t) {
            let k = o.vec_kind(t);
            let (s, one) = (o.get(v[0], Proj::VecSeq(k)), o.ar.int(1));
            let new = match name {
                "push" => {
                    let x = o.ar.lit(&[v[1]], k);
                    o.ar.cat(s, x)
                }
                "clear" => o.ar.lit(&[], k),
                "pop" => {
                    let (n, z) = (o.ar.seq_len(s), o.ar.int(0));
                    let empty = o.ar.eq(n, z);
                    let last = o.ar.sub(n, one);
                    let x = o.ar.sel(s, last);
                    let (none, some) = (o.ar.mk(0, 2, &[]), o.ar.mk(1, 2, &[x]));
                    let r = o.ar.ite(empty, none, some);
                    let rest = o.ar.sub_seq(s, z, last);
                    let rest = o.ar.ite(empty, s, rest);
                    let rep = o.ar.sym(K::VAL, sym::EMPTY);
                    return Some((Some(o.ar.mk(0, 1, &[rest, rep])), Some(r)));
                }
                "insert" => {
                    let (pre, post) = o.ar.split_seq(s, v[1], v[1]);
                    let x = o.ar.lit(&[v[2]], k);
                    let post = o.ar.cat(x, post);
                    o.ar.cat(pre, post)
                }
                "insert_all" => {
                    let (pre, post) = o.ar.split_seq(s, v[1], v[1]);
                    let post = o.ar.cat(v[2], post);
                    o.ar.cat(pre, post)
                }
                "extend" => o.ar.cat(s, v[1]),
                "remove" => {
                    let next = o.ar.add(v[1], one);
                    let (pre, post) = o.ar.split_seq(s, v[1], next);
                    let (x, rest) = (o.ar.sel_valid(s, v[1]), o.ar.cat(pre, post));
                    let rep = o.ar.sym(K::VAL, sym::EMPTY);
                    return Some((Some(o.ar.mk(0, 1, &[rest, rep])), Some(x)));
                }
                "swap_remove" => {
                    let (n, z) = (o.ar.seq_len(s), o.ar.int(0));
                    let last = o.ar.sub(n, one);
                    let (x, y) = (o.ar.sel_valid(s, v[1]), o.ar.sel_valid(s, last));
                    let moved = o.ar.store(s, v[1], y);
                    let rest = o.ar.sub_seq(moved, z, last);
                    let rep = o.ar.sym(K::VAL, sym::EMPTY);
                    return Some((Some(o.ar.mk(0, 1, &[rest, rep])), Some(x)));
                }
                "truncate" => {
                    let (n, z) = (o.ar.seq_len(s), o.ar.int(0));
                    let shorter = o.ar.lt(v[1], n);
                    let pre = o.ar.sub_seq(s, z, v[1]);
                    o.ar.ite(shorter, pre, s)
                }
                "drain_front" => o.ar.split_seq(s, v[1], v[1]).1,
                _ => return None,
            };
            let rep = o.ar.sym(K::VAL, sym::EMPTY);
            let u = o.unit();
            return Some((Some(o.ar.mk(0, 1, &[new, rep])), Some(u)));
        }
        if matches!(o.bare(t).kind(), TyKind::Slice(_)) && name == "swap" {
            let (x, y) = (o.ar.sel(v[0], v[1]), o.ar.sel(v[0], v[2]));
            let s = o.ar.store(v[0], v[1], y);
            let s = o.ar.store(s, v[2], x);
            let u = o.unit();
            return Some((Some(s), Some(u)));
        }
        None
    }

    fn exit(&mut self, cells: &[Cell], value: T) -> Exit {
        let cond = self.o.ar.sym(K::BOOL, sym::EMPTY);
        let mut delta: Vec<(LocalId, T)> = cells.iter().map(|c| (c.local, self.fr.env[c.local.0 as usize])).collect();
        if self.o.memory.on {
            delta.push((self.memory_slot(), self.o.memory.now));
            delta.push((self.contents_slot(), self.o.memory.contents));
        }
        Exit { cond, at: self.leaves_from(), delta, value, plain: false }
    }
    fn cell(&mut self, c: Cell) -> T {
        let v = self.fr.env[c.local.0 as usize];
        c.proj.into_iter().flatten().fold(v, |v, p| self.o.get(v, p))
    }
    fn invariants(&mut self, index: Option<(PatId, T)>, list: &[ExprId], why: impl Fn(Span) -> Why) {
        self.bind_counter(index);
        self.fr.math = true;
        self.o.memory.repeats = true;
        for c in list {
            let v = self.o.eval(&mut self.fr, *c);
            let at = self.fr.body.exprs[*c].span;
            if self.asks_in_a_loop(v, *c, at) {
                continue;
            }
            self.oblige_own(v, why(at), *c);
        }
        self.o.memory.repeats = false;
    }
    fn bind_counter(&mut self, index: Option<(PatId, T)>) {
        if let Some((p, i)) = index {
            self.o.pattern(&mut self.fr, p, i, None);
        }
    }
    fn run_deferred(&mut self, depth: usize) {
        self.freed_on_leaving();
        for k in (depth..self.deferred.len()).rev() {
            let d = self.deferred[k].clone();
            if self.o.memory.on {
                let later = self.deferred.split_off(k);
                let was = std::mem::take(&mut self.dead);
                self.ex(d.does);
                self.dead = was;
                self.deferred.extend(later);
                continue;
            }
            for l in &d.relies_on {
                self.owe_local(*l, d.at, When::Deferred);
            }
            let from = self.values_of(&d.changes);
            for (l, c) in d.changes {
                self.havoc(l, c, &from);
                if d.relies_on.contains(&l) {
                    self.trust_local(l);
                }
            }
        }
    }
    fn owe_each(&mut self, all: impl Iterator<Item = LocalId>, at: Span) {
        let mut seen = dream_base::FxHashSet::default();
        for l in all.filter(|l| seen.insert(*l)) {
            self.passing(|x| x.owe_local(l, at, When::Passed));
        }
    }
    fn back_edge(&mut self, i: usize) {
        self.flush();
        let mark = self.fr.log.len();
        let next = self.targets[i].step.map(|(v, by)| self.o.ar.add(v, by));
        let counter = self.targets[i].counter.map(|c| (c.0, next.unwrap()));
        let invariants = self.targets[i].invariants.clone();
        self.invariants(counter, &invariants, Why::Preserved);
        let decreases = self.targets[i].decreases.clone();
        if let Some(first) = decreases.first() {
            let span = self.fr.body.exprs[*first].span;
            let now: Vec<T> = decreases.iter().map(|d| self.o.eval(&mut self.fr, *d)).collect();
            let was = self.targets[i].measure.clone();
            let mut goal = Arena::FALSE;
            for (n, w) in now.iter().zip(&was).rev() {
                let z = self.o.ar.int(0);
                let less = [self.o.ar.lt(*n, *w), self.o.ar.le(z, *w)];
                let (less, same) = (self.o.ar.and(&less), self.o.ar.eq(*n, *w));
                let later = self.o.ar.and(&[same, goal]);
                goal = self.o.ar.or(&[less, later]);
            }
            self.oblige(goal, Why::Decreases(span));
        }
        let cells = self.targets[i].cells.clone();
        if self.o.memory.on {
            let at = self.targets[i].span;
            self.owe_each(cells.iter().map(|c| c.local), at);
            self.gives_again(self.loops[self.targets[i].index].first, at, "turn of this loop");
        }
        let mut vals: Vec<T> = cells.iter().map(|c| self.cell(*c)).collect();
        vals.extend(next);
        let at = self.at;
        let l = self.targets[i].index;
        self.loops[l].backs.push((at, vals));
        self.undo(mark);
    }
    fn leaves(&mut self, v: T, t: Ty, depth: u32, out: &mut Vec<T>) {
        match self.o.ar.sort(v) {
            Sort::Int => out.push(v),
            Sort::Bool => {}
            Sort::Val if self.o.ar.is_seq(v) => {
                let n = self.o.ar.seq_len(v);
                if self.o.ar.op(n) == Op::Len {
                    out.push(n)
                }
            }
            Sort::Val => {
                if self.o.is_vec(t) || matches!(self.o.bare(t).kind(), TyKind::Adt(d, _) if d == self.o.sh.ids.string) {
                    let s = self.o.seq_of(v, t);
                    let n = self.o.ar.seq_len(s);
                    out.push(n);
                } else if depth < 2 && self.o.variants(t) == 1 {
                    for i in 0..self.o.field_count(t, 0).min(6) {
                        let p = self.o.field_proj(t, 0, i);
                        let (x, ft) = (self.o.get(v, p), self.o.field_ty(t, 0, i));
                        self.leaves(x, ft, depth + 1, out);
                    }
                }
            }
        }
    }
    fn looped(&mut self, e: ExprId) -> T {
        let b = self.fr.body;
        let changes = match self.changes.take() {
            Some(c) => c,
            None => Changes::collect(b, b.value.0),
        };
        let mut changed: Vec<(LocalId, Change)> = changes.of(e).into_iter().map(|(l, c)| self.fr.alias.get(&l).map_or((l, c), |p| (p.root, Change::Whole))).collect();
        self.changes = Some(changes);
        let own = distinct(changed.iter().copied());
        self.adds_what_is_stirred(e, &mut changed);
        let mut spec;
        let mut iter = None;
        match b.exprs[e].kind {
            ExprKind::Loop { id, invariants, decreases, body } | ExprKind::While { id, invariants, decreases, body, .. } => spec = (id, body, b.expr_lists[invariants].to_vec(), b.expr_lists[decreases].to_vec()),
            ExprKind::For { id, pat, iter: it, source, mode, invariants, body } => {
                spec = (id, body, b.expr_lists[invariants].to_vec(), vec![]);
                let place = if mode == Mode::Mut || matches!(source, IterSource::Next { .. } | IterSource::Generator) { self.place(it) } else { None };
                if self.dead {
                    return JUNK;
                }
                let v = match &place {
                    Some(p) => self.o.read(&self.fr, p),
                    None => ev!(self, it),
                };
                let known = place.as_ref().filter(|_| mode == Mode::Mut && matches!(source, IterSource::Slice | IterSource::Array));
                self.opened(pat, known, if mode == Mode::Mut { it } else { ExprId::NONE }, v);
                iter = Some((pat, it, source, place, v));
            }
            _ => unreachable!(),
        }
        self.flush();
        let zero = self.o.ar.int(0);
        let mut counter = None;
        if let Some((pat, it, source, _, v)) = &iter {
            let t = self.fr.ty(*it);
            match source {
                IterSource::Range => {
                    let et = self.o.field_ty(t, 0, 0);
                    if self.o.bare(et).is_int() || self.o.bare(et) == Ty::CHAR {
                        let k = self.o.kind(et);
                        let endless = self.o.field_count(t, 0) == 1;
                        let lo = self.o.ar.fld(0, 0, *v, k);
                        let hi = if endless { self.o.ar.sym(K::MATH, sym::EMPTY) } else { self.o.ar.fld(0, 1, *v, k) };
                        let inclusive = matches!(self.o.bare(t).kind(), TyKind::Adt(d, _) if d == self.o.sh.ids.range_inclusive);
                        let hi = if inclusive { self.o.ar.add_k(hi, 1) } else { hi };
                        counter = Some((lo, hi, Some(*pat), T::NONE));
                    }
                }
                IterSource::Slice | IterSource::Array => {
                    let n = self.o.length(*v, t, true);
                    counter = Some((zero, n, None, self.o.seq_of(*v, t)));
                }
                _ => {}
            }
        }
        let base = self.at;
        let mut skipped = None;
        if let Some((lo, hi, ..)) = counter {
            let none = self.o.ar.lt(hi, lo);
            let some = self.o.ar.not(none);
            if none != Arena::FALSE {
                self.assume(none);
                skipped = Some(self.leaves_from());
                self.goes_on_at(base);
            }
            self.assume(some);
        }
        let entry_counter = counter.as_ref().and_then(|c| c.2.map(|p| (p, c.0)));
        let mark = self.fr.log.len();
        let known = self.o.memory.now;
        if !self.o.memory.on {
            spec.2.retain(|c| !self.speaks_of_memory(*c));
        }
        self.invariants(entry_counter, &spec.2, Why::Entry);
        let then = self.o.memory.now;
        self.undo(mark);
        self.gives_as_well(known, then);
        let outer = self.fr.log.len();
        let mut cells = vec![];
        for (l, c) in distinct(changed) {
            if self.fr.env[l.0 as usize].is_none() {
                continue;
            }
            let t = self.fr.local_ty(l);
            let proj = match c {
                Change::Field(i) => [Some(self.o.field_proj(t, 0, i)), None],
                Change::ElementsOf(i) => {
                    let of = self.o.field_ty(t, 0, i);
                    [Some(self.o.field_proj(t, 0, i)), self.o.is_vec(of).then(|| Proj::VecSeq(self.o.vec_kind(of)))]
                }
                Change::Elements if self.o.is_vec(t) => [Some(Proj::VecSeq(self.o.vec_kind(t))), None],
                _ => [None; 2],
            };
            cells.push((Cell { local: l, proj }, c, t));
        }
        let index = self.loops.len();
        if self.o.memory.on {
            self.owe_each(cells.iter().map(|c| c.0.local), self.fr.body.exprs[e].span);
        }
        self.settles();
        let before = self.at;
        let entry: Vec<T> = cells.iter().map(|c| self.cell(c.0)).collect();
        self.at = self.tree.push(self.at, NodeKind::Head(index as u32));
        let first = T(self.o.ar.len() as u32);
        let flows = if self.o.memory.on { self.flows_within(e) } else { vec![] };
        for ((cell, c, t), old) in cells.iter().zip(&entry) {
            let cur = self.fr.env[cell.local.0 as usize];
            let v = self.changed(cur, *t, *c, self.fr.body.locals[cell.local].name);
            if self.o.memory.on && self.o.reaches(*t) {
                let [mut from, shown] = self.flown_into(cell.local, &flows);
                from.push(*old);
                self.o.takes_over(v, *t, &from);
                self.o.comes_from(v, *t, &shown, true);
            }
            self.fr.set(cell.local, v);
        }
        let mut heads: Vec<T> = cells.iter().map(|c| self.cell(c.0)).collect();
        let mut entry = entry;
        let mut hints = vec![];
        let mut index_term = None;
        if let Some((lo, hi, ..)) = counter {
            let i = self.o.ar.sym(K::MATH, Symbol::intern("index"));
            heads.push(i);
            entry.push(lo);
            index_term = Some(i);
            let (above, below) = (self.o.ar.le(lo, i), self.o.ar.le(i, hi));
            self.assume(above);
            self.assume(below);
        }
        self.flush();
        if self.o.memory.on {
            self.memory_in_a_loop(e, first);
            for (cell, ..) in &cells {
                self.trust_local(cell.local);
            }
        }
        let mut leaves = vec![];
        for (l, c) in own {
            for ((_, wider, t), h) in cells.iter().zip(&heads).filter(|x| x.0.0.local == l && (x.0.1 == c || x.0.1 == Change::Whole)) {
                let (v, t) = match c {
                    Change::Field(i) | Change::ElementsOf(i) if *wider == c => (*h, self.o.field_ty(*t, 0, i)),
                    Change::Field(i) | Change::ElementsOf(i) => {
                        let p = self.o.field_proj(*t, 0, i);
                        (self.o.get(*h, p), self.o.field_ty(*t, 0, i))
                    }
                    _ => (*h, *t),
                };
                self.leaves(v, t, 0, &mut leaves);
            }
        }
        leaves.truncate(8 - index_term.is_some() as usize);
        leaves.extend(index_term);
        let mut whole = vec![];
        if self.guarded {
            for (cell, _, t) in &cells {
                let v = self.fr.env[cell.local.0 as usize];
                whole.extend(self.o.owed(v, *t, sym::EMPTY).into_iter().map(|p| p.goal));
            }
            self.flush();
        }
        let trips = counter.as_ref().map_or((0, INF), |c| {
            let n = self.o.ar.sub(c.1, c.0);
            (0, self.o.ar.range(n).1)
        });
        self.loops.push(Loop { before, first, heads, entry, leaves, index: index_term, trips, growth: vec![], inner: 0, backs: vec![], obligations: (self.obligations.len() as u32, 0), hints: vec![], wanted: vec![], whole, settled: false, kept: vec![], pool: None });
        let named = counter.as_ref().and_then(|c| c.2.map(|p| (p, index_term.unwrap())));
        let cells: Vec<Cell> = cells.into_iter().map(|c| c.0).collect();
        let mark = self.fr.log.len();
        self.bind_counter(named);
        self.fr.math = true;
        for c in &spec.2 {
            self.o.memory.repeats = true;
            let v = self.supposing(|x| x.state(*c, ExprId::NONE));
            self.o.memory.repeats = false;
            self.assume(v);
        }
        let measure: Vec<T> = spec.3.iter().map(|d| self.o.eval(&mut self.fr, *d)).collect();
        self.flush();
        let top = self.at;
        let one = self.o.ar.int(1);
        self.targets.push(Target { id: spec.0, body: spec.1, index, span: b.exprs[e].span, cells: cells.clone(), step: index_term.map(|i| (i, one)), invariants: spec.2, measure, decreases: spec.3, counter: named, deferred: self.deferred.len(), exits: vec![] });
        let mut done = None;
        match b.exprs[e].kind {
            ExprKind::While { cond, .. } => {
                let c = self.ex(cond);
                self.flush();
                hints.push(c);
                if !self.dead {
                    let (at, n) = (self.at, self.o.ar.not(c));
                    self.assume(n);
                    done = Some(self.exit(&cells, JUNK));
                    self.goes_on_at(at);
                    self.assume(c);
                }
            }
            ExprKind::For { mode, .. } => {
                let (pat, _, source, place, _) = iter.as_ref().unwrap();
                match counter {
                    Some((_, hi, named, seq)) => {
                        let i = index_term.unwrap();
                        let at = self.at;
                        let over = self.o.ar.le(hi, i);
                        self.assume(over);
                        done = Some(self.exit(&cells, JUNK));
                        self.goes_on_at(at);
                        let more = self.o.ar.not(over);
                        self.assume(more);
                        if named.is_none() {
                            let seq = match place {
                                Some(p) => self.o.read(&self.fr, p),
                                None => seq,
                            };
                            let seq = if self.o.ar.is_seq(seq) { seq } else { self.o.seq_of(seq, self.fr.ty(iter.as_ref().unwrap().1)) };
                            let x = self.o.element(seq, i);
                            if self.o.memory.on {
                                let of = self.fr.subst(b.pats[*pat].ty);
                                self.plainly(true, |s| {
                                    s.trust_pointers(x, of);
                                    s.only_lent(x, of);
                                });
                            }
                            let pl = place.as_ref().map(|p| p.then(Proj::Index(i)));
                            let c = self.o.pattern(&mut self.fr, *pat, x, if mode == Mode::Mut { pl.as_ref() } else { None });
                            self.assume(c);
                        }
                    }
                    None => {
                        done = Some(self.exit(&cells, JUNK));
                        let (_, it, _, _, given) = iter.as_ref().unwrap();
                        if self.guarded && self.o.sh.fails_unseen(self.fr.def, b, e) {
                            self.leaves_by_a_callback(e);
                        }
                        if let (true, IterSource::Next { .. }) = (self.guarded, source) {
                            let v = match place {
                                Some(p) => self.o.read(&self.fr, p),
                                None => *given,
                            };
                            self.owe(v, self.fr.ty(*it), b.exprs[*it].span, When::Passed, sym::EMPTY);
                        }
                        let x = match self.items.get(&iter.as_ref().unwrap().4).cloned() {
                            Some(i) => self.item(&i).0,
                            None => self.o.fresh(self.fr.subst(b.pats[*pat].ty), sym::EMPTY),
                        };
                        let from = match place {
                            Some(p) => self.o.read(&self.fr, p),
                            None => *given,
                        };
                        let of = self.fr.subst(b.pats[*pat].ty);
                        self.o.takes_over(x, of, &[from]);
                        self.o.seen_in(x, from);
                        self.flush();
                        self.trust(x, self.fr.subst(b.pats[*pat].ty));
                        let c = self.o.pattern(&mut self.fr, *pat, x, None);
                        self.assume(c);
                        if let (IterSource::Next { .. }, Some(p)) = (source, place) {
                            let t = self.fr.ty(iter.as_ref().unwrap().1);
                            let n = self.o.fresh(t, sym::EMPTY);
                            self.o.takes_over(n, t, &[from]);
                            self.write(p, n, b.exprs[*it].span);
                            self.trust(n, t);
                        }
                        self.flush();
                    }
                }
            }
            _ => {}
        }
        if !self.dead {
            self.ex(spec.1);
            if !self.dead {
                self.back_edge(self.targets.len() - 1);
            }
        }
        self.dead = false;
        self.undo(mark);
        let t = self.targets.pop().unwrap();
        self.loops[index].obligations.1 = self.obligations.len() as u32;
        self.loops[index].inner = self.loops.len() as u32;
        self.loops[index].growth = growth(&mut self.o.ar, &self.loops[index], &self.loops[index + 1..]);
        let from = self.loops[index].obligations.0 as usize;
        hints.extend(self.obligations[from..].iter().filter(|o| matches!(o.why, Why::Check(..))).map(|o| o.goal).take(12));
        self.loops[index].hints = hints;
        self.loops[index].wanted = self.obligations[from..].iter().filter(|o| matches!(o.why, Why::Requires { .. } | Why::Checked(_) | Why::Assert(_) | Why::Preserved(_))).map(|o| o.goal).take(8).collect();
        let mut exits = t.exits;
        if let Some(mut d) = done {
            d.value = self.o.unit();
            exits.push(d);
        }
        self.goes_on_at(top);
        let Some(at) = skipped else { return self.merge(top, exits) };
        let mut both = vec![];
        let ran = self.merge(top, exits);
        let delta = self.undo(outer);
        if !std::mem::take(&mut self.dead) {
            both.push(Exit { cond: self.o.ar.sym(K::BOOL, sym::EMPTY), at: self.leaves_from(), delta, value: ran, plain: false });
        }
        let value = self.o.unit();
        both.push(Exit { cond: Arena::TRUE, at, delta: vec![], value, plain: false });
        self.merge(base, both)
    }
}

pub fn model_of(t: Ty) -> DefId {
    if let TyKind::Fn(f) = t.kind() { f.like } else { DefId::NONE }
}
