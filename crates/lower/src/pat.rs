use crate::consts::Known;
use crate::expr::latin;
use crate::fx::*;
use crate::layout::*;
use crate::ssa::*;
use dream_base::{FxHashMap, Symbol};
use dream_ir::{BinOp as B, Cc, Hint, Inst, Mem, TrapCode, Type, Value};
use dream_thir::*;
use std::collections::VecDeque;
use std::rc::Rc;

const FEW_TEXTS: usize = 3;
const MANY_RANGES: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Step {
    Field(u32),
    Variant(u32, u32),
    Error(u32),
    Elem(u32),
    Back(u32),
    Through,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Test {
    Variant(u32),
    Among(Tys),
    Int(i128),
    Range(i128, i128),
    Float(u64),
    FloatRange(u64, u64, bool),
    Str(Symbol),
    Bytes(Symbol),
    Len { min: u32, exact: bool },
}

const MOST_WAYS: usize = 64;

#[derive(Clone, Debug)]
struct Row {
    tests: Vec<(u32, PatId)>,
    choices: Vec<PatId>,
    arm: u32,
}

struct Paths {
    list: Vec<Option<(Place, Lay)>>,
    lays: Vec<Lay>,
    index: FxHashMap<(u32, Step), u32>,
}

struct Leaf {
    join: JoinId,
    choices: Vec<PatId>,
    arm: u32,
}

struct Match<'m> {
    paths: Paths,
    guards: &'m [ExprId],
    pats: &'m [PatId],
    root: (Place, Lay),
    leaves: Vec<Leaf>,
    leaves_of: FxHashMap<u32, Vec<u32>>,
    base: BaseMark,
    fail: Option<JoinId>,
    bound: Vec<Vec<Shared>>,
    room: usize,
}

#[derive(Clone)]
struct Shared {
    local: LocalId,
    lay: Lay,
    vars: Place,
    shown: bool,
}

struct Twins {
    variants: Vec<(u32, u32)>,
    otherwise: u32,
}

impl<'a, 'c: 'a> Fx<'a, 'c> {
    pub fn iter_pattern(&self, p: PatId) -> bool {
        matches!(self.body().pats[p].kind, PatKind::IterSeq { .. })
    }

    pub fn match_arms(&mut self, p: Place, l: Lay, arms: dream_base::List<Arm>, rl: Lay, dst: Option<Addr>, mode: Mode, moved: bool, ours: Option<u32>) -> Place {
        let body = self.body();
        let arms = &body.arms[arms];
        arms.iter().for_each(|a| self.open_rests(a.pat, ours));
        let keeps_ways = std::mem::replace(&mut self.keeps_next_ways, false);
        let ignores_errors = std::mem::take(&mut self.ignores_errors);
        if let Some(most) = arms.iter().filter_map(|a| self.longest(a.pat)).max() {
            return self.match_items(p, l, arms, most, rl, dst);
        }
        let p = self.settle(p, l);
        let p = if mode != Mode::Mut && l.ssa && !l.zero() && matches!(p, Place::Mem(_)) && l.n() <= 2 { Place::Val(self.read(p, l)) } else { p };
        let end = self.b.join(Self::merge_args(rl));
        let pats: Vec<PatId> = arms.iter().map(|a| a.pat).collect();
        let guards: Vec<ExprId> = arms.iter().map(|a| a.guard).collect();
        let keeps = std::mem::replace(&mut self.b.keeps_ways, keeps_ways);
        let (leaves, bound) = match self.twins(l, arms) {
            Some(twins) => (self.decide_twins(p, l, &twins), vec![vec![]; arms.len()]),
            None => self.decide(p, l, &pats, &guards, None),
        };
        self.b.keeps_ways = keeps;
        let names = self.frames[self.fr].names.len();
        let mut of_arm: Vec<Vec<&Leaf>> = vec![vec![]; arms.len()];
        leaves.iter().for_each(|x| of_arm[x.arm as usize].push(x));
        for ((a, mine), bound) in arms.iter().zip(&of_arm).zip(bound) {
            let asked = self.awaited_in(a.guard);
            match mine[..] {
                [] => {
                    self.forget_awaited(&asked);
                    continue;
                }
                [one] => {
                    self.b.seal(one.join);
                    if self.b.dead() {
                        self.forget_awaited(&asked);
                        continue;
                    }
                    self.bind(a.pat, p, l, moved, &one.choices);
                    self.note_emptied(a.pat);
                    self.drop_unbound(ours, a.pat, p, l, &one.choices);
                    if ignores_errors {
                        self.tell_ignored_error(a.pat, p, l, &one.choices);
                    }
                }
                _ => self.bind_shared(a.pat, p, l, moved, ours, mine),
            }
            if !self.b.dead() {
                self.take_shared(bound);
            }
            let mut owned = if self.b.dead() { vec![] } else { self.dying(a.pat) };
            if self.b.dead() {
                self.forget_awaited(&asked);
            } else {
                owned.extend(asked);
            }
            let r = self.while_owned(owned, rl, dst, |s, d| s.arm(a.body, d));
            self.frames[self.fr].names.truncate(names);
            self.deliver(end, r, rl, dst);
        }
        self.collect(end, dst)
    }

    pub fn error_of_case(&mut self, pat: PatId, ty: Ty, p: Place, l: Lay) -> (Place, Lay) {
        match self.test_of(pat, l) {
            Test::Variant(v) => self.variant_field(p, l, v, 0),
            _ => {
                let few = self.mono(ty);
                let few = self.lay(few);
                (self.narrow_errors(p, l, few), few)
            }
        }
    }

    fn arm(&mut self, e: ExprId, dst: Option<Addr>) -> Place {
        let loose = self.loose.len();
        let r = self.eval(e, dst);
        self.loose.truncate(loose);
        r
    }

    fn twins(&mut self, l: Lay, arms: &[Arm]) -> Option<Twins> {
        let (last, pairs) = arms.split_last().filter(|(_, pairs)| pairs.len() > 1)?;
        let (TyKind::Tuple(_), Kind::Struct(sides)) = (l.ty.kind(), &l.kind) else { return None };
        let [x, y] = &sides[..] else { return None };
        let (x, y) = (self.see_through(x.lay), self.see_through(y.lay));
        let plain = matches!(&x.kind, Kind::Enum { tag: Tag::Direct { .. }, .. });
        let b = self.body();
        if !plain || x.ty != y.ty || last.guard.is_some() || !matches!(b.pats[last.pat].kind, PatKind::Wild) {
            return None;
        }
        let variant = |p: PatId| match b.pats[p].kind {
            PatKind::Variant { variant, fields } if b.field_pats[fields].iter().all(|(_, s)| matches!(b.pats[*s].kind, PatKind::Wild) || matches!(b.pats[*s].kind, PatKind::Bind { sub, .. } if sub.is_none())) => Some(variant),
            _ => None,
        };
        let mut seen = dream_base::FxHashSet::default();
        let mut variants = Vec::with_capacity(pairs.len());
        let mut constants: Vec<(bool, u32)> = vec![];
        for (i, a) in pairs.iter().enumerate() {
            let PatKind::Tuple(both) = b.pats[a.pat].kind else { return None };
            let [p, q] = b.pat_lists[both] else { return None };
            let v = variant(p).filter(|v| a.guard.is_none() && variant(q) == Some(*v) && seen.insert(*v))?;
            let shown = match b.exprs[a.body].kind {
                ExprKind::Bool(c) => constants.iter().find(|x| x.0 == c).map(|x| x.1).unwrap_or_else(|| {
                    constants.push((c, i as u32));
                    i as u32
                }),
                _ => i as u32,
            };
            variants.push((v, shown));
        }
        Some(Twins { variants, otherwise: pairs.len() as u32 })
    }
    fn decide_twins(&mut self, p: Place, l: Lay, twins: &Twins) -> Vec<Leaf> {
        let base = self.b.base();
        let mut joins: Vec<Option<JoinId>> = vec![None; twins.otherwise as usize + 1];
        let mut join = |fx: &mut Self, arm: u32| *joins[arm as usize].get_or_insert_with(|| fx.b.join_at(0, &base));
        let other = join(self, twins.otherwise);
        let ((px, lx), (py, ly)) = (self.field(p, l, 0), self.field(p, l, 1));
        let ((px, lx), (py, ly)) = (self.through(px, lx), self.through(py, ly));
        let (px, py) = (self.settle(px, lx), self.settle(py, ly));
        let (x, y) = (self.tag_of(px, lx), self.tag_of(py, ly));
        let same = self.b.cmp(Cc::Eq, x, y);
        let alike = self.b.join(0);
        self.b.branch(same, alike, other, Hint::None);
        self.b.seal(alike);
        let cases: Vec<(u32, JoinId)> = twins.variants.iter().map(|(v, arm)| (*v, join(self, *arm))).collect();
        let Kind::Enum { variants, .. } = &lx.kind else { unreachable!() };
        let live = |v: u32| !variants[v as usize].absent;
        let is_whole = cases.iter().filter(|c| live(c.0)).count() == (0..variants.len() as u32).filter(|v| live(*v)).count();
        let rest = if is_whole {
            let mut counts: FxHashMap<u32, usize> = FxHashMap::default();
            cases.iter().filter(|c| live(c.0)).for_each(|c| *counts.entry(c.1.0).or_default() += 1);
            counts.into_iter().max_by_key(|(j, n)| (*n, *j)).map_or(other, |x| JoinId(x.0))
        } else {
            other
        };
        let cases: Vec<(u32, JoinId)> = cases.into_iter().filter(|c| c.1 != rest).collect();
        if cases.is_empty() {
            self.b.goto(rest, &[]);
        } else {
            self.switch_variant(px, lx, &cases, Some(rest));
        }
        self.b.done_with(base);
        joins.into_iter().enumerate().filter_map(|(arm, j)| Some(Leaf { join: j?, choices: vec![], arm: arm as u32 })).collect()
    }

    fn bind_shared(&mut self, pat: PatId, p: Place, l: Lay, moved: bool, ours: Option<u32>, leaves: &[&Leaf]) {
        let mut locals = vec![];
        self.pattern_locals(pat, &mut locals);
        if let Some(first) = leaves.first() {
            self.b.rewind_to(first.join);
        }
        let shared = self.share(&locals);
        let base = self.b.base();
        let end = self.b.join_at(0, &base);
        self.b.done_with(base);
        for x in leaves {
            self.b.seal(x.join);
            if self.b.dead() {
                continue;
            }
            self.bind(pat, p, l, moved, &x.choices);
            self.note_emptied(pat);
            self.drop_unbound(ours, pat, p, l, &x.choices);
            self.set_shared(&shared);
            self.b.goto(end, &[]);
        }
        self.b.seal(end);
        self.take_shared(shared);
    }
    fn share(&mut self, locals: &[LocalId]) -> Vec<Shared> {
        let mut shared = vec![];
        for x in locals {
            let t = self.body().locals[*x].ty;
            let t = self.mono(t);
            let lay = self.lay(t);
            let shown = !lay.ssa || self.body().locals[*x].kind == LocalKind::MutBorrow && !lay.zero();
            let vars = if shown { Place::Vars(self.b.new_var(self.b.pointer(), Value::NONE)) } else { self.new_vars(lay, &[]) };
            shared.push(Shared { local: *x, lay, vars, shown });
        }
        shared
    }
    fn set_shared(&mut self, shared: &[Shared]) {
        for x in shared {
            let b = self.bind_of(x.local);
            match (x.shown, b.place, x.vars) {
                (false, place, vars) => {
                    let v = self.read(place, b.lay);
                    self.write(vars, x.lay, &v);
                }
                (true, Place::Mem(a), Place::Vars(v)) => {
                    let q = self.pointer(a);
                    self.b.set(v, q);
                }
                _ if self.b.dead() => {}
                _ => self.start_over_in_memory(),
            }
        }
    }
    fn take_shared(&mut self, shared: Vec<Shared>) {
        for Shared { local, lay, vars, shown } in shared {
            let place = match vars {
                Place::Vars(v) if shown => Place::Mem(Addr::ptr(self.b.get(v))),
                _ if self.body().locals[local].mutable => vars,
                _ => Place::Val(self.read(vars, lay)),
            };
            self.set_bind(local, place, lay);
        }
    }
    fn guard_locals(&self, e: ExprId, out: &mut Vec<LocalId>) {
        if e.is_none() {
            return;
        }
        match self.kind(e) {
            ExprKind::Logic(LogicOp::And, a, b) => {
                self.guard_locals(a, out);
                self.guard_locals(b, out);
            }
            ExprKind::Is(_, _, p) => self.pattern_locals(p, out),
            _ => {}
        }
    }
    pub fn pattern_locals(&self, p: PatId, out: &mut Vec<LocalId>) {
        locals_of(self.body(), p, out)
    }

    fn test_items(&mut self, g: &(Vec<Place>, Lay, Value), pat: PatId, yes: JoinId, no: JoinId) {
        let body = self.body();
        match body.pats[pat].kind {
            PatKind::Wild => self.let_go_of_items(&g.0, g.1, g.2),
            PatKind::IterSeq { items, .. } => {
                let want = self.b.size(items.len as i64);
                let c = self.b.cmp(Cc::Eq, g.2, want);
                let mut next = self.b.join(0);
                self.b.branch(c, next, no, Hint::None);
                for (item, slot) in body.pat_lists[items].iter().zip(&g.0) {
                    self.b.seal(next);
                    next = self.b.join(0);
                    self.test_pattern(*slot, g.1, *item, next, no, true, None);
                }
                self.b.seal(next);
                let ours = self.holds_parts(g.1);
                let ours = self.here_if(ours);
                for (item, slot) in body.pat_lists[items].iter().zip(&g.0) {
                    self.drop_unbound(ours, *item, *slot, g.1, &[]);
                }
            }
            PatKind::Or(alts) if body.pat_lists[alts].iter().all(|a| self.binds_nothing(*a)) => {
                for a in &body.pat_lists[alts] {
                    let other = self.b.join(0);
                    self.test_items(g, *a, yes, other);
                    self.b.seal(other);
                }
                return self.b.goto(no, &[]);
            }
            _ => self.unsupported("this pattern over an iterator"),
        }
        self.b.goto(yes, &[]);
    }
    fn longest(&self, pat: PatId) -> Option<u32> {
        match self.body().pats[pat].kind {
            PatKind::IterSeq { items, .. } => Some(items.len),
            PatKind::Or(alts) => self.body().pat_lists[alts].iter().filter_map(|a| self.longest(*a)).max(),
            _ => None,
        }
    }
    fn match_items(&mut self, p: Place, l: Lay, arms: &'a [Arm], most: u32, rl: Lay, dst: Option<Addr>) -> Place {
        let end = self.b.join(Self::merge_args(rl));
        if let Some(g) = self.gather(p, l, most) {
            let names = self.frames[self.fr].names.len();
            for a in arms {
                self.await_held(a.guard);
                let asked = self.awaited_in(a.guard);
                let (yes, no) = (self.b.join(0), self.b.join(0));
                self.test_items(&g, a.pat, yes, no);
                self.b.seal(yes);
                if a.guard.is_some() && !self.b.dead() {
                    let go = self.b.join(0);
                    self.cond(a.guard, go, no);
                    self.b.seal(go);
                }
                self.forget_awaited(if self.b.dead() { &asked } else { &[] });
                let mut owned = self.dying(a.pat);
                owned.extend(asked);
                let r = self.while_owned(owned, rl, dst, |s, d| s.arm(a.body, d));
                self.frames[self.fr].names.truncate(names);
                self.deliver(end, r, rl, dst);
                self.b.seal(no);
            }
            if !self.b.dead() {
                self.b.trap(TrapCode::Unreachable);
            }
        }
        self.collect(end, dst)
    }

    pub fn test_pattern(&mut self, p: Place, l: Lay, pat: PatId, yes: JoinId, no: JoinId, moved: bool, ours: Option<u32>) {
        if self.b.dead() {
            return;
        }
        if let PatKind::IterSeq { items, .. } = self.body().pats[pat].kind {
            let Some(g) = self.gather(p, l, items.len) else { return };
            let missed = self.b.join(0);
            self.test_items(&g, pat, yes, missed);
            self.b.seal(missed);
            self.let_go_of_items(&g.0, g.1, g.2);
            return self.b.goto(no, &[]);
        }
        let p = self.settle(p, l);
        let missed = if ours.is_some() { self.b.join(0) } else { no };
        let (leaves, _) = self.decide(p, l, &[pat], &[ExprId::NONE], Some(missed));
        match &leaves[..] {
            [] => {}
            [one] => {
                self.b.seal(one.join);
                if !self.b.dead() {
                    self.bind(pat, p, l, moved, &one.choices);
                    self.note_emptied(pat);
                    self.drop_unbound(ours, pat, p, l, &one.choices);
                }
            }
            many => {
                let refs: Vec<&Leaf> = many.iter().collect();
                self.bind_shared(pat, p, l, moved, ours, &refs);
            }
        }
        self.b.goto(yes, &[]);
        if ours.is_some() {
            self.b.seal(missed);
            self.beside(ours, |s| s.dispose_of_whole(p, l));
            self.b.goto(no, &[]);
        }
    }

    fn decide(&mut self, p: Place, l: Lay, pats: &[PatId], guards: &[ExprId], fail: Option<JoinId>) -> (Vec<Leaf>, Vec<Vec<Shared>>) {
        let mut bound = vec![];
        for g in guards {
            let mut locals = vec![];
            self.guard_locals(*g, &mut locals);
            self.await_held(*g);
            bound.push(self.share(&locals));
        }
        let base = self.b.base();
        let mut m = Match {
            paths: Paths { list: vec![Some((p, l))], lays: vec![l], index: FxHashMap::default() },
            guards,
            pats,
            root: (p, l),
            leaves: vec![],
            leaves_of: FxHashMap::default(),
            base,
            fail,
            bound,
            room: 0,
        };
        let mut rows = vec![];
        for (i, p) in pats.iter().enumerate() {
            let ways = if guards[i].is_none() || self.body().decides(*p) { None } else { self.body().ways(*p, MOST_WAYS) };
            for choices in ways.unwrap_or_else(|| vec![vec![]]) {
                self.expand(&mut m, Row { tests: vec![(0, *p)], choices, arm: i as u32 }, &mut rows);
            }
        }
        m.room = 8 * rows.iter().map(|r| r.tests.len() + 1).sum::<usize>() + 64;
        self.tree(&mut m, rows);
        self.b.done_with(m.base);
        (m.leaves, m.bound)
    }

    fn step(&mut self, m: &mut Match, from: u32, s: Step) -> u32 {
        if let Some(i) = m.paths.index.get(&(from, s)) {
            return *i;
        }
        let l = m.paths.lays[from as usize];
        let lay = match s {
            Step::Field(i) => l.fields()[i as usize].lay,
            Step::Variant(v, i) => l.variant(v).fields[i as usize].lay,
            Step::Error(v) => l.variant(v).fields[0].lay,
            Step::Elem(_) | Step::Back(_) => self.element_layout(l),
            Step::Through => self.see_through(l),
        };
        m.paths.lays.push(lay);
        m.paths.list.push(None);
        let id = m.paths.lays.len() as u32 - 1;
        m.paths.index.insert((from, s), id);
        id
    }
    fn see_through(&mut self, l: Lay) -> Lay {
        match l.ty.kind() {
            TyKind::View(t) | TyKind::MutRef(t) => {
                let i = self.lay(t);
                self.see_through(i)
            }
            _ => l,
        }
    }
    pub fn element_layout(&mut self, l: Lay) -> Lay {
        match (&l.kind, l.ty.kind()) {
            (Kind::Array { elem, .. }, _) => elem,
            (_, TyKind::Slice(t)) => self.lay(t),
            (_, TyKind::Str) => self.lay(Ty::U8),
            (_, TyKind::Adt(d, a)) if d == self.cx.lang.vec => self.lay(a[0]),
            _ => panic!("{} has no elements", self.cx.p.ty_str(l.ty)),
        }
    }
    fn at_path(&mut self, m: &Match, id: u32) -> (Place, Lay) {
        if let Some(p) = m.paths.list[id as usize] {
            return p;
        }
        let (from, s) = *m.paths.index.iter().find(|(_, v)| **v == id).unwrap().0;
        let (p, l) = self.at_path(m, from);
        self.apply(p, l, s)
    }
    fn element_at_any_address(&mut self, p: Place, l: Lay, s: Step) -> Option<(Place, Lay)> {
        let (Place::Mem(a), Kind::Array { elem, count }) = (p, &l.kind) else { return None };
        let k = match s {
            Step::Elem(i) => i as u64,
            Step::Back(i) => count - 1 - i as u64,
            _ => return None,
        };
        if !a.loose {
            return None;
        }
        let el = self.solid(elem);
        let off = i32::try_from(a.off as i128 + k as i128 * el.size as i128).ok().filter(|o| *o <= i32::MAX - el.size as i32)?;
        Some((Place::Mem(Addr { off, temp: false, header: false, refilled: false, ..a }), el))
    }
    pub fn apply(&mut self, p: Place, l: Lay, s: Step) -> (Place, Lay) {
        if let Some(part) = self.element_at_any_address(p, l, s) {
            return part;
        }
        match s {
            Step::Field(i) => self.field(p, l, i),
            Step::Variant(v, i) => self.variant_field(p, l, v, i),
            Step::Error(v) => self.variant_field(p, l, v, 0),
            Step::Through => self.through(p, l),
            Step::Elem(i) => {
                let (ptr, _, el) = self.elements(p, l);
                let i = self.b.size(i as i64);
                (Place::Mem(self.elem_addr(ptr, i, el)), el)
            }
            Step::Back(i) => {
                let (ptr, n, el) = self.elements(p, l);
                let k = self.b.size(i as i64 + 1);
                let i = self.b.bin(B::Sub, n, k);
                (Place::Mem(self.elem_addr(ptr, i, el)), el)
            }
        }
    }

    fn expand(&mut self, m: &mut Match, mut row: Row, out: &mut Vec<Row>) {
        let b = self.body();
        let mut i = 0;
        while i < row.tests.len() {
            let (path, pat) = row.tests[i];
            let l = m.paths.lays[path as usize];
            if matches!(l.ty.kind(), TyKind::View(_) | TyKind::MutRef(_)) && !matches!(b.pats[pat].kind, PatKind::Wild | PatKind::Bind { .. }) {
                row.tests[i].0 = self.step(m, path, Step::Through);
                continue;
            }
            match b.pats[pat].kind {
                PatKind::Error => {
                    self.unsupported("this pattern");
                    return;
                }
                PatKind::Wild => {
                    row.tests.remove(i);
                }
                PatKind::Bind { sub, .. } => {
                    if sub.is_some() {
                        row.tests[i].1 = sub;
                    } else {
                        row.tests.remove(i);
                    }
                }
                PatKind::Struct { fields } => {
                    row.tests.remove(i);
                    for (k, (f, p)) in b.field_pats[fields].iter().enumerate() {
                        let s = self.step(m, path, Step::Field(*f));
                        row.tests.insert(i + k, (s, *p));
                    }
                }
                PatKind::Tuple(items) => {
                    row.tests.remove(i);
                    for (k, p) in b.pat_lists[items].iter().enumerate() {
                        let s = self.step(m, path, Step::Field(k as u32));
                        row.tests.insert(i + k, (s, *p));
                    }
                }
                PatKind::Or(alts) if let Some(a) = row.choices.iter().find(|c| b.pat_lists[alts].contains(c)) => row.tests[i].1 = *a,
                PatKind::Or(alts) => {
                    for a in &b.pat_lists[alts] {
                        let mut r = row.clone();
                        r.tests[i].1 = *a;
                        r.choices.push(*a);
                        self.expand(m, r, out);
                    }
                    return;
                }
                PatKind::ErrorCase { ty, pat } if self.mono(ty) == l.ty => row.tests[i].1 = pat,
                PatKind::ErrorCase { ty, pat } => {
                    let TyKind::ErrorSet(set) = l.ty.kind() else { panic!("error case on {:?}", l.ty) };
                    if !self.errors_of(ty).iter().any(|t| set.contains(t)) {
                        return;
                    }
                    if set.len() == 1 {
                        row.tests[i] = (self.step(m, path, Step::Error(0)), pat);
                    } else {
                        i += 1;
                    }
                }
                PatKind::Variant { variant, .. } if l.variant(variant).absent => return,
                _ => i += 1,
            }
        }
        out.push(row);
    }

    fn errors_of(&mut self, ty: Ty) -> Tys {
        let TyKind::ErrorSet(ts) = Ty::error_set(&[self.mono(ty)]).kind() else { unreachable!() };
        ts
    }
    fn test_of(&mut self, pat: PatId, l: Lay) -> Test {
        let b = self.body();
        match b.pats[pat].kind {
            PatKind::Variant { variant, .. } => Test::Variant(variant),
            PatKind::ErrorCase { ty, .. } => {
                let TyKind::ErrorSet(set) = l.ty.kind() else { panic!("error case on {:?}", l.ty) };
                match self.errors_of(ty) {
                    [one] => Test::Variant(set.iter().position(|t| t == one).expect("error case is not in the set") as u32),
                    several => Test::Among(several),
                }
            }
            PatKind::Lit(e) => {
                if let ExprKind::Bytes(s) = b.exprs[e].kind {
                    return Test::Bytes(s);
                }
                match self.constant_in_a_pattern(e) {
                    Some(Known::Int(v)) => Test::Int(v),
                    Some(Known::Float(f)) => Test::Float(f.to_bits()),
                    Some(Known::Str(s)) => Test::Str(s),
                    None => {
                        self.unknown_constant();
                        Test::Int(0)
                    }
                }
            }
            PatKind::Range { lo, hi, inclusive } => {
                if crate::half::float_of(l.ty).is_some() {
                    let lo = if lo.is_some() { self.float_bound(lo) } else { f64::NEG_INFINITY };
                    let hi = if hi.is_some() { self.float_bound(hi) } else { f64::INFINITY };
                    return Test::FloatRange(lo.to_bits(), hi.to_bits(), inclusive);
                }
                let lo = if lo.is_some() { self.bound(lo) } else { i128::MIN };
                let hi = match hi.some().map(|h| self.bound(h)) {
                    Some(h) if inclusive => h,
                    Some(h) => h - 1,
                    None => i128::MAX,
                };
                Test::Range(lo, hi)
            }
            PatKind::Seq { before, has_rest, after, .. } => Test::Len { min: (before.len + after.len), exact: !has_rest },
            _ => {
                self.unsupported("this pattern here");
                Test::Int(0)
            }
        }
    }
    fn bound(&mut self, e: ExprId) -> i128 {
        if let Some(Known::Int(v)) = self.constant_in_a_pattern(e) {
            return v;
        }
        self.unknown_constant();
        0
    }
    fn float_bound(&mut self, e: ExprId) -> f64 {
        if let Some(Known::Float(v)) = self.constant_in_a_pattern(e) {
            return v;
        }
        self.unknown_constant();
        0.0
    }
    fn unknown_constant(&mut self) {
        if !self.cx.lacks_a_constant.load(std::sync::atomic::Ordering::Relaxed) {
            return self.unsupported("a pattern with this kind of constant");
        }
        self.errors += 1;
        self.b.trap(TrapCode::Unreachable);
    }
    pub fn const_float(&self, e: ExprId) -> Option<f64> {
        match self.kind(e) {
            ExprKind::Float(b) => Some(f64::from_bits(b)),
            ExprKind::Int(v) => Some(v as f64),
            ExprKind::Unary(UnOp::Neg, _, a) => self.const_float(a).map(|v| -v),
            _ => None,
        }
    }
    pub fn const_int(&self, e: ExprId) -> Option<i128> {
        if self.body().exprs[e].ty.is_float() {
            return None;
        }
        self.cx.fold(self.body(), e, self.frames[self.fr].args, 0)
    }

    fn sub_tests(&mut self, m: &mut Match, path: u32, pat: PatId) -> Vec<(u32, PatId)> {
        let b = self.body();
        match b.pats[pat].kind {
            PatKind::Variant { variant, fields } => b.field_pats[fields].iter().map(|(f, p)| (self.step(m, path, Step::Variant(variant, *f)), *p)).collect(),
            PatKind::ErrorCase { pat: inner, .. } => {
                let Test::Variant(v) = self.test_of(pat, m.paths.lays[path as usize]) else { unreachable!() };
                vec![(self.step(m, path, Step::Error(v)), inner)]
            }
            PatKind::Seq { before, after, .. } => {
                let mut out: Vec<(u32, PatId)> = b.pat_lists[before].iter().enumerate().map(|(i, p)| (self.step(m, path, Step::Elem(i as u32)), *p)).collect();
                let n = after.len;
                out.extend(b.pat_lists[after].iter().enumerate().map(|(i, p)| (self.step(m, path, Step::Back(n - 1 - i as u32)), *p)));
                out
            }
            _ => vec![],
        }
    }

    fn specialize<'r>(&mut self, m: &mut Match, rows: impl Iterator<Item = &'r Row>, path: u32, chosen: Test) -> (Vec<Row>, Vec<Row>) {
        let l = m.paths.lays[path as usize];
        let (mut yes, mut no) = (vec![], vec![]);
        for r in rows {
            let Some(k) = r.tests.iter().position(|t| t.0 == path) else {
                yes.push(r.clone());
                no.push(r.clone());
                continue;
            };
            let pat = r.tests[k].1;
            let t = self.test_of(pat, l);
            match relate(chosen, t, l) {
                Relation::Same => {
                    let mut n = r.clone();
                    n.tests.remove(k);
                    for (i, s) in self.sub_tests(m, path, pat).into_iter().enumerate() {
                        n.tests.insert(k + i, s);
                    }
                    self.expand(m, n, &mut yes);
                }
                Relation::Implied => {
                    let mut n = r.clone();
                    n.tests.remove(k);
                    yes.push(n);
                    no.push(r.clone());
                }
                Relation::Disjoint => no.push(r.clone()),
                Relation::Unknown => {
                    yes.push(r.clone());
                    no.push(r.clone());
                }
            }
        }
        (yes, no)
    }

    fn tree(&mut self, m: &mut Match, rows: Vec<Row>) {
        let mut next = Some(VecDeque::from(rows));
        while let Some(rows) = next {
            next = self.branch_on(m, rows);
        }
    }
    fn test_at(&mut self, r: &Row, path: u32, l: Lay) -> Option<Test> {
        let t = r.tests.iter().find(|t| t.0 == path)?;
        Some(self.test_of(t.1, l))
    }
    fn branch_on(&mut self, m: &mut Match, mut rows: VecDeque<Row>) -> Option<VecDeque<Row>> {
        if self.b.dead() {
            return None;
        }
        let Some(first) = rows.front() else {
            match m.fail {
                Some(j) => self.b.goto(j, &[]),
                None => self.b.unreachable(),
            }
            return None;
        };
        if first.tests.is_empty() {
            let arm = first.arm;
            let guard = m.guards[arm as usize];
            if guard.is_none() {
                let j = self.leaf(m, first);
                self.b.goto(j, &[]);
                return None;
            }
            let (yes, no) = (self.b.join(0), self.b.join(0));
            let choices = first.choices.clone();
            let names = self.frames[self.fr].names.len();
            self.bind(m.pats[arm as usize], m.root.0, m.root.1, false, &choices);
            self.cond(guard, yes, no);
            self.b.seal(yes);
            if !self.b.dead() {
                self.set_shared(&m.bound[arm as usize]);
            }
            self.frames[self.fr].names.truncate(names);
            let j = self.leaf(m, first);
            self.b.goto(j, &[]);
            self.b.seal(no);
            rows.pop_front();
            return Some(rows);
        }
        let enough = m.room >= rows.len();
        let (path, pat) = first.tests[if enough { self.pick(&rows) } else { 0 }];
        let alone = if !enough { 1 } else { rows.iter().position(|r| m.guards[r.arm as usize].is_some() && !r.tests.iter().any(|t| t.0 == path)).unwrap_or(rows.len()) };
        if alone < rows.len() {
            let few = rows.drain(..alone).collect();
            let next = self.b.join(0);
            let fail = m.fail.replace(next);
            self.tree(m, few);
            m.fail = fail;
            self.b.seal(next);
            return Some(rows);
        }
        m.room = m.room.saturating_sub(rows.len());
        let (p, l) = self.at_path(m, path);
        let p = self.settle(p, l);
        let test = self.test_of(pat, l);
        if self.b.dead() {
            return None;
        }
        match test {
            Test::Str(_) | Test::Bytes(_) => {
                let mut groups = Groups::default();
                for (i, r) in rows.iter().enumerate() {
                    match self.test_at(r, path, l) {
                        Some(Test::Str(s) | Test::Bytes(s)) => groups.add(s, i),
                        _ => groups.open.push(i),
                    }
                }
                let joins: Vec<(Symbol, JoinId)> = groups.values.iter().map(|s| (*s, self.b.join(0))).collect();
                let other = self.b.join(0);
                let is_text = matches!(test, Test::Str(_));
                let v = match l.ty.kind() {
                    TyKind::Str => {
                        let v = self.read(p, l);
                        (v[0], v[1])
                    }
                    _ => {
                        let (a, n, _) = if is_text { self.string_parts(p, l) } else { self.elements(p, l) };
                        (a, n)
                    }
                };
                let texts: Vec<Text> = joins.iter().map(|(s, j)| (if is_text { s.as_str().as_bytes().into() } else { latin(s.as_str()).into() }, *j)).collect();
                self.branch_on_text(v, &texts, other);
                for (k, (s, j)) in joins.iter().enumerate() {
                    self.b.seal(*j);
                    let (yes, _) = self.specialize(m, groups.rows(k).map(|i| &rows[i]), path, if is_text { Test::Str(*s) } else { Test::Bytes(*s) });
                    self.tree(m, yes);
                }
                self.b.seal(other);
                Some(groups.rest(rows))
            }
            Test::Range(..) if self.tests_at(&rows, path) >= MANY_RANGES => {
                if self.branch_on_ranges(m, rows.make_contiguous(), path, p, l) {
                    return None;
                }
                m.room = 0;
                Some(rows)
            }
            Test::Variant(_) | Test::Among(_) => {
                let mut groups = Groups::default();
                for (i, r) in rows.iter().enumerate() {
                    match self.test_at(r, path, l) {
                        Some(Test::Variant(v)) => groups.add(v, i),
                        Some(Test::Among(ts)) => {
                            let TyKind::ErrorSet(set) = l.ty.kind() else { unreachable!() };
                            (0..set.len()).filter(|v| ts.contains(&set[*v])).for_each(|v| groups.add(v as u32, i));
                        }
                        _ => groups.open.push(i),
                    }
                }
                let wanted = &groups.values;
                let Kind::Enum { variants, .. } = &l.kind else { panic!("variant pattern on {:?}", l.ty) };
                let live = variants.iter().filter(|v| !v.absent).count();
                let all = wanted.len() == live;
                let joins: Vec<(u32, JoinId)> = wanted.iter().map(|v| (*v, self.b.join(0))).collect();
                let other = (!all).then(|| self.b.join(0));
                self.switch_variant(p, l, &joins, other);
                for (k, (v, j)) in joins.iter().enumerate() {
                    self.b.seal(*j);
                    let (yes, _) = self.specialize(m, groups.rows(k).map(|i| &rows[i]), path, Test::Variant(*v));
                    self.tree(m, yes);
                }
                let j = other?;
                self.b.seal(j);
                rows.retain(|r| !r.tests.iter().any(|t| t.0 == path));
                Some(rows)
            }
            Test::Int(_) => {
                let mut groups = Groups::default();
                for (i, r) in rows.iter().enumerate() {
                    match self.test_at(r, path, l) {
                        Some(Test::Int(v)) => groups.add(v, i),
                        _ => groups.open.push(i),
                    }
                }
                let values = &groups.values;
                let v = self.read(p, l);
                let full = l.comps[0].ty == Type::B1 && values.len() == 2;
                let joins: Vec<(i64, JoinId)> = values.iter().map(|v| (narrow(*v, l.comps[0].ty), self.b.join(0))).collect();
                let other = (!full).then(|| self.b.join(0));
                self.b.switch(v[0], &joins, other);
                for (k, (v, (_, j))) in values.iter().zip(&joins).enumerate() {
                    self.b.seal(*j);
                    let (yes, _) = self.specialize(m, groups.rows(k).map(|i| &rows[i]), path, Test::Int(*v));
                    self.tree(m, yes);
                }
                let j = other?;
                self.b.seal(j);
                Some(groups.rest(rows))
            }
            _ => {
                let (yes, no) = (self.b.join(0), self.b.join(0));
                self.emit_test(p, l, test, yes, no);
                let (a, b) = self.specialize(m, rows.iter(), path, test);
                self.b.seal(yes);
                self.tree(m, a);
                self.b.seal(no);
                Some(b.into())
            }
        }
    }
    fn tests_at(&self, rows: &VecDeque<Row>, path: u32) -> usize {
        rows.iter().filter(|r| r.tests.iter().any(|t| t.0 == path)).count()
    }
    fn branch_on_text(&mut self, v: (Value, Value), texts: &[Text], other: JoinId) {
        if texts.len() <= FEW_TEXTS {
            for (s, yes) in texts {
                let no = self.b.join(0);
                let k = self.bytes_value(s);
                self.branch_bytes_equal(v, (k[0], k[1]), 1, *yes, no);
                self.b.seal(no);
            }
            return self.b.goto(other, &[]);
        }
        let mut lengths = Groups::default();
        texts.iter().enumerate().for_each(|(i, t)| lengths.add(t.0.len(), i));
        let joins: Vec<(i64, JoinId)> = lengths.values.iter().map(|n| (*n as i64, self.b.join(0))).collect();
        self.b.switch(v.1, &joins, Some(other));
        for ((n, j), members) in joins.iter().zip(&lengths.members) {
            self.b.seal(*j);
            let same: Vec<Text> = members.iter().map(|i| texts[*i].clone()).collect();
            self.branch_on_bytes(v.0, *n as usize, &same, other);
        }
    }
    fn branch_on_bytes(&mut self, ptr: Value, length: usize, texts: &[Text], other: JoinId) {
        if texts.len() <= FEW_TEXTS || length == 0 {
            for (s, yes) in texts {
                if length == 0 {
                    return self.b.goto(*yes, &[]);
                }
                let no = self.b.join(0);
                let k = self.bytes_value(s);
                let n = self.b.i64(length as i64);
                let same = self.b.ins(Inst::MemEq(ptr, k[0], n));
                self.b.branch(same, *yes, no, Hint::None);
                self.b.seal(no);
            }
            return self.b.goto(other, &[]);
        }
        let kinds = |at: usize| {
            let mut seen = [0u64; 4];
            texts.iter().for_each(|t| seen[t.0[at] as usize / 64] |= 1 << (t.0[at] % 64));
            seen.iter().map(|w| w.count_ones()).sum::<u32>()
        };
        let at = (0..length).max_by_key(|at| (kinds(*at), std::cmp::Reverse(*at))).unwrap();
        let mut bytes = Groups::default();
        texts.iter().enumerate().for_each(|(i, t)| bytes.add(t.0[at], i));
        let joins: Vec<(i64, JoinId)> = bytes.values.iter().map(|b| (narrow(*b as i128, Type::I8), self.b.join(0))).collect();
        let byte = self.b.load(Type::I8, ptr, at as i32, Mem::align(1));
        self.b.switch(byte, &joins, Some(other));
        for ((_, j), members) in joins.iter().zip(&bytes.members) {
            self.b.seal(*j);
            let same: Vec<Text> = members.iter().map(|i| texts[*i].clone()).collect();
            self.branch_on_bytes(ptr, length, &same, other);
        }
    }
    fn branch_on_ranges(&mut self, m: &mut Match, rows: &[Row], path: u32, p: Place, l: Lay) -> bool {
        let v = self.read(p, l)[0];
        if self.b.dead() {
            return true;
        }
        let ty = l.comps[0].ty;
        let signed = matches!(l.ty.kind(), TyKind::Int(i) if i.signed());
        let bits = ty.scalar_bits();
        let (least, most) = if signed { (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1) } else { (0, (1i128 << bits) - 1) };
        let mut covers: Vec<Option<(i128, i128)>> = Vec::with_capacity(rows.len());
        let mut starts = vec![least];
        for r in rows {
            let range = self.test_at(r, path, l).map(|t| match t {
                Test::Int(v) => (v, v),
                Test::Range(a, b) => (a.max(least), b.min(most)),
                _ => unreachable!(),
            });
            if let Some((a, b)) = range.filter(|(a, b)| a <= b) {
                starts.extend([a, b + 1].into_iter().filter(|s| (least..=most).contains(s)));
            }
            covers.push(range);
        }
        starts.sort_unstable();
        starts.dedup();
        let last = rows.iter().position(|r| r.tests.is_empty() && m.guards[r.arm as usize].is_none()).unwrap_or(rows.len());
        let mut inside: Vec<Vec<u32>> = vec![vec![]; starts.len()];
        let mut open: Vec<usize> = (0..=starts.len()).collect();
        let mut copies = m.room + 2 * starts.len();
        for (i, r) in rows.iter().enumerate().take(last + 1) {
            let (a, b) = covers[i].map_or((least, most), |r| r);
            if a > b {
                continue;
            }
            let ends = m.guards[r.arm as usize].is_none() && r.tests.iter().all(|t| t.0 == path);
            let to = starts.partition_point(|s| *s <= b);
            let mut k = find(&mut open, starts.partition_point(|s| *s < a));
            while k < to {
                if copies == 0 {
                    return false;
                }
                copies -= 1;
                inside[k].push(i as u32);
                if ends {
                    open[k] = k + 1;
                }
                k = find(&mut open, k + 1);
            }
        }
        let mut joins: FxHashMap<&[u32], JoinId> = FxHashMap::default();
        let mut order: Vec<(&[u32], JoinId)> = vec![];
        let mut parts: Vec<(i128, JoinId)> = vec![];
        for (s, list) in starts.iter().zip(&inside) {
            let j = *joins.entry(list).or_insert_with(|| {
                let j = self.b.join(0);
                order.push((list, j));
                j
            });
            if parts.last().is_none_or(|p| p.1 != j) {
                parts.push((*s, j));
            }
        }
        self.branch_between(v, ty, signed, &parts);
        for (list, j) in order {
            self.b.seal(j);
            let mut next: Vec<Row> = list.iter().map(|i| rows[*i as usize].clone()).collect();
            next.iter_mut().for_each(|r| r.tests.retain(|t| t.0 != path));
            self.tree(m, next);
        }
        true
    }
    fn branch_between(&mut self, v: Value, ty: Type, signed: bool, parts: &[(i128, JoinId)]) {
        if let [(_, j)] = parts {
            return self.b.goto(*j, &[]);
        }
        let (below, above) = parts.split_at(parts.len() / 2);
        let k = self.b.iconst(ty, narrow(above[0].0, ty));
        let c = self.b.cmp(if signed { Cc::Slt } else { Cc::Ult }, v, k);
        let side = |fx: &mut Self, p: &[(i128, JoinId)]| if let [(_, j)] = p { (*j, false) } else { (fx.b.join(0), true) };
        let (yes, no) = (side(self, below), side(self, above));
        self.b.branch(c, yes.0, no.0, Hint::None);
        for ((j, more), part) in [(yes, below), (no, above)] {
            if more {
                self.b.seal(j);
                self.branch_between(v, ty, signed, part);
            }
        }
    }
    fn pick(&self, rows: &VecDeque<Row>) -> usize {
        let first = &rows[0].tests;
        if first.len() == 1 {
            return 0;
        }
        let score = |path: u32| rows.iter().take_while(|r| r.tests.iter().any(|t| t.0 == path)).count();
        (0..first.len()).max_by_key(|i| (score(first[*i].0), std::cmp::Reverse(*i))).unwrap()
    }
    fn leaf(&mut self, m: &mut Match, r: &Row) -> JoinId {
        let mine = m.leaves_of.entry(r.arm).or_default();
        if let Some(l) = mine.iter().map(|l| &m.leaves[*l as usize]).find(|l| l.choices == r.choices) {
            return l.join;
        }
        mine.push(m.leaves.len() as u32);
        let join = self.b.join_at(0, &m.base);
        m.leaves.push(Leaf { join, choices: r.choices.clone(), arm: r.arm });
        join
    }
    fn emit_test(&mut self, p: Place, l: Lay, t: Test, yes: JoinId, no: JoinId) {
        match t {
            Test::Range(lo, hi) => {
                let v = self.read(p, l)[0];
                if self.b.dead() {
                    return;
                }
                let ty = l.comps[0].ty;
                let signed = matches!(l.ty.kind(), TyKind::Int(i) if i.signed());
                let least = if signed { -(1i128 << (ty.scalar_bits() - 1)) } else { 0 };
                let c = if lo != i128::MIN && hi != i128::MAX && hi >= lo {
                    let a = self.b.iconst(ty, narrow(lo, ty));
                    let n = self.b.iconst(ty, narrow(hi - lo, ty));
                    let d = self.b.bin(B::Sub, v, a);
                    self.b.cmp(Cc::Ule, d, n)
                } else if hi != i128::MAX && lo == i128::MIN {
                    let n = self.b.iconst(ty, narrow(hi, ty));
                    if hi < least { self.b.iconst(Type::B1, 0) } else { self.b.cmp(if signed { Cc::Sle } else { Cc::Ule }, v, n) }
                } else if hi == i128::MAX {
                    let n = self.b.iconst(ty, narrow(lo, ty));
                    self.b.cmp(if signed { Cc::Sge } else { Cc::Uge }, v, n)
                } else {
                    self.b.iconst(Type::B1, 0)
                };
                self.b.branch(c, yes, no, Hint::None);
            }
            Test::Float(f) => {
                let v = self.read(p, l)[0];
                let v = self.from_half(l.ty, v);
                let k = self.bound_beside(l, v, f);
                let c = self.b.ins(Inst::Fcmp(dream_ir::Fcc::Eq, v, k));
                self.b.branch(c, yes, no, Hint::None);
            }
            Test::FloatRange(lo, hi, inclusive) => {
                let v = self.read(p, l)[0];
                let v = self.from_half(l.ty, v);
                let a = self.bound_beside(l, v, lo);
                let b = self.bound_beside(l, v, hi);
                let x = self.b.ins(Inst::Fcmp(dream_ir::Fcc::Ge, v, a));
                let y = self.b.ins(Inst::Fcmp(if inclusive { dream_ir::Fcc::Le } else { dream_ir::Fcc::Lt }, v, b));
                let c = self.b.bin(B::And, x, y);
                self.b.branch(c, yes, no, Hint::None);
            }
            Test::Len { min, exact } => {
                let n = self.length(p, l);
                let k = self.b.size(min as i64);
                let c = self.b.cmp(if exact { Cc::Eq } else { Cc::Uge }, n, k);
                self.b.branch(c, yes, no, Hint::None);
            }
            Test::Variant(_) | Test::Among(_) | Test::Int(_) | Test::Str(_) | Test::Bytes(_) => unreachable!(),
        }
    }
    fn bound_beside(&mut self, l: Lay, v: Value, bits: u64) -> Value {
        if self.b.dead() {
            return Value::NONE;
        }
        let ty = self.b.ty(v);
        let near = crate::half::float_of(l.ty).map_or(f64::from_bits(bits), |f| f.nearest(f64::from_bits(bits)));
        self.b.fconst(ty, if ty == Type::F32 { (near as f32).to_bits() as u64 } else { near.to_bits() })
    }
    fn string_parts(&mut self, p: Place, l: Lay) -> (Value, Value, Lay) {
        let (p, l) = self.field(p, l, 0);
        self.elements(p, l)
    }

    pub fn bind(&mut self, pat: PatId, p: Place, l: Lay, moved: bool, choices: &[PatId]) {
        if self.b.dead() {
            return;
        }
        let b = self.body();
        let kind = b.pats[pat].kind;
        let (p, l) = if matches!(kind, PatKind::Wild | PatKind::Bind { .. } | PatKind::Lit(_) | PatKind::Range { .. }) || matches!(p, Place::Known(_)) { (p, l) } else { self.through(p, l) };
        match kind {
            PatKind::Bind { local, sub } => {
                let t = b.locals[local].ty;
                let t = self.mono(t);
                let want = self.lay(t);
                let q = if matches!(p, Place::Known(_)) { p } else { self.fit(p, l, want) };
                if self.frames[self.fr].info.loops > 0 && matches!(q, Place::Val(_) | Place::Vars(_)) && matches!(want.ty.kind(), TyKind::Slice(_) | TyKind::Str) {
                    let (ptr, n, el) = self.elements(q, want);
                    self.assume_mapped(ptr, n, el);
                }
                self.declare(local, q, if matches!(q, Place::Known(_)) { l } else { want }, moved);
                self.note_bound(local);
                self.name_what_a_call_gives(local);
                if sub.is_some() {
                    self.bind(sub, p, l, moved, choices);
                }
            }
            PatKind::Struct { fields } => {
                for (f, s) in &b.field_pats[fields] {
                    if !self.binds_nothing(*s) {
                        let (q, ql) = self.field(p, l, *f);
                        self.bind(*s, q, ql, moved, choices);
                    }
                }
            }
            PatKind::Tuple(items) => {
                let p = self.settle(p, l);
                for (i, s) in b.pat_lists[items].iter().enumerate() {
                    if !self.binds_nothing(*s) {
                        let (q, ql) = self.field(p, l, i as u32);
                        self.bind(*s, q, ql, moved, choices);
                    }
                }
            }
            PatKind::Variant { variant, fields } => {
                for (f, s) in &b.field_pats[fields] {
                    if !self.binds_nothing(*s) {
                        let (q, ql) = self.variant_field(p, l, variant, *f);
                        self.bind(*s, q, ql, moved, choices);
                    }
                }
            }
            PatKind::ErrorCase { ty, pat: s } if self.mono(ty) == l.ty => self.bind(s, p, l, moved, choices),
            PatKind::ErrorCase { ty, pat: s } => {
                if !self.binds_nothing(s) {
                    let (q, ql) = self.error_of_case(pat, ty, p, l);
                    self.bind(s, q, ql, moved, choices);
                }
            }
            PatKind::Seq { before, rest, has_rest, after } => {
                for (i, s) in b.pat_lists[before].iter().enumerate() {
                    if !self.binds_nothing(*s) {
                        let (q, ql) = self.apply(p, l, Step::Elem(i as u32));
                        self.bind(*s, q, ql, false, choices);
                    }
                }
                for (i, s) in b.pat_lists[after].iter().enumerate() {
                    if !self.binds_nothing(*s) {
                        let (q, ql) = self.apply(p, l, Step::Back(after.len - 1 - i as u32));
                        self.bind(*s, q, ql, false, choices);
                    }
                }
                if has_rest && rest.is_some() && !self.binds_nothing(rest) {
                    let (ptr, n, el) = self.elements(p, l);
                    let k = self.b.size(before.len as i64);
                    let a = self.elem_addr(ptr, k, el);
                    let t = self.mono(b.pats[rest].ty);
                    let rl = self.lay(t);
                    let part = if let Kind::Array { .. } = rl.kind {
                        if rl.ssa { Self::unit() } else { Place::Mem(a) }
                    } else {
                        let q = self.pointer(a);
                        let used = self.b.size((before.len + after.len) as i64);
                        let len = self.b.bin(B::Sub, n, used);
                        Place::Val(self.pair(q, len))
                    };
                    self.bind(rest, part, rl, false, choices);
                }
            }
            PatKind::Or(alts) => {
                let alts = &b.pat_lists[alts];
                match choices.iter().find(|c| alts.contains(c)) {
                    Some(c) => self.bind(*c, p, l, moved, choices),
                    None if alts.iter().all(|a| self.binds_nothing(*a)) => {}
                    None => self.unsupported("bindings in this alternative pattern"),
                }
            }
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {}
            PatKind::IterSeq { .. } => unreachable!("sequence patterns over iterators are tested item by item"),
        }
    }
    pub fn names_nothing(&self, p: PatId) -> bool {
        let b = self.body();
        let all = |l: dream_base::List<PatId>| b.pat_lists[l].iter().all(|p| self.names_nothing(*p));
        let each = |l: dream_base::List<(u32, PatId)>| b.field_pats[l].iter().all(|f| self.names_nothing(f.1));
        match b.pats[p].kind {
            PatKind::Bind { .. } => false,
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => each(fields),
            PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => all(l),
            PatKind::ErrorCase { pat, .. } => self.names_nothing(pat),
            PatKind::Seq { before, rest, after, .. } => all(before) && all(after) && (rest.is_none() || self.names_nothing(rest)),
        }
    }
    fn binds_nothing(&self, p: PatId) -> bool {
        match self.body().pats[p].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::IterSeq { items, .. } => self.body().pat_lists[items].iter().all(|i| self.binds_nothing(*i)),
            _ => false,
        }
    }

    pub fn let_iter_seq(&mut self, pat: PatId, init: ExprId, els: ExprId) -> Place {
        self.open_rests(pat, self.here_if(true));
        let (yes, no) = (self.b.join(0), self.b.join(0));
        let l = self.lay_of(init);
        let src = self.eval(init, None);
        self.test_pattern(src, l, pat, yes, no, true, None);
        self.b.seal(no);
        self.effect(els);
        if !self.b.dead() {
            self.b.trap(TrapCode::Unreachable);
        }
        self.b.seal(yes);
        Self::unit()
    }
}

fn narrow(v: i128, t: Type) -> i64 {
    if t == Type::B1 { v as i64 & 1 } else { dream_interp::sem::sx(v as u64, t.scalar_bits()) }
}

struct Groups<V> {
    values: Vec<V>,
    index: FxHashMap<V, usize>,
    members: Vec<Vec<usize>>,
    open: Vec<usize>,
}
impl<V> Default for Groups<V> {
    fn default() -> Self {
        Groups { values: vec![], index: FxHashMap::default(), members: vec![], open: vec![] }
    }
}
impl<V: Copy + Eq + std::hash::Hash> Groups<V> {
    fn add(&mut self, v: V, row: usize) {
        let k = *self.index.entry(v).or_insert_with(|| {
            self.values.push(v);
            self.members.push(vec![]);
            self.values.len() - 1
        });
        self.members[k].push(row);
    }
    fn rest(&self, mut rows: VecDeque<Row>) -> VecDeque<Row> {
        let mut open = self.open.iter().copied().peekable();
        let mut i = 0;
        rows.retain(|_| {
            i += 1;
            open.next_if_eq(&(i - 1)).is_some()
        });
        rows
    }
    fn rows(&self, k: usize) -> impl Iterator<Item = usize> {
        let (mut a, mut b) = (self.members[k].iter().copied().peekable(), self.open.iter().copied().peekable());
        std::iter::from_fn(move || match (a.peek(), b.peek()) {
            (Some(x), Some(y)) if y < x => b.next(),
            (Some(_), _) => a.next(),
            _ => b.next(),
        })
    }
}

fn find(next: &mut [usize], k: usize) -> usize {
    let mut end = k;
    while next[end] != end {
        end = next[end];
    }
    let mut k = k;
    while k != end {
        k = std::mem::replace(&mut next[k], end);
    }
    end
}

enum Relation {
    Same,
    Implied,
    Disjoint,
    Unknown,
}
type Text = (Rc<[u8]>, JoinId);
fn fits(s: Symbol, min: u32, exact: bool) -> bool {
    let n = s.as_str().chars().count() as u32;
    n == min || n > min && !exact
}
fn relate(chosen: Test, t: Test, l: Lay) -> Relation {
    if chosen == t {
        return Relation::Same;
    }
    match (chosen, t) {
        (Test::Variant(_), Test::Variant(_)) | (Test::Int(_), Test::Int(_)) | (Test::Str(_), Test::Str(_)) | (Test::Bytes(_), Test::Bytes(_)) => Relation::Disjoint,
        (Test::Variant(v), Test::Among(ts)) => {
            let TyKind::ErrorSet(set) = l.ty.kind() else { unreachable!() };
            if ts.contains(&set[v as usize]) { Relation::Implied } else { Relation::Disjoint }
        }
        (Test::Bytes(s), Test::Len { min, exact }) | (Test::Len { min, exact }, Test::Bytes(s)) if !fits(s, min, exact) => Relation::Disjoint,
        (Test::Int(v), Test::Range(lo, hi)) => {
            if lo <= v && v <= hi { Relation::Implied } else { Relation::Disjoint }
        }
        (Test::Range(a, b), Test::Range(lo, hi)) => {
            if lo <= a && b <= hi {
                Relation::Implied
            } else if hi < a || b < lo {
                Relation::Disjoint
            } else {
                Relation::Unknown
            }
        }
        (Test::Range(a, b), Test::Int(v)) if v < a || v > b => Relation::Disjoint,
        (Test::Len { min: a, exact: true }, Test::Len { min: b, exact: true }) if a != b => Relation::Disjoint,
        _ => Relation::Unknown,
    }
}

pub fn locals_of(b: &Body, p: PatId, out: &mut Vec<LocalId>) {
    binds(b, p, &mut |l| {
        if !out.contains(&l) {
            out.push(l);
        }
        false
    });
}
pub fn binds(b: &Body, p: PatId, one: &mut impl FnMut(LocalId) -> bool) -> bool {
    match b.pats[p].kind {
        PatKind::Bind { local, sub } => one(local) || sub.is_some() && binds(b, sub, one),
        PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().any(|f| binds(b, f.1, one)),
        PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => b.pat_lists[l].iter().any(|p| binds(b, *p, one)),
        PatKind::ErrorCase { pat, .. } => binds(b, pat, one),
        PatKind::Seq { before, rest, has_rest, after } => b.pat_lists[before].iter().chain(&b.pat_lists[after]).any(|p| binds(b, *p, one)) || has_rest && rest.is_some() && binds(b, rest, one),
        PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => false,
    }
}
