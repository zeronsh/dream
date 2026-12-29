use crate::check::Checker;
use crate::flow::{self, Flows};
use crate::hides::callee_of;
use crate::props;
use crate::reach::{Found, Ways, reach};
use crate::shown::{Asked, Question, tells_by_its_body};
use crate::token::Token;
use crate::unseen::{asks_every_body, bodies_of};
use dream_base::{Diag, FxHashSet, Span};
use dream_sema::resolve::{normalize, with_supers};
use dream_thir::*;

const MOST: usize = 12;
const CALLBACKS: u8 = 1;
const OPEN_TYPES: u8 = 2;
const DEEPEST: usize = 4;

fn is_unknown(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. })
}
fn unknown_in(t: Ty, all: &mut Vec<Ty>) {
    t.any(&mut |x| {
        if is_unknown(x) && x.has(flags::PARAM) && !all.contains(&x) {
            all.push(x);
        }
        false
    });
}

fn without_what_is_open(t: Ty) -> Ty {
    match t.kind() {
        _ if !t.has(flags::PARAM) => t,
        TyKind::Param(..) | TyKind::Assoc { .. } => Ty::UNIT,
        _ => t.map(&mut without_what_is_open),
    }
}

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Kept {
    pub of: Tys,
    pub is_open: bool,
}
impl Kept {
    pub const OPEN: Kept = Kept { of: &[], is_open: true };
    pub fn is_none(self) -> bool {
        self.of.is_empty() && !self.is_open
    }
    pub fn with(self, other: Kept) -> Kept {
        if self == other || other.is_none() {
            return self;
        }
        let mut all = self.of.to_vec();
        all.extend(other.of);
        all.sort_unstable();
        all.dedup();
        if all.len() > MOST || self.is_open || other.is_open { Kept::OPEN } else { Kept { of: intern_tys(&all), is_open: false } }
    }
    pub fn only(all: &[Ty]) -> Kept {
        Kept { of: intern_tys(all), is_open: false }
    }
}

fn open_in_both(into: Ty, from: Ty) -> Vec<Ty> {
    let (mut here, mut there) = (vec![], vec![]);
    unknown_in(into, &mut here);
    unknown_in(from, &mut there);
    if here.iter().any(|t| there.contains(t)) {
        here.retain(|t| there.contains(t));
    }
    here
}
fn may_fill_by_its_type(ft: &FnTy) -> bool {
    !ft.kind.is_borrowed() && ft.params.iter().enumerate().any(|(i, q)| q.0 == Mode::Mut && q.1.has(flags::PARAM) && Origin::of(ft.from, i as u32).is_none() && ft.params.iter().enumerate().any(|(j, q)| i != j && q.1.has(flags::PARAM)))
}

pub fn is_silent(p: &Program, t: Ty) -> bool {
    flow::leads_to_one(p, t.erase_views(), &|t| matches!(t.kind(), TyKind::Fn(ft) if may_fill_by_its_type(ft)))
}
pub fn may_give_out(p: &Program, def: DefId) -> bool {
    let sig = p.sig(def);
    [sig.ret].into_iter().chain(sig.fails.iter().copied()).chain(sig.generator).chain(sig.params.iter().map(|q| q.ty)).any(|t| is_silent(p, t))
}

fn may_fill(b: &Body, c: &Closure) -> bool {
    let is_open = |q: &ClosureParam| b.locals[q.local].ty.has(flags::PARAM);
    let is_silent = |i: usize| Origin::of(&c.from, i as u32).is_none();
    c.moves && c.params.iter().filter(|q| is_open(q)).count() > 1 && c.params.iter().enumerate().any(|(i, q)| q.mode == Mode::Mut && is_open(q) && is_silent(i))
}

impl Flows<'_> {
    pub fn makes_what_may_fill(&self, p: &Program, def: DefId) -> bool {
        reach(&mut MakesWhatMayFill { p, flows: self }, def)
    }
}

struct MakesWhatMayFill<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
}
impl Ways for MakesWhatMayFill<'_, '_> {
    type Node = DefId;
    type Value = bool;
    fn known(&self, d: DefId) -> Option<Found<bool>> {
        self.flows.fillers.get(d.0 as usize).cloned()
    }
    fn keep(&self, d: DefId, found: Found<bool>) {
        self.flows.fillers.set(d.0 as usize, found);
    }
    fn steps(&mut self, d: DefId) -> (bool, Vec<DefId>) {
        let p = self.p;
        let mut to: Vec<DefId> = if is_only_a_method(p, d) { bodies_of(p, d, None).into_iter().filter(|x| *x != d && !p.is_std(*x)).collect() } else { vec![] };
        let Some(b) = self.flows.bodies.body(d).filter(|_| !p.is_std(d)) else { return (false, to) };
        if b.closures.raw.iter().any(|c| may_fill(b, c)) {
            return (true, vec![]);
        }
        let mut seen: FxHashSet<DefId> = to.iter().copied().collect();
        for x in &b.exprs.raw {
            if matches!(x.kind, ExprKind::FnItem(..)) && matches!(x.ty.kind(), TyKind::Fn(ft) if may_fill_by_its_type(ft)) {
                return (true, vec![]);
            }
            for (next, args) in runs(x).filter(|x| x.1.iter().any(|t| t.has(flags::PARAM))) {
                if !p.is_std(next) && seen.insert(next) {
                    to.push(next);
                }
                to.extend(through_bounds(p, next, args).into_iter().map(|x| x.def).filter(|d| seen.insert(*d)));
            }
        }
        (false, to)
    }
    fn with(one: bool, other: bool) -> bool {
        one | other
    }
    fn is_all(found: bool) -> bool {
        found
    }
}

impl Flows<'_> {
    pub fn kept_if_it_may_fill(&self, p: &Program, def: DefId) -> Kept {
        if self.makes_what_may_fill(p, def) { self.kept_by(p, def).0 } else { Kept::default() }
    }
}

struct Reached {
    def: DefId,
    args: Tys,
    is_exact: bool,
    by_each: bool,
}

impl Reached {
    fn by(def: DefId, args: Tys, of: Ty) -> Reached {
        let of = if let TyKind::View(x) = of.kind() { x } else { of };
        match of.kind() {
            TyKind::Opaque(f, own) if f == def => Reached { def, args: own, is_exact: true, by_each: false },
            _ => Reached { def, args, is_exact: false, by_each: false },
        }
    }
}

fn is_only_a_method(p: &Program, def: DefId) -> bool {
    p.traits.contains_key(&p.defs[def].parent) || p.services.contains_key(&p.defs[def].parent)
}
fn runs(x: &Expr) -> impl Iterator<Item = (DefId, Tys)> {
    let one = match x.kind {
        ExprKind::Call { callee: Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } | Callee::Service { method: def, args, .. }, .. } => Some((def, args)),
        ExprKind::FnItem(def, args) | ExprKind::Const(def, args) => Some((def, args)),
        ExprKind::For { source: IterSource::Next { method, args }, .. } => Some((method, args)),
        ExprKind::Propagate { map: ErrorMap::From { def, args }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, args }, .. } => Some((def, args)),
        _ => None,
    };
    one.into_iter()
}
fn through_bounds(p: &Program, def: DefId, args: Tys) -> Vec<Reached> {
    let mut own: Vec<(Ty, Tys)> = vec![];
    for t in args {
        t.any(&mut |x| {
            if let TyKind::Adt(d, given) = x.kind()
                && !given.is_empty()
                && !p.is_std(d)
                && !own.iter().any(|o| o.0 == x)
            {
                own.push((x, given));
            }
            false
        });
    }
    let Some(sig) = p.fns.get(&def).filter(|_| !own.is_empty()) else { return vec![] };
    let of_itself = Some(p.defs[def].parent).filter(|t| p.traits.contains_key(t));
    let mut asked: Vec<DefId> = sig.generics.bounds.iter().map(|b| b.trait_.def).chain(of_itself).flat_map(|t| with_supers(p, Ty::UNIT, TraitRef { def: t, args: &[] })).map(|t| t.def).collect();
    asked.sort_unstable();
    asked.dedup();
    let mut found = vec![];
    for (_, method) in asked.iter().filter_map(|t| p.traits.get(t)).flat_map(|t| &t.methods) {
        for (t, given) in &own {
            found.extend(bodies_of(p, *method, Some(*t)).into_iter().filter(|d| !p.is_std(*d)).map(|def| Reached::by(def, given, *t)));
        }
    }
    found
}
fn reached_by(p: &Program, callee: Callee) -> Vec<Reached> {
    let every_body = match callee {
        Callee::Trait { method, self_ty, args } if asks_every_body(p, self_ty) => Some((method, args)),
        Callee::Service { method, args, .. } => Some((method, args)),
        _ => None,
    };
    if let Some((method, args)) = every_body {
        return [Reached { def: method, args, is_exact: false, by_each: true }].into_iter().chain(through_bounds(p, method, args)).collect();
    }
    let (def, args, all, of) = match callee {
        Callee::Fn { def, args } => (def, args, if p.is_std(def) { vec![] } else { vec![def] }, None),
        Callee::Trait { method, self_ty, args } => (method, args, bodies_of(p, method, Some(self_ty)), Some(self_ty)),
        Callee::Service { method, args, .. } => (method, args, bodies_of(p, method, None), None),
        Callee::Value(_) => return vec![],
    };
    let is_exact = matches!(callee, Callee::Fn { .. });
    let own = all.into_iter().filter(|d| !p.is_std(*d) && p.sig(*d).has_body).map(|def| of.map_or(Reached { def, args, is_exact, by_each: false }, |t| Reached::by(def, args, t)));
    own.chain(through_bounds(p, def, args)).collect()
}

impl Checker<'_> {
    fn is_such_a_callback(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Fn(ft) => may_fill_by_its_type(ft),
            TyKind::Closure(_, i, _) => self.b.closures.raw.get(i as usize).is_none_or(|c| may_fill(self.b, c)),
            TyKind::Param(..) => self.sig.and_then(|s| flow::callback_type(t, &s.generics)).is_some_and(may_fill_by_its_type),
            _ => false,
        }
    }
    pub fn is_told_apart(&mut self, c: ClosureId) -> bool {
        let is_such = self.tells_cells && may_fill(self.b, &self.b.closures[c]);
        self.knows_more_to_tell |= is_such;
        is_such
    }
    fn holds_such_a_callback(&self, t: Ty) -> bool {
        self.is_such_a_callback(t.erase_views()) || flow::leads_to_one(self.p, t.erase_views(), &|t| self.is_such_a_callback(t))
    }
    fn may_give_out_a_callback(&mut self) -> bool {
        let Some(sig) = self.sig else { return true };
        let is_hidden = |t: &Ty| flow::leads_to_one(self.p, *t, &|t| matches!(t.kind(), TyKind::Any(_) | TyKind::Opaque(..) | TyKind::Closure(..)));
        let given = [sig.ret].into_iter().chain(sig.fails.iter().copied()).chain(sig.generator);
        if given.clone().any(|t| self.holds_such_a_callback(t) || is_hidden(&t)) {
            return true;
        }
        let taken: Vec<(Mode, Ty)> = sig.params.iter().map(|q| (q.mode, q.ty)).collect();
        taken.into_iter().any(|(mode, t)| self.holds_such_a_callback(t) && (mode == Mode::Mut || self.props(t) & (props::REFS | props::CHANNELS | props::LINKS) != 0))
    }
    pub fn note_what_is_kept(&mut self, l: LocalId, sets: [crate::sets::Set; 2], is_refused: impl Fn(&Self, u32) -> bool) {
        if !self.tells_cells || self.fills_by_a_value {
            return;
        }
        let into = self.b.locals[l].ty;
        let mut all = vec![];
        for set in sets {
            for t in self.s.sets.get(set).to_vec() {
                if !is_refused(self, t) {
                    continue;
                }
                all.extend(match self.s.tokens.all[t as usize] {
                    Token::Param { local, .. } => open_in_both(into, self.b.locals[local].ty),
                    _ => open_in_both(into, into),
                });
            }
        }
        if !all.is_empty() {
            self.keeps = self.keeps.with(Kept::only(&all));
        }
    }
    fn hands_callbacks_on(&self, callee: Callee, what: u8) -> bool {
        match callee {
            Callee::Value(_) => true,
            Callee::Fn { def, .. } if !self.p.is_std(def) => Asked::ToTell.ask(|| self.flows.kept_by(self.p, def).1) & what != 0,
            Callee::Fn { .. } => false,
            _ => reached_by(self.p, callee).iter().any(|x| if x.by_each { self.flows.shown_by_its_bodies(self.p, x.def, None, Question::IsThere).links } else { self.p.sig(x.def).has_body }),
        }
    }
    fn note_callbacks_let_out(&mut self, callee: Callee, targs: Tys, given: &[Ty]) {
        if given.iter().any(|t| self.holds_such_a_callback(*t)) {
            let asked = match callee {
                Callee::Fn { def, .. } => &self.p.sig(def).generics.params[..],
                _ => &[],
            };
            let is_unnamed = |i: usize| asked.get(i).is_some_and(|q| matches!(q.kind, GenericKind::Implicit(_)));
            let is_behind_a_type = targs.iter().enumerate().any(|(i, t)| !is_unnamed(i) && self.holds_such_a_callback(*t));
            if self.hands_callbacks_on(callee, if is_behind_a_type { CALLBACKS | OPEN_TYPES } else { CALLBACKS }) {
                self.lets_callbacks_out = true;
                self.hands_on_callbacks |= CALLBACKS;
            }
        }
        if self.hands_on_callbacks & OPEN_TYPES == 0 && given.iter().any(|t| flow::leads_to_one(self.p, t.erase_views(), &is_unknown)) {
            self.hands_on_callbacks |= OPEN_TYPES;
        }
    }
    fn sees_through(&mut self, t: Ty) -> bool {
        if matches!(t.kind(), TyKind::Any(_)) {
            return t.any_part(&mut |x| self.sees_through(x));
        }
        self.props(without_what_is_open(t)) & (props::V0 | props::V1) != 0
    }
    fn names_what_sees(&mut self, t: Ty) -> bool {
        t.any(&mut |x| self.sees_through(x))
    }
    pub fn check_what_its_callbacks_keep(&mut self, callee: Callee, targs: Tys, first: Option<usize>, span: Span) {
        if !self.reach {
            return;
        }
        if let Some(first) = first.filter(|_| self.tells_cells) {
            let given: Vec<Ty> = self.pending[first..].iter().map(|op| op.ty).collect();
            self.note_callbacks_let_out(callee, targs, &given);
        }
        let callee = if let Callee::Fn { def, args } = callee { callee_of(self.p, def, args) } else { callee };
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return };
        let is_followed = |t: &Ty| !self.p.is_std(def) || matches!(callee, Callee::Trait { .. }) || t.any(&mut |x| matches!(x.kind(), TyKind::Adt(d, args) if !args.is_empty() && !self.p.is_std(d)));
        if !targs.iter().any(is_followed) {
            return;
        }
        let is_seen = targs.iter().any(|t| self.names_what_sees(*t));
        if is_seen || self.tells_cells && targs.iter().any(|t| t.has(flags::PARAM)) {
            self.check_what_is_reached(targs, is_seen, &|p| reached_by(p, callee), span);
        }
    }
    pub fn check_what_a_constant_keeps(&mut self, e: ExprId) {
        let ExprKind::Const(def, targs) = self.b.exprs[e].kind else { return };
        if targs.is_empty() || !self.reach || self.p.is_std(def) {
            return;
        }
        let is_seen = targs.iter().any(|t| self.names_what_sees(*t));
        if is_seen || self.tells_cells {
            self.check_what_is_reached(targs, is_seen, &|_| vec![Reached { def, args: targs, is_exact: true, by_each: false }], self.span(e));
        }
    }
    fn check_what_is_reached(&mut self, targs: Tys, is_seen: bool, reached: &dyn Fn(&Program) -> Vec<Reached>, span: Span) {
        let asked = if is_seen { Asked::ForItself } else { Asked::ToTell };
        let kept: Vec<(Reached, Kept)> = asked.ask(|| {
            let kept = |x: &Reached| if x.by_each { self.flows.shown_by_its_bodies(self.p, x.def, None, Question::Keeps).keeps } else { self.flows.kept_if_it_may_fill(self.p, x.def) };
            reached(self.p).into_iter().map(|x| { let kept = kept(&x); (x, kept) }).filter(|x| !x.1.is_none()).collect()
        });
        for (x, kept) in kept {
            let known: Vec<Ty> = if x.is_exact && !kept.is_open { kept.of.iter().map(|t| normalize(self.p, t.subst(x.args))).collect() } else { x.args.to_vec() };
            let is_exact = x.is_exact && !kept.is_open;
            if let Some(t) = known.iter().copied().find(|t| if is_exact { self.sees_through(*t) } else { self.names_what_sees(*t) }) {
                let seen = targs.iter().copied().find(|x| self.names_what_sees(*x)).unwrap_or(t);
                let keeps = |d: &DefId| !self.p.is_std(*d) && self.p.sig(*d).has_body && !self.flows.kept_if_it_may_fill(self.p, *d).is_none();
                let def = if x.by_each { bodies_of(self.p, x.def, None).into_iter().find(keeps).unwrap_or(x.def) } else { x.def };
                return self.report_what_is_kept(def, seen, span);
            }
            let mut open = vec![];
            known.iter().for_each(|t| unknown_in(*t, &mut open));
            self.keeps = self.keeps.with(if kept.is_open { Kept::OPEN } else { Kept::only(&open) });
        }
    }
    pub fn check_what_an_address_keeps(&mut self, callee: Callee, t: Ty, span: Span) {
        let (TyKind::Fn(ft), Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = (t.kind(), callee) else { return };
        if ft.kind != FnKind::Address || !self.reach || !ft.params.iter().any(|q| q.0 == Mode::Mut) {
            return;
        }
        let (contract, ..) = self.callee_contract(callee);
        let is_known = matches!(callee, Callee::Fn { .. }) && !self.p.is_std(def) && tells_by_its_body(self.p, def);
        let by_the_type = self.contract_of_an_address(ft);
        for (i, into) in ft.params.iter().enumerate().take(flow::MAX_PARAMS).filter(|(_, q)| q.0 == Mode::Mut) {
            let Some(sink) = contract.params.get(i).copied() else { continue };
            let known = by_the_type.params.get(i).filter(|_| !ft.params.iter().any(|q| q.1.has(flags::PARAM))).map_or(0, |s| s[flow::TOP] | s[flow::DEEP]);
            let unsaid = (sink[flow::TOP] | sink[flow::DEEP]) & !known;
            let told = Origin::of(ft.from, i as u32).unwrap_or(0);
            for (j, from) in ft.params.iter().enumerate().take(flow::MAX_PARAMS) {
                let (sees, is_open) = (self.sees_through(into.1) && self.sees_through(from.1), into.1.has(flags::PARAM) && from.1.has(flags::PARAM));
                if i == j || told >> j & 1 != 0 || unsaid & flow::sources_of(1 << j) == 0 || !sees && !(is_open && self.tells_cells) {
                    continue;
                }
                let asked = if sees { Asked::ForItself } else { Asked::ToTell };
                if is_known && asked.ask(|| self.flows.shown_by(self.p, def)).puts_nothing_of(j, i) {
                    continue;
                }
                if sees {
                    let all: Vec<Origin> = ft.from.iter().copied().filter(|o| o.into != i as u32).chain([Origin { into: i as u32, from: told | 1 << j }]).collect();
                    let whole = self.p.ty_str(Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, &all, ft.like));
                    let d = Diag::error("E0505", span, format!("`{}` may store one of its arguments in another, and the type of the address does not say so", self.p.defs[def].name));
                    return self.report(d.note(format!("callers only know what the type says: write it as `{whole}`")));
                }
                self.keeps = self.keeps.with(Kept::only(&open_in_both(into.1, from.1)));
            }
        }
    }
    fn report_what_is_kept(&mut self, def: DefId, seen: Ty, span: Span) {
        let (name, with) = (self.p.defs[def].name, self.p.ty_str(seen));
        let d = Diag::error("E0505", span, format!("a callback that `{name}` makes stores one of its arguments in another, and the type of the callback does not say so"));
        let types: Vec<Ty> = match self.p.fns.get(&def) {
            Some(sig) => std::iter::once(sig.ret).chain(sig.params.iter().map(|q| q.ty)).collect(),
            None => self.p.consts.get(&def).copied().into_iter().collect(),
        };
        let written = types.into_iter().find_map(|t| self.callback_that_says_it(t, 0));
        let how = match written {
            Some(whole) => format!("write its type as `{whole}`, for `{name}` and wherever the callback goes from there"),
            None => "say it where the type of the callback is written, as in `fn(mut into: Vec<T> from item, item: T)`".into(),
        };
        self.report(d.note(format!("with `{with}` the argument may end before the place that keeps it: {how}")));
    }
    fn callback_that_says_it(&self, t: Ty, depth: usize) -> Option<String> {
        let mut found = None;
        t.any(&mut |x| {
            found = match x.kind() {
                TyKind::Fn(ft) if ft.kind != FnKind::Address => self.with_the_one_that_fills(ft),
                TyKind::Adt(d, args) if depth < DEEPEST && !self.p.is_std(d) => self.p.adts.get(&d).and_then(|a| a.variants.iter().flat_map(|v| &v.fields).find_map(|f| self.callback_that_says_it(f.ty.subst(args), depth + 1))),
                _ => None,
            };
            found.is_some()
        });
        found
    }
    fn with_the_one_that_fills(&self, ft: &FnTy) -> Option<String> {
        let holds = |into: Ty, from: Ty| into != from && into.any(&mut |x| x == from);
        let mut pairs = ft.params.iter().enumerate().filter(|(_, q)| q.0 == Mode::Mut).flat_map(|(i, q)| ft.params.iter().enumerate().filter(move |(j, r)| *j != i && holds(q.1, r.1)).map(move |(j, _)| (i as u32, j as u32)));
        let (Some((into, from)), None) = (pairs.next(), pairs.next()) else { return None };
        if Origin::of(ft.from, into).is_some() {
            return None;
        }
        let all: Vec<Origin> = ft.from.iter().copied().chain([Origin { into, from: 1 << from }]).collect();
        Some(self.p.ty_str(Ty::func_like(ft.kind, ft.params, ft.ret, ft.needs, ft.fails, &all, ft.like)))
    }
    pub fn tell_what_is_kept(&mut self) {
        if !self.tells_cells {
            return;
        }
        self.shown.hands_on = self.hands_on_callbacks;
        if !self.keeps.is_none() && (self.lets_callbacks_out || self.may_give_out_a_callback()) {
            self.shown.keeps = self.keeps;
        }
    }
}
