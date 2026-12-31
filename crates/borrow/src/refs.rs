use crate::check::{Checker, Operand};
use crate::path::Path;
use crate::flow::{self, ALLOC, Builder, DEEP, Flows, MAX_PARAMS, PLACES, Sources, TOP, source};
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::token::{NOWHERE, Token};
use dream_base::{Diag, Span, sym};
use dream_thir::*;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Region {
    Caller,
    Provided(usize),
    Closure(usize),
    Unknown,
}

const CELLS: u32 = props::REFS | props::CHANNELS | props::LINKS | props::GENERIC;

impl Region {
    pub fn is_known(self) -> bool {
        matches!(self, Region::Caller | Region::Provided(_))
    }
}

impl<'a> Checker<'a> {
    pub fn region_of(&self, token: u32) -> Region {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        match self.s.tokens.all[token as usize] {
            Token::Region { handler } => {
                if let Some(run) = self.runs.iter().position(|r| self.b.closures[r.closure].given.iter().any(|g| g.1 == handler)) {
                    return if self.is_alloc_handler(handler) { Region::Closure(run) } else { Region::Unknown };
                }
                let at = self.provides.iter().position(|(s, h)| *h == handler && matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc));
                at.map_or(Region::Unknown, Region::Provided)
            }
            Token::Caller { alloc: true } if !Flows::contract(self.p, self.def).1 && !self.sig.is_some_and(|s| s.generator.is_some()) => Region::Caller,
            Token::Param { local, slot } if [flow::OWNED, flow::TOP, flow::DEEP].contains(&(slot as usize)) && self.param_index(local).is_some() && !self.is_handler_self(local) => Region::Caller,
            Token::Param { local, slot } if slot as usize != flow::PLACE && self.param_index(local).is_none() => self.closure_param(local).map_or(Region::Unknown, |(run, _)| Region::Closure(run)),
            _ => Region::Unknown,
        }
    }

    pub fn link(&mut self, op: &Operand, v: Val, span: Span) -> bool {
        if !self.reach || v.is_none() || op.poison != 0 {
            return true;
        }
        self.lent.takes_all();
        self.shown.fills_cells = true;
        self.shown.links = true;
        self.note_put_into_a_cell(op, v);
        let v = match op.place {
            Some(pl) if pl.root != NOWHERE => self.taken_out(v, pl.root),
            _ => v,
        };
        let mut from = op.expr;
        while from.is_some() && let ExprKind::Coerce(Coercion::Behind | Coercion::Boxed, x) = self.b.exprs[from].kind {
            from = x;
        }
        if from.is_some() && !matches!(self.ty(from).kind(), TyKind::Any(_)) && matches!(op.ty.kind(), TyKind::Any(_)) && self.props(self.ty(from)) & (props::REFS | props::CHANNELS) == 0 && (self.is_made_of_makers(from) || !self.is_written && self.hands_out_only_what_is_generic(self.ty(from))) {
            return true;
        }
        let known = self.diags.len();
        let behind = self.homes_behind(op);
        let homes = self.union(op.val.owned, behind);
        let homes = self.where_cells_are_linked(homes);
        let homes = self.that_may_hold_cells(homes);
        let homes = self.s.sets.get(homes).to_vec();
        if self.are_of_one_that_gives(op.ty, v, &homes) {
            let d = Diag::error("E0505", span, "one cell that a parameter gives is stored in another, and the type of a callback does not say that");
            self.report(d.note("do this in a function and call that one by its name: there the cells are known"));
            return false;
        }
        if self.props(op.ty) & props::LINKS != 0
            && let Some(first) = homes.first()
        {
            let home = self.region_of(*first);
            let same = |c: &Self, t: &u32| c.region_of(*t) == home && home != Region::Unknown;
            let given = if self.props(op.ty) & props::VIEWS_OWNED != 0 { v.all(&mut self.s.sets) } else { v.owned };
            let given = self.s.sets.get(given).to_vec();
            let is_told = |c: &Self, t: u32| homes.iter().all(|h| c.is_told_to_callers(t, *h));
            let odd = given.iter().find(|t| !same(self, t) && !is_told(self, **t)).copied().or_else(|| homes.iter().find(|t| !same(self, t)).copied().filter(|_| !given.is_empty()));
            if let Some(t) = odd {
                self.report_link(t, (op.ty, op.expr), &homes, span);
                self.lead_to_a_text_of_a_service(op, &[given, homes].concat(), known);
                self.tell_what_any_may_hide(op, known);
                return false;
            }
        }
        if self.props(op.ty) & props::V1 != 0 {
            let views = v.views(&mut self.s.sets);
            let links = self.props(op.ty) & props::LINKS != 0;
            for t in self.s.sets.get(views).to_vec() {
                let is_given = links && matches!((self.s.tokens.all[t as usize], self.region_of(t)), (Token::Region { .. }, Region::Closure(_)));
                if !homes.iter().all(|h| self.outlives_cell(t, *h) || is_given && self.region_of(t) == self.region_of(*h)) {
                    self.report_link(t, (op.ty, op.expr), &homes, span);
                    self.lead_to_a_text_of_a_service(op, &[vec![t], homes].concat(), known);
                    self.tell_what_any_may_hide(op, known);
                    return false;
                }
            }
        }
        let deep = v.views(&mut self.s.sets);
        let mut lent_by: Vec<LocalId> = if homes.is_empty() { self.lenders(op, &[]) } else { vec![] };
        lent_by.extend(homes.iter().filter_map(|h| match self.s.tokens.all[*h as usize] {
            Token::Param { local, .. } => Some(local),
            _ => None,
        }));
        for local in lent_by {
            if self.param_index(local).is_some() && self.may_lend_cells(local) {
                if !self.is_seen_as_a_cell(local, v, false, span) {
                    return false;
                }
                let held = self.accepted(Val { top: Set::EMPTY, deep, ..v }, self.b.locals[local].ty);
                let is_handed_out = self.is_handed_out_by(local, op.ty);
                self.check_store_behind_param(local, Val { top: Set::EMPTY, ..held }, is_handed_out, span);
            }
        }
        if self.diags.len() == known {
            self.check_expected(op, v, span);
        }
        self.tell_what_any_may_hide(op, known);
        self.diags.len() == known
    }
    fn tell_what_any_may_hide(&mut self, op: &Operand, known: usize) {
        if self.diags.len() == known {
            return;
        }
        let Some((any, trait_)) = self.may_hide_what_is_shared(op.ty) else { return };
        let p = self.p;
        let (shown, name) = (p.ty_str(any), p.defs[trait_].name);
        let methods = p.traits.get(&trait_).map_or(&[][..], |t| &t.methods);
        let keeps = |mode_fits: fn(Mode) -> bool| methods.iter().filter_map(|m| p.fns.get(&m.1)).any(|s| s.has_self && mode_fits(s.params[0].mode) && Origin::of(&s.from, 0).is_some_and(|from| from != 0));
        let is_whole_parameter = op.place.is_some_and(|pl| pl.path == Path::default() && self.b.locals.raw.get(pl.root as usize).is_some_and(|l| l.kind == LocalKind::Param(Mode::Mut)));
        let is_called_here = methods.iter().any(|m| m.1 == self.callee);
        let instead = if keeps(|m| m != Mode::Mut) {
            String::new()
        } else if is_whole_parameter {
            format!(" If it hides none, take it as a type parameter `W: {name}` instead of `{shown}`.")
        } else if is_called_here || keeps(|m| m == Mode::Mut) {
            format!(" If it hides none, hand it on as a type parameter `W: {name}`.")
        } else {
            format!(" If it hides none, call its methods here, or hand it on as a type parameter `W: {name}`.")
        };
        let owned = match dream_sema::owned::one_that_borrows(p, trait_) {
            None if !p.is_std(trait_) => format!("`trait {name}: Owned` says that it holds no views at all"),
            by => format!("`{shown} + Owned` says that it holds no views at all{}", by.map_or(String::new(), |t| format!(", and refuses `{}`, which borrows", p.ty_str(t)))),
        };
        let d = self.diags.last_mut().unwrap();
        d.notes.push(format!("`{shown}` may hide a cell, such as a `Ref` or a lock, that would keep this.{instead} {owned}"));
    }
    pub fn that_cells_may_keep(&mut self, cells: Set, views: Set) -> Set {
        let views = self.kept_in_cells_of(cells, views);
        let is_asked = self.sig.is_some_and(|s| s.needs.iter().any(|n| self.is_alloc(*n)));
        let is_provided = self.s.sets.get(cells).iter().any(|c| matches!(self.region_of(*c), Region::Provided(_)));
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| match tokens.all[t as usize] {
            Token::Caller { alloc: true } => is_asked,
            Token::Caller { alloc: false } => is_provided,
            _ => true,
        })
    }
    fn check_expected(&mut self, op: &Operand, v: Val, span: Span) {
        let behind = self.homes_behind(op);
        let homes = self.union(op.val.owned, behind);
        let views = v.views(&mut self.s.sets);
        let held = op.val.all(&mut self.s.sets);
        if op.mode == Mode::Mut && homes.is_empty() && held.is_empty() {
            return;
        }
        let root = op.place.map(|pl| pl.root);
        if let Some(t) = self.never_expected(op.ty, views, (held, op.val.beside), homes, (root.as_slice(), op.expr, span)) {
            self.report_never_expected(t, op.ty, span);
        }
    }
    pub fn that_may_hold_cells(&mut self, homes: Set) -> Set {
        let only_views: Vec<u32> = self.s.sets.get(homes).to_vec().into_iter().filter(|h| self.is_lent_by_a_service(*h) && !self.may_be_home_of_cells(*h)).collect();
        if only_views.is_empty() { homes } else { self.s.sets.filter(homes, |h| !only_views.contains(&h)) }
    }
    pub fn may_be_home_of_cells(&mut self, home: u32) -> bool {
        if self.s.tokens.is_tie(home) {
            return true;
        }
        if self.s.tokens.is_without_cells(home) {
            return false;
        }
        let services: Vec<Ty> = match self.s.tokens.all[home as usize] {
            Token::Caller { .. } => self.sig.map_or(vec![], |s| s.needs.to_vec()),
            Token::Region { handler } => self.provides.iter().filter(|x| x.1 == handler).map(|x| x.0).collect(),
            _ => return true,
        };
        services.is_empty() || services.into_iter().any(|s| self.lends_cells(s))
    }
    pub fn shown_by_a_service(&mut self, v: Val, t: Ty) -> Val {
        if self.props(t) & (CELLS | props::O | props::RAW) != 0 || self.hands_out_cells(t) {
            return v;
        }
        let [top, deep] = [v.top, v.deep].map(|set| {
            if !self.s.sets.get(set).iter().any(|t| self.is_lent_by_a_service(*t)) {
                return set;
            }
            let all = self.s.sets.get(set).to_vec();
            let mut all: Vec<u32> = all.into_iter().map(|t| if self.is_lent_by_a_service(t) { self.s.tokens.without_cells(t) } else { t }).collect();
            all.sort_unstable();
            all.dedup();
            self.s.sets.intern(&all)
        });
        Val { top, deep, ..v }
    }
    fn lends_cells(&mut self, service: Ty) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return true };
        let Some(sv) = self.p.services.get(&d) else { return true };
        if self.p.lang.items.get(&sym::ALLOC) == Some(&d) || (Builder { p: self.p, props: &mut self.s.props }).hands_back(service) {
            return false;
        }
        sv.methods.iter().any(|(_, m)| {
            let Some(sig) = self.p.fns.get(m) else { return true };
            let shown = sig.params.iter().filter_map(|q| flow::callback_type(q.ty, &sig.generics)).flat_map(|f| f.params.iter().map(|a| a.1));
            let given: Vec<Ty> = sig.params.iter().filter(|q| q.mode == Mode::Mut).map(|q| q.ty).chain(shown).chain([sig.ret]).chain(sig.generator).chain(sig.fails.iter().copied()).collect();
            given.into_iter().any(|t| {
                let t = t.subst(args);
                self.props(t) & CELLS != 0 || self.hands_out_cells(t)
            })
        })
    }
    pub fn cells_of_two(&mut self, op: &Operand) -> Option<Set> {
        let behind = self.homes_behind(op);
        let all = self.union(op.val.owned, behind);
        let all = self.where_cells_are_linked(all);
        let all = self.that_may_hold_cells(all);
        let tokens = &self.s.tokens;
        let all = self.s.sets.filter(all, |t| !tokens.is_room(t));
        let homes = self.s.sets.get(all);
        homes.first().filter(|first| homes.iter().any(|t| self.region_of(*t) != self.region_of(**first))).map(|_| all)
    }
    pub fn parts_in_one_argument(&mut self, v: Val) -> Val {
        let [owned, top, deep] = [v.owned, v.top, v.deep].map(|set| {
            let all = self.s.sets.get(set).to_vec();
            let of_others: Vec<u32> = all.into_iter().filter(|t| self.is_of_others(*t)).collect();
            self.s.sets.intern(&of_others)
        });
        Val { owned, top, deep, home: Set::EMPTY, beside: v.beside }
    }
    fn is_of_others(&self, t: u32) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Param { local, slot } => slot as usize != flow::PLACE && self.param_index(local).is_some(),
            Token::Region { .. } | Token::Caller { .. } => !self.s.tokens.is_room(t) && self.region_of(t) == Region::Unknown,
            Token::Loan { .. } | Token::Behind { .. } => false,
        }
    }
    fn homes_behind(&mut self, op: &Operand) -> Set {
        if matches!(op.ty.kind(), TyKind::Ptr(_)) {
            return Set::EMPTY;
        }
        if self.props(op.ty) & (props::V0 | props::V1) == 0 {
            let lent = op.place.filter(|pl| pl.root == NOWHERE && op.val.owned.is_empty()).map_or(Set::EMPTY, |pl| pl.lent);
            return self.regions(lent);
        }
        let only_itself = Operand { val: Val { top: Set::EMPTY, deep: Set::EMPTY, ..op.val }, ..*op };
        let op = if !op.val.owned.is_empty() && (self.fills_only_itself || self.is_a_cell_of_something_generic(op.ty)) { &only_itself } else { op };
        let found = self.reached_by(op);
        let k = self.props(op.ty);
        let shows_cells = k & props::VIEWS_OWNED != 0 && !matches!(op.ty.kind(), TyKind::Any(_)) && (k & props::LINKS != 0 || k & props::REFS != 0 && Builder { p: self.p, props: &mut self.s.props }.has_cells_with_views(op.ty));
        let shows_owners = k & props::LINKS == 0 && matches!(op.ty.kind(), TyKind::Slice(x) | TyKind::View(x) if self.props(x) & (props::O | props::VIEWS_OWNED) == props::O);
        let views = match shows_cells {
            true if shows_owners => self.owners_shown_by(op.val),
            true => op.val.views(&mut self.s.sets),
            false => Set::EMPTY,
        };
        let mut homes = self.regions(views);
        if k & props::LINKS == 0 {
            homes = self.without_slot_of_cells(homes, flow::DEEP);
            homes = self.without_the_outer_alloc(homes);
        }
        for l in found.locals.into_iter().chain(found.passed) {
            if self.is_body_local(l) && self.keeps_owners_in_cells(self.b.locals[LocalId(l)].ty) {
                let own = self.regions(self.s.state.cells[l as usize].val.owned);
                homes = self.union(homes, own);
            }
        }
        for local in found.params {
            if self.keeps_owners_in_cells(self.b.locals[local].ty) {
                let own = self.token(Token::Param { local, slot: flow::OWNED as u8 });
                homes = self.union(homes, own);
            }
        }
        homes
    }
    fn owners_shown_by(&mut self, v: Val) -> Set {
        let tokens = &self.s.tokens;
        let named: Vec<LocalId> = self.s.sets.get(v.top).iter().filter_map(|t| match tokens.all[*t as usize] {
            Token::Param { local, slot } if slot as usize == flow::TOP => Some(local),
            _ => None,
        }).collect();
        let behind = self.s.sets.filter(v.deep, |t| matches!(tokens.all[t as usize], Token::Param { local, slot } if slot as usize == flow::DEEP && named.contains(&local)));
        self.union(v.top, behind)
    }
    fn is_a_cell_of_something_generic(&mut self, t: Ty) -> bool {
        !matches!(t.kind(), TyKind::View(_)) && self.is_shared(t) && matches!(crate::shared::storable(self.p, self.props_for(t), t).kind(), TyKind::Tuple(ts) if ts.iter().all(|t| matches!(t.kind(), TyKind::Param(..))))
    }
    pub fn holds_what_gives_no_cell(&mut self, t: Ty) -> bool {
        if !self.is_a_cell_of_something_generic(t) {
            return false;
        }
        let speaks_of_it = |b: Ty| b.any(&mut |x| matches!(x.kind(), TyKind::Param(..)) && t.any(&mut |y| x == y));
        let is_a_callback = |x: Ty| matches!(x.kind(), TyKind::Param(i, _) if self.sig.is_none_or(|s| s.generics.params.get(i as usize).is_none_or(|q| matches!(q.kind, GenericKind::Implicit(_)))));
        let bounds = self.p.bounds_of(self.def);
        !t.any(&mut |x| is_a_callback(x)) && bounds.iter().all(|b| !speaks_of_it(b.ty) || b.trait_.args.is_empty() && self.p.is_std(b.trait_.def))
    }
    fn keeps_owners_in_cells(&mut self, t: Ty) -> bool {
        self.props(t) & props::LINKS != 0 || self.hands_owners(t)
    }
    fn are_of_one_that_gives(&mut self, t: Ty, v: Val, homes: &[u32]) -> bool {
        if self.runs.is_empty() {
            return false;
        }
        let all = v.all(&mut self.s.sets);
        let given = self.s.sets.get(all).to_vec();
        given.into_iter().any(|x| {
            let Token::Param { local, .. } = self.s.tokens.all[x as usize] else { return false };
            let is_changed = self.kind_of(local.0) == Some(LocalKind::Param(Mode::Mut)) && self.closure_param(local).is_some();
            let is_home = homes.iter().any(|h| matches!(self.s.tokens.all[*h as usize], Token::Param { local: l, .. } if l == local));
            is_changed && is_home && self.is_handed_out_by(local, t)
        })
    }
    fn may_lend_cells(&mut self, param: LocalId) -> bool {
        let t = self.b.locals[param].ty;
        let none = Generics::default();
        let is_lent = flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.kind != FnKind::Owned);
        let cells = props::REFS | props::LINKS | props::GENERIC;
        !is_lent && self.props(t) & cells != 0 || self.cells_handed_out_by(t).iter().any(|t| self.props(*t) & cells != 0)
    }
    pub fn check_shared_arguments(&mut self, callee: Callee, span: Span) {
        let (def, targs, services) = match callee {
            Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } => (def, args, None),
            Callee::Service { method, args, service } => (method, args, Some(service)),
            Callee::Value(_) => return,
        };
        self.check_what_a_call_hides(callee, span);
        if !self.reach || !targs.iter().any(|t| self.is_shared_with_others(*t) != 0) {
            return;
        }
        let Some(sig) = self.p.fns.get(&def) else { return };
        let kept = |i: usize| sig.generics.params.get(i).is_some_and(|q| dream_sema::owned::is_owned_in(self.p, &sig.generics.bounds, Ty::param(i as u32, q.name)))
            || sig.generics.bounds.iter().any(|b| !matches!(b.ty.kind(), TyKind::Param(..)) && dream_sema::owned::asks(self.p, b.trait_.def) && b.ty.any(&mut |t| matches!(t.kind(), TyKind::Param(j, _) if j as usize == i)));
        let kept: Vec<_> = (0..targs.len()).filter(|i| kept(*i)).collect();
        let shown = sig.params.iter().map(|q| q.ty).chain([sig.ret]).chain(sig.fails.iter().copied()).chain(sig.needs.iter().copied()).map(|t| t.subst(targs)).chain(services);
        if let Some(any) = flow::shows_owned_any(self.p, shown.collect())
            && let promised = self.props(any)
            && let Some(i) = kept.into_iter().find(|i| self.is_shared_with_others(targs[*i]) & !promised != 0)
        {
            let shared = self.p.ty_str(targs[i]);
            let d = Diag::error("E0505", span, format!("`{}` may put `{shared}` behind `{}`", self.p.defs[def].name, self.p.ty_str(any)));
            self.diags.push(self.hides_nothing(d, any));
        }
    }
    pub fn hides_what_is_shared(&mut self, from: Ty, to: Ty) -> bool {
        let from = crate::shared::content(from);
        if matches!(from.kind(), TyKind::Any(_)) {
            return false;
        }
        flow::shows_owned_any(self.p, vec![to]).is_some_and(|any| self.is_shared_with_others(from) & !self.props(any) != 0)
    }
    pub fn shares_nothing_behind(&mut self, v: Val, from: Ty, to: Ty) -> Val {
        if !self.reach || matches!(from.kind(), TyKind::Any(_)) || flow::shows_owned_any(self.p, vec![to]) != Some(to) || self.is_shared_with_others(from) != 0 {
            return v;
        }
        let (tokens, b) = (&self.s.tokens, self.b);
        let of_reader = |t: u32| matches!(tokens.all[t as usize], Token::Param { local, slot } if slot as usize == flow::OWNED && matches!(b.locals[local].kind, LocalKind::Param(Mode::Read)));
        Val { owned: self.s.sets.filter(v.owned, |t| !of_reader(t)), ..v }
    }
    pub fn check_hides_nothing_shared(&mut self, from: Ty, to: Ty, span: Span) {
        if self.reach && self.hides_what_is_shared(from, to)
            && let Some(any) = flow::shows_owned_any(self.p, vec![to])
        {
            let d = Diag::error("E0505", span, format!("`{}` cannot be hidden behind `{}`", self.p.ty_str(crate::shared::content(from)), self.p.ty_str(any)));
            self.diags.push(self.hides_nothing(d, any));
        }
    }
    pub fn hides_nothing(&self, d: Diag, any: Ty) -> Diag {
        let TyKind::Any(ts) = any.kind() else { return d };
        let names = dream_sema::any::parts(ts).map(|x| self.p.defs[x.0].name);
        let asks = names.filter(|n| *n != sym::OWNED).find(|n| dream_sema::any::parts(ts).any(|x| self.p.defs[x.0].name == *n && dream_sema::owned::asks(self.p, x.0)));
        let promise = asks.map_or("`+ Owned`".to_owned(), |n| format!("`trait {n}: Owned`"));
        let shown = self.p.ty_str(any);
        d.note(format!("it leads to something that others share; {promise} says that `{shown}` never hides that, so nobody who has one needs to ask where it lives")).note(format!("without `Owned` the trait may hide it; otherwise keep an index or an owned copy instead"))
    }
    fn may_hide_what_is_shared(&self, t: Ty) -> Option<(Ty, DefId)> {
        let found = Cell::new(None);
        flow::leads_to_one(self.p, t, &|t| {
            let TyKind::Any(ts) = t.kind() else { return false };
            let shares = !dream_sema::owned::is_owned_in(self.p, &[], t);
            found.set(dream_sema::any::parts(ts).next().map(|x| (t, x.0)).filter(|_| shares));
            found.get().is_some()
        });
        found.get()
    }
    pub fn kept_in_cells_of(&mut self, cells: Set, views: Set) -> Set {
        if self.s.sets.get(cells).iter().any(|c| matches!(self.region_of(*c), Region::Provided(_))) {
            return views;
        }
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| !matches!(tokens.all[t as usize], Token::Param { slot, .. } if slot as usize == flow::PLACE))
    }
    fn is_said_by_its_type(&self, view: u32, cell: u32) -> bool {
        let of = |t: u32| match self.s.tokens.all[t as usize] {
            Token::Param { local, slot } if slot as usize != flow::PLACE => self.closure_param(local),
            _ => None,
        };
        let Some((run, into)) = of(cell) else { return false };
        let run = &self.runs[run];
        let Some(said) = run.body.sources(into as u32) else { return false };
        let is_named = |i: usize| i < 31 && said >> i & 1 != 0;
        let was_given = |v: &Val| [v.top, v.deep].iter().any(|s| self.s.sets.get(*s).contains(&view));
        of(view).is_some_and(|(other, from)| std::ptr::eq(run, &self.runs[other]) && is_named(from)) || run.begun.iter().enumerate().any(|(i, v)| is_named(i) && was_given(v))
    }
    fn is_told_to_callers(&self, view: u32, cell: u32) -> bool {
        self.flow.is_some_and(|flow| self.is_told_by(flow, view, cell))
    }
    pub fn is_told_by(&self, flow: &flow::Flow, view: u32, cell: u32) -> bool {
        let (Token::Param { local: from, slot }, Token::Param { local: into, .. }) = (self.s.tokens.all[view as usize], self.s.tokens.all[cell as usize]) else { return false };
        let (Some(shown), Some(into)) = (self.param_index(from), self.param_index(into)) else { return false };
        if slot as usize != flow::PLACE {
            return false;
        }
        let is_shown = |x: Ty| matches!(x.kind(), TyKind::Param(g, _) if g < 64 && flow.shown >> g & 1 != 0);
        let bounds = self.p.bounds_of(self.def);
        let of_shown = |t: Ty| t.any(&mut |x| is_shown(x) || matches!(x.kind(), TyKind::Param(..)) && bounds.iter().filter(|b| b.ty == x).flat_map(|b| b.trait_.args.iter()).any(|t| t.any(&mut |y| is_shown(y))));
        let told = flow.params.get(into).is_some_and(|s| shown < flow::MAX_PARAMS && s[TOP] & s[DEEP] & flow::source(shown, flow::PLACE) != 0);
        told && of_shown(self.b.locals[self.b.params[into]].ty) && self.b.locals[from].ty.has(flags::PARAM)
    }
    pub fn outlives_cell(&self, view: u32, cell: u32) -> bool {
        let home = self.region_of(cell);
        if matches!(home, Region::Closure(_)) && self.is_said_by_its_type(view, cell) {
            return true;
        }
        if !matches!(home, Region::Caller | Region::Provided(_)) {
            return false;
        }
        match self.s.tokens.all[view as usize] {
            Token::Loan { .. } => false,
            Token::Behind { .. } => true,
            Token::Region { .. } => matches!((self.region_of(view), home), (Region::Provided(outer), Region::Provided(inner)) if outer <= inner),
            Token::Param { local, slot } => self.param_index(local).is_some() && (slot as usize != flow::PLACE || matches!(home, Region::Provided(_)) || self.is_told_to_callers(view, cell)),
            Token::Caller { alloc } => alloc || matches!(home, Region::Provided(_)),
        }
    }
}

impl Checker<'_> {
    pub fn without_the_places(&self, callee: Callee, sig: Option<&FnSig>, at: usize, told: [Sources; 3]) -> [Sources; 3] {
        let Some((sig, open)) = sig.filter(|_| told != [0; 3]).and_then(|s| Some((s, self.only_gets_copies(callee, s, at)?))) else { return told };
        let given = sig.params.iter().take(MAX_PARAMS).enumerate();
        let behind = given.filter(|(_, q)| self.keeps_behind_lists(q.ty, open, 4)).fold(0, |all, (i, _)| all | source(i, TOP));
        let made = if sig.params[at].mode == Mode::Mut { 0 } else { ALLOC };
        told.map(|s| s & !PLACES & !made & !behind)
    }
    fn held_in_a_ref(&self, mut t: Ty) -> Option<Ty> {
        while let TyKind::View(x) | TyKind::Slice(x) | TyKind::Array(x, _) = t.kind() {
            t = x;
        }
        match t.kind() {
            TyKind::Adt(d, &[held]) if Some(d) == self.p.lang.get("Ref") => Some(held),
            _ => None,
        }
    }
    fn keeps_behind_lists(&self, t: Ty, open: Ty, deep: u32) -> bool {
        let Some(deep) = deep.checked_sub(1) else { return false };
        match t.kind() {
            TyKind::Slice(_) => true,
            TyKind::Tuple(all) => all.iter().all(|x| self.keeps_behind_lists(*x, open, deep)),
            TyKind::Adt(d, args) if self.held_in_a_ref(t).is_none() && Some(d) != self.p.lang.get("Vec") => {
                self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.keeps_behind_lists(f.ty.subst(args), open, deep)))
            }
            _ => !t.any(&mut |x| x == open),
        }
    }
    pub fn only_gets_copies(&self, callee: Callee, sig: &FnSig, at: usize) -> Option<Ty> {
        let Callee::Fn { def, .. } = callee else { return None };
        let held = |t: Ty| self.held_in_a_ref(t);
        let open = sig.params.get(at).and_then(|q| held(q.ty))?;
        let TyKind::Param(own, _) = open.kind() else { return None };
        if self.p.is_trusted(def) || sig.generator.is_some() || sig.generics.params.get(own as usize).map(|q| q.kind) != Some(GenericKind::Type) {
            return None;
        }
        let names_it = |t: Ty| t.any(&mut |t| t == open);
        let is_plain = |t: Ty| !names_it(t) || held(t) == Some(open) || self.only_keeps(t, open, 4);
        let only_marks = |b: &Bound| {
            b.ty == open && dream_sema::resolve::with_supers(self.p, b.ty, b.trait_).into_iter().all(|t| self.p.traits.get(&t.def).is_some_and(|of| of.methods.is_empty() && of.assoc.is_empty()))
        };
        let callbacks = sig.generics.params.iter().filter_map(|q| if let GenericKind::Implicit(t) = q.kind { Some(t) } else { None });
        let only = sig.params.iter().all(|q| is_plain(q.ty))
            && !callbacks.chain(sig.fails.iter().chain(&sig.needs).copied()).any(names_it)
            && sig.generics.bounds.iter().filter(|b| names_it(b.ty) || b.trait_.args.iter().any(|t| names_it(*t))).all(only_marks);
        only.then_some(open)
    }
    fn only_keeps(&self, t: Ty, open: Ty, deep: u32) -> bool {
        if t == open || !t.any(&mut |x| x == open) {
            return true;
        }
        let Some(deep) = deep.checked_sub(1) else { return false };
        match t.kind() {
            TyKind::View(x) | TyKind::Slice(x) | TyKind::Array(x, _) => self.only_keeps(x, open, deep),
            TyKind::Tuple(all) => all.iter().all(|x| self.only_keeps(*x, open, deep)),
            TyKind::Adt(d, args) if Some(d) == self.p.lang.get("Vec") => self.only_keeps(args[0], open, deep),
            TyKind::Adt(d, args) => self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.only_keeps(f.ty.subst(args), open, deep))),
            _ => false,
        }
    }
}
