use crate::check::{Checker, NOT_A_PARAM, Operand};
use crate::flow::{Builder, DEEP, OWNED, PLACE, TOP};
use crate::props::{self, Props};
use crate::refs::Region;
use crate::sets::Set;
use crate::state::Val;
use crate::token::Token;
use dream_base::{Span, sym};
use dream_thir::reads::{replay, tracked};
use dream_thir::*;
use std::sync::Arc;

pub fn is_generic(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Any(_) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Opaque(..))
}

#[derive(Default)]
pub struct Reached {
    pub locals: Vec<u32>,
    pub params: Vec<LocalId>,
    pub passed: Vec<u32>,
}

pub struct Unsure {
    param: LocalId,
    homes: Set,
    token: u32,
    ty: Ty,
    span: Span,
}

impl<'a> Checker<'a> {
    pub fn is_shared(&mut self, t: Ty) -> bool {
        self.props(t) & props::SHARED != 0
    }

    pub fn known_when_shared(&mut self, t: Ty) -> Val {
        self.known_to_cells(t, true, false)
    }
    pub fn kept_by_a_new_cell(&mut self, t: Ty) -> Val {
        self.known_to_cells(t, true, true)
    }
    fn known_to_cells(&mut self, t: Ty, only_what_may_leave: bool, only_what_goes_in: bool) -> Val {
        let mut v = Val::NONE;
        if self.is_shared(t) && !self.has_cells_for_memory(t, 0) {
            return v;
        }
        let mut params = vec![];
        for (r, run) in self.runs.iter().enumerate() {
            let c = &self.b.closures[run.closure];
            params.extend(c.params.iter().map(|q| (q.local, c.ret, Some(r))));
        }
        let ret = self.sig.map_or(Ty::UNIT, |s| s.ret);
        let fits = self.fits_in_cells_of(t);
        params.extend(self.b.params.iter().filter(|l| self.params[l.0 as usize] != NOT_A_PARAM).map(|l| (*l, ret, None)));
        for (l, ret, run) in params {
            let leaves = self.is_shared(ret);
            if leaves && run.is_some() {
                continue;
            }
            let k = self.props(self.b.locals[l].ty);
            if only_what_goes_in && run.is_none() && k & props::SLOTS != 0 && self.never_goes_into_a_cell(l, t) {
                continue;
            }
            let is_callback = run.is_none() && self.is_callback(self.b.locals[l].ty);
            for (slot, bit) in [(OWNED, props::O), (TOP, props::V0), (DEEP, props::V1), (PLACE, props::SLOTS)] {
                if k & bit == 0 || is_callback && matches!(slot, TOP | PLACE) {
                    continue;
                }
                if fits & if slot == OWNED { props::O } else { props::V0 | props::V1 } == 0 || slot == OWNED && run.is_none() && self.keeps_what_it_owns(l) {
                    continue;
                }
                let kept = t;
                let t = self.token(Token::Param { local: l, slot: slot as u8 });
                if slot == OWNED && only_what_goes_in && run.is_none() && self.props(kept) & props::LINKS != 0 && self.its_cells_go_into_a_cell(l, kept) {
                    v.deep = self.union(v.deep, t);
                }
                let mask = self.flow.map_or(0, |f| f.result[if slot == OWNED { OWNED } else { DEEP }]);
                if leaves && only_what_may_leave && self.first_forbidden(t, mask, false).is_some() {
                    continue;
                }
                match slot {
                    OWNED => v.owned = self.union(v.owned, t),
                    _ if is_callback => {
                        v.owned = self.union(v.owned, t);
                        v.deep = self.union(v.deep, t);
                    }
                    _ => v.deep = self.union(v.deep, t),
                }
            }
        }
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let mut memory = vec![Token::Caller { alloc: true }];
        let needs = self.sig.map_or(&[][..], |s| &s.needs);
        if needs.iter().any(|s| self.lends_own_memory(*s)) {
            memory.push(Token::Caller { alloc: false });
        }
        memory.extend(self.provides.iter().filter(|(s, _)| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)).map(|(_, h)| Token::Region { handler: *h }));
        let leaves = self.is_shared(ret);
        let other = self.token(Token::Caller { alloc: false });
        for t in memory {
            let t = self.token(t);
            let allowed = |c: &mut Self, slot: usize| !leaves || !only_what_may_leave || c.first_forbidden(t, c.flow.map_or(0, |f| f.result[slot]), false).is_none();
            let is_owner = t != other || needs.iter().any(|s| Builder { p: self.p, props: &mut self.s.props }.lends_owners(*s));
            if is_owner && allowed(self, OWNED) {
                v.owned = self.union(v.owned, t);
            }
            if allowed(self, DEEP) {
                v.deep = self.union(v.deep, t);
            }
        }
        if self.props(t) & props::CHANNELS == 0 {
            v.owned = Set::EMPTY;
        }
        self.mask(v, t)
    }

    fn has_cells_for_memory(&mut self, t: Ty, depth: u32) -> bool {
        let k = self.props(t);
        if k & props::SHARED == 0 {
            return false;
        }
        let (p, own) = (self.p, props::SLOTS | props::GENERIC);
        match t.kind() {
            TyKind::Array(x, _) => self.has_cells_for_memory(x, depth),
            TyKind::Tuple(ts) => ts.iter().any(|x| self.has_cells_for_memory(*x, depth)),
            TyKind::Adt(d, args) if p.is_trusted(d) && args.iter().any(|x| self.props(*x) & own != 0) && self.is_shared(Ty::adt(d, &vec![Ty::UNIT; args.len()])) => true,
            TyKind::Adt(d, args) if depth < 8 && !p.defs[d].sealed => p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| self.has_cells_for_memory(f.held().subst(args), depth + 1)),
            TyKind::Adt(d, args) if !args.is_empty() && !self.is_shared(Ty::adt(d, &vec![Ty::UNIT; args.len()])) => args.iter().any(|x| self.has_cells_for_memory(*x, depth)),
            _ => k & own != 0 && self.fits_in_cells_of(t) & own != 0,
        }
    }
    fn fits_in_cells_of(&mut self, t: Ty) -> u32 {
        if self.props(t) & (props::REFS | props::CHANNELS | props::GENERIC) != props::CHANNELS {
            return props::SLOTS;
        }
        let kept = storable(self.p, self.props_for(t), t);
        self.props(kept)
    }
    fn keeps_what_it_owns(&mut self, l: LocalId) -> bool {
        let t = self.b.locals[l].ty;
        let gives = |t: Ty| matches!(t.kind(), TyKind::Any(_) | TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Assoc { .. });
        self.b.locals[l].kind == LocalKind::Param(Mode::Read) && self.props(t) & (props::COPIED_OWNERS | props::SHARED) == 0 && !self.is_callback(t) && !crate::flow::leads_to_one(self.p, t, &gives)
    }
    fn lends_own_memory(&mut self, service: Ty) -> bool {
        let mut builder = Builder { p: self.p, props: &mut self.s.props };
        !builder.hands_back(service) && builder.lends_views(service)
    }
    fn only_refers(&mut self, l: LocalId) -> bool {
        matches!(self.b.locals[l].kind, LocalKind::Borrow | LocalKind::MutBorrow) || self.props(self.b.locals[l].ty) & props::O == 0
    }
    fn reach_shared(&mut self, from: Set, out: &mut Reached) {
        let mut work = self.s.sets.get(from).to_vec();
        while let Some(t) = work.pop() {
            let (root, is_param) = match self.s.tokens.all[t as usize] {
                Token::Loan { root, .. } => (root, self.is_body_local(root) && matches!(self.b.locals[LocalId(root)].kind, LocalKind::Param(Mode::Read | Mode::Mut))),
                Token::Param { local, .. } => (local.0, true),
                _ => continue,
            };
            self.reach_root(root, is_param, out, &mut work);
        }
    }
    fn reach_root(&mut self, root: u32, is_param: bool, out: &mut Reached, work: &mut Vec<u32>) {
        if !self.is_body_local(root) {
            if !out.locals.contains(&root) {
                out.locals.push(root);
            }
            return;
        }
        let l = LocalId(root);
        if !self.is_shared(self.b.locals[l].ty) {
            return;
        }
        if is_param {
            if !out.params.contains(&l) {
                out.params.push(l);
            }
        } else if !out.locals.contains(&root) && !out.passed.contains(&root) {
            if self.only_refers(l) {
                out.passed.push(root);
            } else {
                out.locals.push(root);
            }
            let c = self.s.state.cells[root as usize];
            let behind = c.val.all(&mut self.s.sets);
            let behind = self.union(behind, c.place);
            work.extend_from_slice(self.s.sets.get(behind));
        }
    }

    pub fn reached_by(&mut self, op: &Operand) -> Reached {
        let mut found = Reached::default();
        let held = op.val.all(&mut self.s.sets);
        self.reach_shared(held, &mut found);
        if let (Some(pl), Mode::Read | Mode::Mut) = (op.place, op.mode) {
            self.reach_shared(pl.lent, &mut found);
            let is_param = self.is_body_local(pl.root) && matches!(self.b.locals[LocalId(pl.root)].kind, LocalKind::Param(Mode::Read | Mode::Mut));
            let mut work = vec![];
            if pl.root != crate::token::NOWHERE {
                self.reach_root(pl.root, is_param, &mut found, &mut work);
            }
            let more = work.iter().fold(Set::EMPTY, |s, t| {
                let t = self.s.sets.one(*t);
                self.union(s, t)
            });
            self.reach_shared(more, &mut found);
        }
        found
    }
    pub fn hands_owners(&mut self, t: Ty) -> bool {
        let k = self.props(t);
        let content = storable(self.p, self.props_for(t), t);
        k & props::CHANNELS != 0 && (content == t || self.props(content) & props::O != 0)
    }
    pub fn known_through(&mut self, from: Val, v: Val) -> Val {
        let kept = from.all(&mut self.s.sets);
        let kept = self.regions(kept);
        Val { owned: self.union(v.owned, kept), home: self.union(v.home, from.home), ..v }
    }
    pub fn known_to_asker(&mut self, given: &[ClosureId], t: Ty) -> Val {
        let mut v = Val::NONE;
        for c in given {
            let closure = &self.b.closures[*c];
            for cap in &closure.captures {
                let l = cap.local;
                if self.is_callback(self.b.locals[l].ty) {
                    let c = self.s.state.cells[l.0 as usize];
                    v = self.known_through(c.val, v);
                    continue;
                }
                if !self.is_shared(self.b.locals[l].ty) {
                    continue;
                }
                let mut found = Reached::default();
                let c = self.s.state.cells[l.0 as usize];
                let behind = c.val.all(&mut self.s.sets);
                let behind = self.union(behind, c.place);
                self.reach_shared(behind, &mut found);
                let roots = found.locals.into_iter().chain(found.params.into_iter().map(|l| l.0)).chain((!self.only_refers(l)).then_some(l.0));
                for r in roots.collect::<Vec<_>>() {
                    if !self.is_body_local(r) || !self.hands_owners(self.b.locals[LocalId(r)].ty) {
                        continue;
                    }
                    let c = self.s.state.cells[r as usize];
                    v = self.known_through(c.val, v);
                }
            }
            let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
            for s in &closure.needs {
                if matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                    let own = self.alloc_region();
                    v.owned = self.union(v.owned, own);
                } else if !(Builder { p: self.p, props: &mut self.s.props }).hands_back(*s) {
                    let known = self.known_when_shared(t);
                    let views = self.service_views(*s);
                    v = self.join(v, known);
                    v.owned = self.union(v.owned, views);
                    v.home = self.union(v.home, views);
                }
            }
        }
        if v.home.is_empty() {
            v.home = self.alloc_region();
        }
        v.deep = v.owned;
        v
    }
    pub fn sharing(&mut self, op: &Operand) -> Vec<u32> {
        let found = self.reached_by(op);
        found.locals.into_iter().chain(found.passed).chain(found.params.into_iter().map(|l| l.0)).filter(|r| self.is_body_local(*r)).collect()
    }

    pub fn check_provided_sharing(&mut self, service: Ty, value: ExprId, val: Val) {
        if !self.reach || self.props(self.ty(value)) & props::CHANNELS == 0 {
            return;
        }
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let mut stored = Set::EMPTY;
        for used in self.captured_services(service, self.ty(value)) {
            let lent = if matches!(used.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                self.alloc_region()
            } else if self.lends_own_memory(used) {
                self.service_views(used)
            } else {
                continue;
            };
            stored = self.union(stored, lent);
        }
        self.hold(val, value);
        let v = Val { owned: stored, top: stored, deep: stored, home: Set::EMPTY, beside: Set::EMPTY };
        self.share_as(self.pending.len() - 1, v, self.span(value), true);
        self.pending.pop();
    }

    pub fn share(&mut self, operand: usize, v: Val, span: Span) {
        self.share_as(operand, v, span, false);
    }
    fn share_as(&mut self, operand: usize, v: Val, span: Span, is_provided: bool) {
        let op = self.pending[operand];
        if !self.reach || v.is_none() || op.poison != 0 {
            return;
        }
        self.lent.takes_all();
        self.shown.fills_cells = true;
        self.note_put_into_a_cell(&op, v);
        if self.props(op.ty) & props::FILLED_BY_RUNS != 0 && !self.link(&op, v, span) || self.props(op.ty) & props::CHANNELS == 0 {
            return;
        }
        let known = self.diags.len();
        let mut found = self.reached_by(&op);
        let behind = found.locals.iter().chain(&found.passed).copied().filter(|l| self.is_body_local(*l)).collect::<Vec<_>>();
        let is_known = !found.locals.is_empty() && !self.is_unnamed_copy(&op);
        let lenders = self.lenders(&op, &behind);
        found.params.extend(&lenders);
        let params = found.params.clone();
        self.share_with(found, op.ty, v, span);
        if self.diags.len() == known && !matches!(op.ty.kind(), TyKind::Ptr(_)) {
            self.check_outlives_channel(&op, (&behind, &params), (is_known, is_provided), v, span);
        }
    }
    pub fn held_by_every_channel(&mut self, op: &Operand) -> Option<Set> {
        let found = self.reached_by(op);
        if !found.params.is_empty() {
            return None;
        }
        let mut all: Option<Set> = None;
        for l in found.locals {
            if !self.is_body_local(l) {
                continue;
            }
            let v = self.s.state.cells[l as usize].val;
            let views = v.views(&mut self.s.sets);
            let sure = self.s.sets.without(views, v.beside);
            all = Some(match all {
                Some(known) => self.s.sets.intersect(known, sure),
                None => sure,
            });
        }
        all
    }
    fn is_unnamed_copy(&mut self, op: &Operand) -> bool {
        !self.hands_owners(op.ty) && op.val.owned.is_empty()
    }
    fn held_behind(&mut self, op: &Operand, behind: &[u32]) -> Set {
        behind.iter().fold(op.val.all(&mut self.s.sets), |held, l| {
            let all = self.s.state.cells[*l as usize].val.all(&mut self.s.sets);
            self.union(held, all)
        })
    }
    pub fn is_lent_by_a_service(&self, home: u32) -> bool {
        self.region_of(home) == Region::Unknown && matches!(self.s.tokens.all[home as usize], Token::Caller { alloc: false } | Token::Region { .. })
    }
    fn gives_channels(&mut self, t: Ty) -> bool {
        let Some(sig) = self.sig.filter(|_| is_generic(t)) else { return false };
        let named = sig.generics.bounds.iter().filter(|b| b.ty == t).flat_map(|b| dream_sema::resolve::with_supers(self.p, b.ty, b.trait_));
        let methods: Vec<DefId> = named.filter_map(|t| self.p.traits.get(&t.def)).flat_map(|t| t.methods.iter().map(|m| m.1)).collect();
        methods.into_iter().any(|m| {
            let sig = self.p.sig(m);
            let given = sig.params.iter().filter(|q| q.mode == Mode::Mut).map(|q| q.ty).chain([sig.ret]).chain(sig.fails.iter().copied());
            given.collect::<Vec<_>>().into_iter().any(|t| self.props(t) & props::CHANNELS != 0)
        })
    }
    pub fn lenders(&mut self, op: &Operand, behind: &[u32]) -> Vec<LocalId> {
        let held = self.held_behind(op, behind);
        let leads = props::REFS | props::CHANNELS | props::LINKS | self.props(op.ty) & props::GENERIC;
        let mut found = vec![];
        for t in self.s.sets.get(held).to_vec() {
            if let Token::Param { local, .. } = self.s.tokens.all[t as usize]
                && !found.contains(&local)
                && self.cells_handed_out_by(self.b.locals[local].ty).iter().any(|t| self.props(*t) & leads != 0 || self.gives_channels(*t))
            {
                found.push(local);
            }
        }
        found
    }
    pub fn lead_to_a_text_of_a_service(&mut self, op: &Operand, homes: &[u32], known: usize) {
        let stored = storable(self.p, self.props_for(op.ty), op.ty);
        if self.diags.len() == known || self.props(stored) & (props::V0 | props::V1) != 0 {
            return;
        }
        let lent: Vec<u32> = homes.iter().copied().filter(|h| self.is_lent_by_a_service(*h) && !self.s.sets.get(op.val.owned).contains(h)).collect();
        if let Some(name) = self.text_from(&lent) {
            let holder = self.p.ty_str(content(op.ty));
            self.diags[known].notes.push(format!("`{name}` comes from a service that also lends what is shared, and `{holder}` holds both: put in a copy of the text, `let copy = {name}.to_string()` and `copy[..]`"));
        }
    }
    fn text_from(&mut self, lent: &[u32]) -> Option<dream_base::Symbol> {
        for l in self.locals.clone().into_iter().rev().filter(|l| self.is_body_local(*l)).collect::<Vec<_>>() {
            let all = self.s.state.cells[l as usize].val.all(&mut self.s.sets);
            let of = &self.b.locals[LocalId(l)];
            if matches!(of.ty.kind(), TyKind::Str) && of.name != sym::EMPTY && self.s.sets.get(all).iter().any(|t| lent.contains(t)) {
                return Some(of.name);
            }
        }
        None
    }
    fn may_show_a_cell(&mut self, t: Ty) -> bool {
        let leads = props::REFS | props::CHANNELS | props::GENERIC | props::LINKS;
        self.is_callback(t) || matches!(t.kind(), TyKind::Closure(..)) || self.props(t) & leads != 0 && (!self.is_shared(t) || self.has_cells_for_memory(t, 0))
    }
    fn service_may_show_a_cell(&mut self, service: Ty) -> bool {
        let TyKind::Service(d, args) = service.kind() else { return true };
        if self.p.lang.items.get(&sym::ALLOC) == Some(&d) || (Builder { p: self.p, props: &mut self.s.props }).hands_back(service) {
            return false;
        }
        let Some(service) = self.p.services.get(&d) else { return true };
        let methods: Vec<DefId> = service.methods.iter().map(|m| m.1).collect();
        methods.into_iter().any(|m| {
            let sig = self.p.sig(m);
            let given = sig.params.iter().skip(sig.has_self as usize).map(|q| q.ty).chain([sig.ret]).chain(sig.fails.iter().copied());
            sig.generator.is_some() || given.collect::<Vec<_>>().into_iter().any(|t| self.may_show_a_cell(t.subst(args)))
        })
    }
    pub fn without_what_no_one_puts_in(&mut self, v: Val, root: u32, gives: [Ty; 2]) -> Val {
        let lent: Vec<u32> = self.runs.iter().flat_map(|r| &self.b.closures[r.closure].params).map(|q| q.local.0).collect();
        let is_lent = |c: &Self, t: u32| matches!(c.s.tokens.all[t as usize], Token::Param { local, .. } if lent.contains(&local.0));
        let all = v.all(&mut self.s.sets);
        if !self.s.sets.get(all).to_vec().into_iter().any(|t| is_lent(self, t)) {
            return v;
        }
        let near = self.locals.iter().copied().filter(|l| *l != root && self.is_body_local(*l)).chain(lent.iter().copied()).map(|l| self.b.locals[LocalId(l)].ty);
        let is_running = |t: Ty| matches!(t.kind(), TyKind::Closure(_, i, _) if self.runs.iter().any(|r| r.closure.0 == i));
        let near: Vec<Ty> = near.chain(gives).chain(self.pending.iter().filter(|op| op.place.is_none_or(|pl| pl.root != root) && !is_running(op.ty)).map(|op| op.ty)).collect();
        let services: Vec<Ty> = self.sig.iter().flat_map(|s| s.needs.iter().copied()).chain(self.provides.iter().map(|x| x.0)).collect();
        if near.into_iter().any(|t| self.may_show_a_cell(t)) || services.into_iter().any(|s| self.service_may_show_a_cell(s)) {
            return v;
        }
        let mut without = |s: Set| {
            let kept: Vec<u32> = self.s.sets.get(s).to_vec().into_iter().filter(|t| !is_lent(self, *t)).collect();
            self.s.sets.intern(&kept)
        };
        Val { owned: without(v.owned), top: without(v.top), deep: without(v.deep), ..v }
    }
    pub fn homes_of_channels(&mut self, v: Val, t: Ty) -> Set {
        let is_owned = !v.owned.is_empty() && self.types_in(vec![t]).into_iter().all(|x| !matches!(x.kind(), TyKind::View(_) | TyKind::Slice(_) | TyKind::MutRef(_) | TyKind::Ptr(_)) && !crate::unseen::is_open(x) || self.props(x) & props::CHANNELS == 0 && !self.hands_out_cells(x));
        if is_owned { v.owned } else { v.all(&mut self.s.sets) }
    }
    pub fn may_own_what_many_lead_to(&mut self, t: Ty) -> bool {
        let p = self.p;
        self.props_for(t).is_filled_through_many(p, t)
    }
    fn check_outlives_channel(&mut self, op: &Operand, (behind, params): (&[u32], &[LocalId]), (is_known, is_provided): (bool, bool), v: Val, span: Span) {
        let held = self.held_behind(op, behind);
        let accepted = self.accepted(v, op.ty);
        let given = accepted.all(&mut self.s.sets);
        let homes = behind.iter().fold(self.homes_of_channels(op.val, op.ty), |all, l| {
            let of = self.homes_of_channels(self.s.state.cells[*l as usize].val, self.b.locals[LocalId(*l)].ty);
            self.union(all, of)
        });
        let all = self.s.sets.get(given).to_vec();
        self.note_put_through_params(params, &all, op.ty);
        let homes = self.regions(homes);
        let homes = self.that_may_hold_cells(homes);
        let homes = self.s.sets.get(homes).to_vec();
        let mut handed = Set::EMPTY;
        for l in params {
            if self.param_index(*l).is_some() {
                continue;
            }
            let all = self.s.state.cells[l.0 as usize].val.all(&mut self.s.sets);
            handed = self.union(handed, all);
        }
        let homes: Vec<u32> = homes.into_iter().filter(|h| !self.s.sets.get(handed).contains(h)).collect();
        let others: Vec<u32> = homes.into_iter().filter(|h| !matches!(self.s.tokens.all[*h as usize], Token::Param { local, .. } if params.contains(&local))).collect();
        let is_one_of_many = self.may_own_what_many_lead_to(op.ty);
        for t in self.s.sets.get(given).to_vec() {
            let is_loan = matches!(self.s.tokens.all[t as usize], Token::Loan { .. });
            let is_owned = self.s.sets.get(accepted.owned).contains(&t);
            let is_view = self.s.sets.get(accepted.deep).contains(&t);
            let is_expected = (is_known || is_owned && (!is_view || !matches!(self.s.tokens.all[t as usize], Token::Param { slot, .. } if slot as usize != OWNED)) && self.s.sets.get(held).contains(&t)) && (is_provided || !others.iter().any(|h| self.lenders_of_channels.contains(h)));
            let is_in_doubt = is_expected && is_one_of_many && !others.iter().all(|h| *h == t || self.outlives_cell(t, *h));
            let is_expected = is_expected && !is_in_doubt;
            let is_judged_by_its_home = is_owned && !is_loan && held.is_empty();
            let may_stay = is_judged_by_its_home || !params.is_empty() && others.is_empty() || !is_loan && (is_expected || (!others.is_empty() || self.p.is_trusted(self.def)) && others.iter().all(|h| self.outlives_cell(t, *h)));
            if !may_stay {
                let known = self.diags.len();
                self.report_shared_store(t, op.ty, span);
                if self.diags.len() > known && is_in_doubt {
                    self.diags[known].notes.push("one that was made before the block may be meant here: if all were made in it, do this in a function of its own, where there is only one `Alloc`".into());
                }
                if self.diags.len() > known && others.iter().any(|h| self.is_lent_by_a_service(*h)) {
                    self.diags[known].notes.push("what a service lends lies beside the channel or the lock here: do this in a function that takes it as a parameter".into());
                }
                self.lead_to_a_text_of_a_service(op, &others, known);
                return;
            }
        }
        if !is_known {
            let given = self.views_of_the_caller(accepted);
            let beside = behind.iter().fold(op.val.beside, |all, l| self.union(all, self.s.state.cells[*l as usize].val.beside));
            if let Some(token) = self.never_expected(op.ty, given, (held, beside), held, (behind, op.expr, span)) {
                self.report_never_expected(token, op.ty, span);
            }
        }
    }
    pub fn cells_handed_out_by(&mut self, t: Ty) -> Arc<[Ty]> {
        let is_the_same_everywhere = !t.has(flags::PARAM | flags::ASSOC | flags::OPAQUE | flags::CLOSURE | flags::INFER);
        let known = if is_the_same_everywhere { self.s.handed_out.get(&t) } else { self.handed_out.get(&t) };
        if let Some((known, reads)) = known {
            replay(reads);
            return known.clone();
        }
        let (found, reads) = tracked(|| self.find_cells_handed_out_by(t));
        let found: Arc<[Ty]> = found.into();
        if is_the_same_everywhere { &mut self.s.handed_out } else { &mut self.handed_out }.insert(t, (found.clone(), reads));
        found
    }
    fn find_cells_handed_out_by(&mut self, t: Ty) -> Vec<Ty> {
        let none = Generics::default();
        let generics = self.sig.map_or(&none, |s| &s.generics);
        let given = std::cell::RefCell::new(vec![]);
        let (mut asked, mut next) = (vec![content(t)], 0);
        while let Some(t) = asked.get(next).copied() {
            next += 1;
            crate::flow::leads_to_one(self.p, t, &|t| {
                match t.kind() {
                    TyKind::Closure(_, i, _) if let Some(c) = self.b.closures.raw.get(i as usize) => {
                        let params = c.params.iter().filter(|q| q.mode == Mode::Mut).map(|q| self.b.locals[q.local].ty);
                        given.borrow_mut().extend(params.chain([c.ret]).chain(c.fails.iter().copied()));
                    }
                    _ => {
                        if let Some(ft) = crate::flow::callback_type(t, generics) {
                            given.borrow_mut().extend(ft.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied()));
                        } else if is_generic(t) {
                            given.borrow_mut().push(t);
                        }
                    }
                }
                false
            });
            for t in given.borrow().iter() {
                let t = content(self.item_given_by(*t).unwrap_or(*t));
                if !asked.contains(&t) {
                    asked.push(t);
                }
            }
        }
        let all: Vec<Ty> = given.into_inner().into_iter().map(|t| self.item_given_by(t).unwrap_or(t)).collect();
        all.into_iter().filter(|t| self.props(*t) & (props::REFS | props::CHANNELS | props::LINKS | props::GENERIC) != 0).collect()
    }
    pub fn hands_out_only_what_is_generic(&mut self, t: Ty) -> bool {
        self.cells_handed_out_by(t).iter().all(|t| is_generic(*t))
    }
    pub fn hands_out_cells(&mut self, t: Ty) -> bool {
        !self.cells_handed_out_by(t).is_empty()
    }
    pub fn only_makes_cells(&mut self, op: &Operand) -> bool {
        let t = if let TyKind::View(x) = op.ty.kind() { x } else { op.ty };
        match t.kind() {
            TyKind::Closure(_, i, _) => self.is_closure_that_only_makes(i),
            _ => op.val.top.is_empty() && op.val.deep.is_empty() || op.expr.is_some() && self.is_made_of_makers(op.expr),
        }
    }
    fn is_closure_that_only_makes(&mut self, i: u32) -> bool {
        let Some(c) = self.b.closures.raw.get(i as usize) else { return false };
        let taken: Vec<Ty> = c.captures.iter().map(|q| self.b.locals[q.local].ty).chain(c.copies.iter().map(|q| self.ty(q.1))).collect();
        let leads = props::REFS | props::CHANNELS | props::LINKS | props::GENERIC | props::SHARED;
        c.needs.iter().all(|s| self.is_alloc(*s)) && taken.into_iter().all(|t| self.props(t) & leads == 0 && !self.is_callback(t))
    }
    pub fn is_made_of_makers(&mut self, e: ExprId) -> bool {
        let e = self.value_of(e);
        if !self.hands_out_cells(self.ty(e)) {
            return true;
        }
        let parts: Vec<ExprId> = match self.b.exprs[e].kind {
            ExprKind::Closure(c) => return self.is_closure_that_only_makes(c.0),
            ExprKind::Adt { fields, base, .. } if base.is_none() => self.b.field_inits[fields].iter().map(|f| f.value).collect(),
            ExprKind::Tuple(list) | ExprKind::Array(list) | ExprKind::VecLit(list) => self.b.expr_lists[list].to_vec(),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if self.hands_on_what_it_gets(def) => self.b.args[args].iter().map(|a| a.value).collect(),
            ExprKind::Local(l) if !self.b.locals[l].mutable => match self.first_value_of(l) {
                Some(value) => vec![value],
                None => return false,
            },
            _ => return false,
        };
        parts.into_iter().all(|x| self.is_made_of_makers(x))
    }
    fn hands_on_what_it_gets(&self, def: DefId) -> bool {
        let sig = self.p.sig(def);
        let leads = |t: Ty| crate::flow::leads_to_one(self.p, t, &|t| !matches!(t.kind(), TyKind::Param(..) | TyKind::Adt(..)));
        sig.needs.iter().all(|s| self.is_alloc(*s)) && !leads(sig.ret)
    }
    pub fn first_value_of(&self, l: LocalId) -> Option<ExprId> {
        self.b.stmts.raw.iter().find_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if init.is_some() && matches!(self.b.pats[pat].kind, PatKind::Bind { local, sub } if local == l && sub.is_none()) => Some(init),
            _ => None,
        })
    }
    pub fn share_with_what_it_hands_out(&mut self, op: Operand, cells: &[Ty], gather: &mut dyn FnMut(&mut Self, Ty) -> Val, span: Span) {
        let op = if self.fills_only_itself && !op.val.owned.is_empty() { Operand { val: Val { top: Set::EMPTY, deep: Set::EMPTY, ..op.val }, ..op } } else { op };
        let found = self.reached_by(&op);
        let held = op.val.all(&mut self.s.sets);
        let mut homes = self.regions(held);
        for l in found.locals.iter().chain(&found.passed).copied().filter(|l| self.is_body_local(*l)).collect::<Vec<_>>() {
            let all = self.s.state.cells[l as usize].val.all(&mut self.s.sets);
            let all = self.regions(all);
            homes = self.union(homes, all);
        }
        let closure = match content(op.ty).kind() {
            TyKind::Closure(_, i, _) => self.b.closures.raw.get(i as usize).filter(|c| !c.fails.iter().any(|t| cells.contains(t))),
            _ => None,
        };
        for t in cells {
            let (mut homes, mut val) = (homes, op.val);
            if let Some(c) = closure {
                let produced = if self.props(*t) & (props::REFS | props::O) == props::REFS | props::O { op.val.owned } else { self.union(op.val.owned, op.val.deep) };
                let produced = self.regions(produced);
                if !produced.is_empty() {
                    homes = produced;
                    val.top = val.deep;
                } else if c.ret != *t {
                    continue;
                }
            }
            let stored = if self.is_shared(*t) { storable(self.p, self.props_for(*t), *t) } else { *t };
            let v = if self.props(stored) & props::SLOTS == 0 { Val::NONE } else { gather(self, stored) };
            let known = self.diags.len();
            let place = op.place.filter(|pl| self.is_body_local(pl.root));
            let handed = Operand { place, ty: *t, val: Val { owned: homes, ..val }, ..op };
            if self.props(*t) & (props::REFS | props::CHANNELS) == 0 {
                self.put_behind_a_generic(&handed, v, span);
            } else {
                self.pending.push(handed);
                self.share(self.pending.len() - 1, v, span);
                self.pending.pop();
            }
            if self.diags.len() > known {
                return;
            }
        }
    }
    fn put_behind_a_generic(&mut self, op: &Operand, v: Val, span: Span) {
        let known = self.diags.len();
        self.lent.takes_all();
        self.shown.fills_cells = true;
        self.note_put_into_a_cell(op, v);
        let v = Val { deep: v.all(&mut self.s.sets), ..Val::NONE };
        for l in self.lenders(op, &[]) {
            if !v.is_none() && self.param_index(l).is_some() && self.diags.len() == known {
                self.check_store_behind_param(l, v, true, span);
            }
        }
    }
    pub fn puts_in(&mut self, op: &Operand, v: Val, span: Span) -> bool {
        let known = self.diags.len();
        self.lent.takes_all();
        self.shown.fills_cells = true;
        self.note_put_into_a_cell(op, v);
        if self.props(op.ty) & (props::FILLED_BY_RUNS | props::GENERIC) != 0 && !self.link(op, v, span) {
            return false;
        }
        if self.props(op.ty) & props::CHANNELS != 0 {
            let found = self.reached_by(op);
            self.share_with(found, op.ty, v, span);
        }
        self.diags.len() == known
    }
    pub fn share_behind(&mut self, operand: usize, v: Val, span: Span) {
        let op = self.pending[operand];
        if !self.reach || v.is_none() || op.poison != 0 || self.diags.iter().any(|d| d.span == span) {
            return;
        }
        self.lent.takes_all();
        self.shown.fills_cells = true;
        self.note_put_into_a_cell(&op, v);
        let mut found = Reached::default();
        let held = op.val.all(&mut self.s.sets);
        self.reach_shared(held, &mut found);
        self.share_with(found, op.ty, v, span);
    }
    fn share_with(&mut self, found: Reached, t: Ty, v: Val, span: Span) {
        for l in found.params {
            let of = self.b.locals[l].ty;
            let is_handed_out = self.is_handed_out_by(l, t);
            let is_out_of_a_generic = is_generic(content(of)) && !self.is_callback(of) && content(of) != content(t);
            let v = if is_handed_out || is_out_of_a_generic { self.accepted(v, content(t)) } else { v };
            let mut given = self.accepted(v, of);
            if is_handed_out || is_out_of_a_generic {
                let tokens = &self.s.tokens;
                given.owned = self.s.sets.filter(given.owned, |t| match tokens.all[t as usize] {
                    Token::Param { local, .. } => local != l,
                    Token::Caller { alloc } => !alloc || !is_out_of_a_generic,
                    _ => true,
                });
            }
            if self.is_callback(of) || self.props(of) & (props::REFS | props::CHANNELS | props::LINKS | props::GENERIC) == 0 && self.hands_out_cells(of) {
                given = Val { deep: given.all(&mut self.s.sets), ..Val::NONE };
            }
            let known = self.diags.len();
            if !self.is_seen_as_a_cell(l, given, true, span) {
                return;
            }
            self.check_store_behind_param(l, given, is_handed_out, span);
            if self.diags.len() > known {
                return;
            }
        }
        if !found.locals.is_empty() {
            self.check_outlives_sharing(&found.locals, t, v, span);
        }
    }
    fn props_in_cells(&mut self, t: Ty) -> u32 {
        if !self.is_shared(t) {
            return self.props(t);
        }
        let kept = storable(self.p, self.props_for(t), t);
        if kept == content(t) {
            return self.props(t);
        }
        let k = self.props(kept);
        k | if k & (props::V0 | props::V1) != 0 { props::V1 } else { 0 }
    }
    pub fn accepted(&mut self, v: Val, t: Ty) -> Val {
        let k = self.props_in_cells(t);
        let views = v.views(&mut self.s.sets);
        let keep = |s: Set, bits: u32| if k & bits != 0 { s } else { Set::EMPTY };
        let deep = keep(views, props::V1);
        Val { owned: keep(v.owned, props::O | props::VIEWS_OWNED), top: deep, deep, home: Set::EMPTY, beside: v.beside }
    }
    fn views_of_the_caller(&mut self, v: Val) -> Set {
        let views = v.views(&mut self.s.sets);
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| match tokens.all[t as usize] {
            Token::Param { slot, .. } => slot as usize != OWNED,
            Token::Caller { alloc } => alloc,
            _ => false,
        })
    }
    pub fn only_of_params(&mut self, views: Set) -> Set {
        let tokens = &self.s.tokens;
        self.s.sets.filter(views, |t| matches!(tokens.all[t as usize], Token::Param { .. }))
    }
    pub fn are_of_params(&self, homes: Set) -> bool {
        self.s.sets.get(homes).iter().all(|h| matches!(self.s.tokens.all[*h as usize], Token::Param { .. }))
    }
    pub fn never_expected(&mut self, t: Ty, given: Set, (held, beside): (Set, Set), homes: Set, (roots, asked, span): (&[u32], ExprId, Span)) -> Option<u32> {
        let homes = if homes.is_empty() { held } else { homes };
        let of_params = (!homes.is_empty() || self.p.is_trusted(self.def)) && self.are_of_params(homes);
        if !self.diags.is_empty() || of_params {
            return None;
        }
        let all = self.known_to_cells(t, false, false).all(&mut self.s.sets);
        let all = self.that_cells_may_keep(homes, all);
        let beside = self.s.sets.intersect(beside, given);
        let unsure = if beside.is_empty() { beside } else { self.not_let_out(t, beside, homes, (roots, asked, span)) };
        if !beside.is_empty() {
            roots.iter().for_each(|l| self.now_lies_behind(*l, beside));
        }
        let sets = &self.s.sets;
        sets.get(given).iter().copied().find(|t| sets.get(all).contains(t) && (!sets.get(held).contains(t) || sets.get(unsure).contains(t)))
    }
    fn now_lies_behind(&mut self, l: u32, views: Set) {
        if !self.is_body_local(l) {
            return;
        }
        let mut c = self.s.state.cells[l as usize];
        let v = Val { top: views, deep: views, ..Val::NONE };
        let v = self.mask(v, self.b.locals[LocalId(l)].ty);
        c.val = self.join(c.val, v);
        self.s.state.set(l as usize, c);
    }
    fn not_let_out(&mut self, t: Ty, views: Set, homes: Set, (roots, asked, span): (&[u32], ExprId, Span)) -> Set {
        let mut out = Set::EMPTY;
        let ret = self.sig.map_or(Ty::UNIT, |s| s.ret);
        if self.is_shared(ret) {
            let known = self.known_when_shared(t).all(&mut self.s.sets);
            let hidden = self.not_known_to_a_neighbour(t, views, (roots, asked));
            out = self.s.sets.without(hidden, known);
        }
        for l in self.b.params.to_vec() {
            let Some(i) = self.param_index(l) else { continue };
            let of = self.b.locals[l].ty;
            let is_filled = self.is_callback(of) || self.kind_of(l.0) == Some(LocalKind::Param(Mode::Mut)) && self.props(of) & (props::REFS | props::CHANNELS | props::GENERIC) != 0;
            if !is_filled && !self.may_lie_in_a_cell_of(of, t) {
                continue;
            }
            let mask = self.flow.and_then(|f| f.params.get(i).copied()).map_or(0, |s| s[TOP] | s[DEEP]);
            let cells = self.s.sets.get(homes);
            let is_of_it = cells.iter().any(|h| matches!(self.s.tokens.all[*h as usize], Token::Param { local, .. } if local == l));
            if !is_of_it && !cells.iter().any(|h| self.permitted(*h, mask, false)) {
                continue;
            }
            for x in self.s.sets.get(views).to_vec() {
                let one = self.s.sets.one(x);
                if self.first_forbidden(one, mask, false).is_none() {
                    continue;
                }
                if is_of_it || is_filled {
                    out = self.union(out, one);
                } else {
                    self.unsure.push(Unsure { param: l, homes, token: x, ty: t, span });
                }
            }
        }
        out
    }
    pub fn check_unsure(&mut self) {
        for u in std::mem::take(&mut self.unsure) {
            let filled = self.filled.iter().filter(|f| f.0 == u.param).map(|f| f.1).collect::<Vec<_>>();
            let is_put_there = filled.into_iter().any(|with| !self.s.sets.intersect(with, u.homes).is_empty());
            if is_put_there && self.diags.is_empty() {
                self.report_never_expected(u.token, u.ty, u.span);
            }
        }
    }
    fn not_known_to_a_neighbour(&mut self, t: Ty, views: Set, (roots, asked): (&[u32], ExprId)) -> Set {
        let mut neighbours = vec![];
        for l in self.locals.clone() {
            if self.is_body_local(l) && !roots.contains(&l) && !self.b.params.contains(&LocalId(l)) {
                neighbours.push((self.s.state.cells[l as usize].val, self.b.locals[LocalId(l)].ty));
            }
        }
        let is_asked = |op: &&Operand| op.expr == asked || op.place.is_some_and(|pl| roots.contains(&pl.root));
        neighbours.extend(self.pending.iter().filter(|op| !is_asked(op)).map(|op| (op.val, op.ty)));
        let mut hidden = Set::EMPTY;
        for (v, of) in neighbours {
            if hidden == views {
                break;
            }
            let leads = props::REFS | props::CHANNELS | props::GENERIC | props::LINKS;
            if self.props(of) & leads == 0 && !self.is_callback(of) && !matches!(of.kind(), TyKind::Closure(..)) && !self.may_lie_in_a_cell_of(of, t) {
                continue;
            }
            let seen = v.views(&mut self.s.sets);
            let seen = self.s.sets.without(seen, v.beside);
            let more = self.s.sets.without(views, seen);
            hidden = self.union(hidden, more);
        }
        hidden
    }
    pub fn report_never_expected(&mut self, token: u32, t: Ty, span: Span) {
        let known = self.known_when_shared(t).all(&mut self.s.sets);
        if !self.s.sets.get(known).contains(&token) {
            self.report_unlisted(Origin::RESULT, token, span);
        }
        if self.diags.is_empty() {
            match self.props(t) & props::CHANNELS {
                0 => self.report_link(token, (t, ExprId::NONE), &[], span),
                _ => self.report_shared_store(token, t, span),
            }
        }
    }
    fn check_outlives_sharing(&mut self, roots: &[u32], t: Ty, v: Val, span: Span) {
        let mut holders = vec![];
        for r in roots {
            if self.is_body_local(*r) {
                let c = self.s.state.cells[*r as usize];
                holders.push((c.val.all(&mut self.s.sets), c.val.beside, self.b.locals[LocalId(*r)].ty));
            }
        }
        let locals = holders.len();
        for i in 0..self.holders.len() {
            let h = self.holders[i];
            if self.is_body_local(h) {
                let c = self.s.state.cells[h as usize];
                let all = c.val.all(&mut self.s.sets);
                holders.push((self.union(all, c.place), c.val.beside, self.b.locals[LocalId(h)].ty));
            }
        }
        for op in self.pending.clone() {
            holders.push((op.val.all(&mut self.s.sets), op.val.beside, op.ty));
        }
        for (i, (known, beside, holder)) in holders.into_iter().enumerate() {
            let first = i < locals;
            if first && known.is_empty() {
                continue;
            }
            let aliases = |c: &Self| c.s.sets.get(known).iter().any(|t| matches!(c.s.tokens.all[*t as usize], Token::Loan { root, .. } if roots.contains(&root)));
            if !first && (!aliases(self) || self.props(holder) & (props::SHARED | props::CONFINED) == 0 && !matches!(holder.kind(), TyKind::Closure(..))) {
                continue;
            }
            let accepted = self.accepted(v, if first { holder } else { t });
            let given = accepted.all(&mut self.s.sets);
            let tokens = &self.s.tokens;
            let kept = self.s.sets.get(known);
            let of_caller = |t: &u32| self.region_of(*t) == Region::Caller;
            let is_kept = |t: &u32| kept.contains(t) || of_caller(t) && kept.iter().any(of_caller);
            let late = self.s.sets.get(given).iter().copied().find(|t| matches!(tokens.all[*t as usize], Token::Loan { .. }) || !is_kept(t));
            if let Some(token) = late {
                return self.report_shared_store(token, t, span);
            }
            let given = self.views_of_the_caller(accepted);
            if first && let Some(token) = self.never_expected(t, given, (known, beside), known, (roots, ExprId::NONE, span)) {
                return self.report_never_expected(token, t, span);
            }
        }
    }
}

pub fn reaches_io(p: &Program, sig: &FnSig) -> bool {
    let io = p.lang.items.get(&sym::IO).copied();
    let plain_self = sig.has_self && sig.params.first().is_some_and(|q| q.mode == Mode::Read);
    plain_self && sig.needs.iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == io))
}
pub fn may_reach_channels(p: &Program, trait_: DefId) -> bool {
    let mut seen = vec![trait_];
    let mut next = 0;
    while next < seen.len() {
        let Some(t) = p.traits.get(&seen[next]) else { return false };
        if t.methods.iter().filter_map(|m| p.fns.get(&m.1)).any(|sig| reaches_io(p, sig)) {
            return true;
        }
        let supers = t.supers.iter().map(|s| s.def).filter(|s| !seen.contains(s)).collect::<Vec<_>>();
        seen.extend(supers);
        next += 1;
    }
    false
}
pub fn may_hold_channels(p: &Program, env: &[Bound], t: Ty) -> bool {
    if let TyKind::Any(any) = t.kind() {
        return dream_sema::any::parts(any).any(|(d, _)| may_reach_channels(p, d));
    }
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) && (env.iter().any(|b| b.ty == t && may_reach_channels(p, b.trait_.def)) || dream_sema::resolve::promised(p, t).any(|b| may_reach_channels(p, b.def)))
}

pub fn content(t: Ty) -> Ty {
    match t.kind() {
        TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) => content(x),
        _ => t,
    }
}
pub fn storable(p: &Program, props: &mut Props, t: Ty) -> Ty {
    if let Some(known) = props.stored.get(&t) {
        return *known;
    }
    let mut parts = vec![];
    let stored = if gather_content(p, props, t, 0, &mut parts) { Ty::tuple(&parts) } else { content(t) };
    props.stored.insert(t, stored);
    stored
}
fn gather_content(p: &Program, props: &mut Props, t: Ty, depth: u32, parts: &mut Vec<Ty>) -> bool {
    if props.of(p, t) & props::SHARED == 0 {
        return true;
    }
    match t.kind() {
        TyKind::View(x) | TyKind::Slice(x) | TyKind::MutRef(x) | TyKind::Array(x, _) => gather_content(p, props, x, depth, parts),
        TyKind::Tuple(ts) => ts.iter().all(|x| gather_content(p, props, *x, depth, parts)),
        TyKind::Adt(d, args) if p.defs[d].sealed && !args.is_empty() && props.of(p, Ty::adt(d, &vec![Ty::UNIT; args.len()])) & (props::V1 | props::VIEWS_OWNED) == 0 => {
            parts.extend_from_slice(args);
            args.iter().all(|x| gather_content(p, props, *x, depth, parts))
        }
        TyKind::Adt(d, args) if depth < 8 && !p.defs[d].sealed => p.adts[&d].variants.iter().flat_map(|v| &v.fields).all(|f| gather_content(p, props, f.held().subst(args), depth + 1, parts)),
        _ => false,
    }
}
