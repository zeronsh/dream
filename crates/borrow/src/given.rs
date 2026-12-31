use crate::check::{Checker, Operand, Place, Reach};
use crate::flow::{callback_type, Builder, DEEP, Flows, OWNED, TOP};
use crate::path::Path;
use crate::props;
use crate::sets::Set;
use crate::state::{Cell, Val};
use crate::token::Token;
use dream_base::{Span, sym};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Holder {
    Here(usize),
    Callers,
    Captured,
    CallersOfCallback(usize),
}

pub fn gives(p: &Program, props: &mut props::Props, service: DefId, sig: &FnSig) -> bool {
    p.services.contains_key(&service) && !p.defs[service].sealed && sig.params.iter().any(|q| q.mode == Mode::Move && props.of(p, q.ty) & props::SLOTS != 0)
}

impl<'a> Checker<'a> {
    fn given_bits(&mut self, service: Ty) -> u32 {
        let TyKind::Service(d, args) = service.kind() else { return 0 };
        let p = self.p;
        let methods = p.services.get(&d).filter(|_| !p.defs[d].sealed).map_or(&[][..], |s| &s.methods);
        let moved = methods.iter().filter_map(|(_, m)| p.fns.get(m)).flat_map(|s| &s.params).filter(|q| q.mode == Mode::Move);
        moved.fold(0, |bits, q| bits | self.s.props.of(p, q.ty.subst(args)) & (props::SLOTS | props::GROWS))
    }

    fn keeps_nothing_given(&mut self, service: Ty) -> bool {
        let Holder::Here(i) = self.holder_of(service) else { return false };
        let TyKind::Service(d, args) = service.kind() else { return false };
        let handler = self.b.locals[self.provides[i].1].ty;
        if self.props(handler) & props::COPIED_OWNERS != 0 {
            return false;
        }
        let (p, Some(sig)) = (self.p, self.sig) else { return false };
        let Some(sv) = p.services.get(&d) else { return false };
        let moved: Vec<Ty> = sv.methods.iter().filter_map(|(_, m)| p.fns.get(m)).flat_map(|s| &s.params).filter(|q| q.mode == Mode::Move).map(|q| q.ty).collect();
        moved.into_iter().all(|t| match t.kind() {
            TyKind::Param(i, _) if let Some(t) = args.get(i as usize) => self.props(*t) & props::SLOTS == 0 || Builder { p, props: &mut self.s.props }.is_never_taken_apart(*t, &sig.generics),
            _ => self.props(t.subst(args)) & props::SLOTS == 0,
        })
    }

    fn holder_of(&self, service: Ty) -> Holder {
        if let Some(i) = self.provides.iter().rposition(|x| x.0 == service) {
            return if self.giver(self.provides[i].1).is_some() { Holder::CallersOfCallback(i) } else { Holder::Here(i) };
        }
        let TyKind::Service(d, _) = service.kind() else { return Holder::Captured };
        let is_it = |t: &&Ty| matches!(t.kind(), TyKind::Service(s, _) if s == d);
        let (contract, is_handler) = Flows::contract(self.p, self.def);
        let own = self.sig.map_or(0, |s| s.needs.iter().filter(is_it).count());
        if !is_handler || own == 1 && self.p.fns.get(&contract).is_some_and(|s| s.needs.iter().any(|t| is_it(&t))) {
            Holder::Callers
        } else {
            Holder::Captured
        }
    }
    fn giver(&self, handler: LocalId) -> Option<&'a Closure> {
        self.runs.iter().map(|r| &self.b.closures[r.closure]).find(|c| c.given.iter().any(|g| g.1 == handler))
    }
    fn alloc_given_beside(&self, handler: LocalId) -> Option<LocalId> {
        self.giver(handler)?.given.iter().find(|g| self.is_alloc(g.0)).map(|g| g.1)
    }
    pub fn is_alloc(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if Some(d) == self.p.lang.items.get(&sym::ALLOC).copied())
    }
    fn region_around(&mut self, provided: usize) -> Set {
        let around = self.provides[..provided].iter().rev().find(|x| self.is_alloc(x.0)).map(|x| x.1);
        self.token(around.map_or(Token::Caller { alloc: true }, |handler| Token::Region { handler }))
    }

    pub fn give_to_services(&mut self, callee: Callee, sig: Option<&FnSig>, targs: Tys, first: usize, span: Span) {
        if !self.reach {
            return;
        }
        let allocates = self.hands_alloc(callee, sig);
        for s in self.handed_over(callee, sig) {
            self.give_all_to(s.subst(targs), sig, allocates, targs, first, span);
        }
        let Some(sig) = sig else { return };
        let Callee::Service { service, method, .. } = callee else { return };
        if self.is_alloc(service) {
            return;
        }
        if self.p.has_body(method) {
            self.give_all_to(service, Some(sig), allocates, targs, first, span);
        }
        let mut given = Val::NONE;
        for (i, q) in sig.params.iter().enumerate().filter(|(_, q)| q.mode == Mode::Move) {
            if let Some(op) = self.pending.get(first + i).copied() {
                let v = self.mask(op.val, q.ty.subst(targs));
                given = self.join(given, v);
            }
        }
        let TyKind::Service(d, _) = service.kind() else { return };
        if gives(self.p, &mut self.s.props, d, sig) {
            if self.keeps_nothing_given(service) {
                given = Val::NONE;
            }
            self.give(service, given, allocates, span);
        }
    }

    fn hands_nothing_over(&mut self, sig: &FnSig, i: usize, targs: Tys) -> bool {
        let Some(q) = sig.params.get(i).filter(|q| q.mode == Mode::Read) else { return false };
        let Some(ft) = callback_type(q.ty, &sig.generics) else { return false };
        let handed = ft.params.iter().filter(|q| q.0 == Mode::Mut).map(|q| q.1).chain([ft.ret]).chain(ft.fails.iter().copied());
        handed.fold(0, |k, t| k | self.props(t.subst(targs))) & props::SLOTS == 0
    }
    fn give_all_to(&mut self, service: Ty, sig: Option<&FnSig>, allocates: bool, targs: Tys, first: usize, span: Span) {
        let bits = self.given_bits(service);
        if bits & props::SLOTS == 0 {
            return;
        }
        if self.keeps_nothing_given(service) {
            return self.give(service, Val::NONE, allocates, span);
        }
        self.lent.takes_all();
        let (mut all, mut home) = (Set::EMPTY, Set::EMPTY);
        for i in first..self.pending.len() {
            if sig.is_some_and(|sig| self.hands_nothing_over(sig, i - first, targs)) {
                continue;
            }
            let op = self.pending[i];
            if op.mode == Mode::Read && self.props(op.ty) & props::GIVES_GROWN != 0 {
                home = self.union(home, op.val.home);
            }
            let is_callback = !op.ty.is_address() && matches!(op.ty.kind(), TyKind::Closure(..) | TyKind::Fn(_)) || self.is_callback(op.ty);
            let slots: &[usize] = match op.mode {
                _ if is_callback => &[OWNED, DEEP],
                Mode::Read if self.is_copy(op.ty) => &[OWNED, TOP, DEEP],
                Mode::Read if self.gives_memory_by_a_function(op.ty) => if bits & (props::V0 | props::V1) == 0 { &[OWNED] } else { &[OWNED, TOP, DEEP] },
                Mode::Read if bits & (props::V0 | props::V1) == 0 => continue,
                Mode::Read => &[TOP, DEEP],
                _ => &[OWNED, TOP, DEEP],
            };
            for slot in slots {
                let s = self.slot_of(&op, *slot);
                all = self.union(all, s);
            }
            if op.mode != Mode::Read || is_callback {
                home = self.union(home, op.val.home);
            }
        }
        let owned = if bits & props::O != 0 { self.regions(all) } else { Set::EMPTY };
        let views = if bits & (props::V0 | props::V1) != 0 { all } else { Set::EMPTY };
        let home = if bits & props::GROWS != 0 { home } else { Set::EMPTY };
        self.give(service, Val { owned, top: views, deep: views, home, beside: Set::EMPTY }, allocates, span);
    }

    fn give(&mut self, service: Ty, mut v: Val, allocates: bool, span: Span) {
        let here = self.alloc_region();
        let holder = self.holder_of(service);
        let around = match holder {
            Holder::Here(i) => self.region_around(i),
            Holder::CallersOfCallback(i) if let Some(handler) = self.alloc_given_beside(self.provides[i].1) => self.token(Token::Region { handler }),
            _ => self.token(Token::Caller { alloc: true }),
        };
        if allocates {
            if here != around {
                return self.report_given_elsewhere(service, span);
            }
            if holder == Holder::Captured {
                let t = self.s.sets.get(here)[0];
                return self.report_given(t, service, span);
            }
            (v.owned, v.deep, v.home) = (self.union(v.owned, here), self.union(v.deep, here), self.union(v.home, here));
        }
        let mut known = self.s.sets.get(v.owned).to_vec();
        known.retain(|t| self.is_known_by_its_home(*t));
        if !known.is_empty() {
            v.owned = self.s.sets.filter(v.owned, |t| !known.contains(&t));
        }
        let all = v.all(&mut self.s.sets);
        if let Some(t) = self.s.sets.get(all).to_vec().into_iter().find(|t| !self.outlives(*t, holder) && !self.is_given_out_by_a_parameter(*t, holder)) {
            return self.report_given(t, service, span);
        }
        let foreign = self.s.sets.get(v.home).iter().copied().find(|t| !self.s.sets.get(around).contains(t) && (matches!(holder, Holder::Here(_)) || !matches!(self.s.tokens.all[*t as usize], Token::Param { .. })));
        let foreign = foreign.or_else(|| self.s.sets.get(v.home).to_vec().into_iter().find(|t| self.is_from_hidden_runs(*t)));
        if foreign.is_some() {
            return self.report_given_elsewhere(service, span);
        }
        if let Holder::Here(i) = holder {
            self.keep_in_handler(self.provides[i].1, v, span);
        }
    }

    fn is_known_by_its_home(&mut self, t: u32) -> bool {
        let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { return false };
        let Local { kind, ty, .. } = self.b.locals[local];
        let is_content = slot as usize == OWNED || slot as usize == DEEP && matches!(ty.erase_views().kind(), TyKind::Slice(_));
        is_content && kind == LocalKind::Param(Mode::Read) && self.closure_param(local).is_some() && self.gives_memory_by_a_function(ty) && Builder { p: self.p, props: &mut self.s.props }.gives_only_what_grows(ty)
    }
    fn is_given_out_by_a_parameter(&mut self, t: u32, holder: Holder) -> bool {
        let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { return false };
        let Local { kind, ty, .. } = self.b.locals[local];
        if slot as usize != OWNED || kind != LocalKind::Param(Mode::Read) || !self.gives_memory_by_a_function(ty) {
            return false;
        }
        holder == Holder::Callers && self.closure_param(local).is_none() && !(Flows::contract(self.p, self.def).1 && self.param_index(local) == Some(0))
    }
    fn outlives(&self, t: u32, holder: Holder) -> bool {
        let born = |root: u32| self.s.state.born[root as usize];
        match (self.s.tokens.all[t as usize], holder) {
            (Token::Param { local, .. }, _) if self.closure_param(local).is_some() => false,
            (Token::Region { handler }, Holder::CallersOfCallback(i)) => self.alloc_given_beside(self.provides[i].1) == Some(handler),
            (_, Holder::CallersOfCallback(_)) => false,
            (Token::Loan { root, exclusive, .. }, Holder::Here(i)) => !exclusive && self.is_body_local(root) && born(root) < born(self.provides[i].1.0),
            (Token::Behind { .. }, _) => true,
            (Token::Loan { .. }, _) => false,
            (Token::Region { handler }, Holder::Here(i)) => self.provides[..i].iter().any(|x| x.1 == handler),
            (Token::Region { .. }, _) => false,
            (Token::Param { .. } | Token::Caller { .. }, Holder::Here(_)) => true,
            (Token::Caller { alloc }, _) => alloc,
            (Token::Param { local, slot }, Holder::Callers) => match self.b.locals[local].kind {
                LocalKind::Param(Mode::Read) if self.is_callback(self.b.locals[local].ty) => matches!(slot as usize, OWNED | DEEP),
                LocalKind::Param(Mode::Read) if !self.is_copy(self.b.locals[local].ty) => matches!(slot as usize, TOP | DEEP),
                _ => matches!(slot as usize, OWNED | TOP | DEEP) && !(Flows::contract(self.p, self.def).1 && self.param_index(local) == Some(0)),
            },
            (Token::Param { .. }, Holder::Captured) => false,
        }
    }

    fn keep_in_handler(&mut self, h: LocalId, v: Val, span: Span) {
        let ty = self.b.locals[h].ty;
        let c = self.s.state.cells[h.0 as usize];
        let all = v.all(&mut self.s.sets);
        let v = Val { top: all, deep: all, ..v };
        let lent = c.val.all(&mut self.s.sets);
        let place = Place { root: h.0, path: Path::ROOT, skipped: Some(0), lent, val: c.val, reach: Reach::Owned, behind: false, viewed: false, sliced: self.is_sliced(h), lasting: false, expr: ExprId::NONE };
        if self.is_shared(ty) {
            self.pending.push(Operand { place: Some(place), mode: Mode::Read, sliced: false, running: false, val: c.val, expr: ExprId::NONE, ty, linear: false, called: false, poison: 0 });
            self.share(self.pending.len() - 1, v, span);
            self.pending.pop();
        }
        let kept = self.mask(v, ty);
        let val = self.join(c.val, kept);
        self.s.state.set(h.0 as usize, Cell { val, ..c });
        self.store_through(lent, v, span, &mut vec![]);
        self.rehome(h.0, lent, v.home, &mut vec![]);
    }

    pub fn check_provided_storage(&mut self, service: Ty, value: ExprId, home: Set) {
        if !self.reach {
            return;
        }
        let captured = self.captured_services(service, self.ty(value));
        let allocates = captured.iter().any(|s| self.is_alloc(*s));
        for s in captured.iter().filter(|_| allocates) {
            if self.given_bits(*s) & props::SLOTS != 0 {
                self.give(*s, Val::NONE, true, self.span(value));
            }
        }
        let TyKind::Service(d, _) = service.kind() else { return };
        let p = self.p;
        let grows = p.services[&d].methods.iter().filter_map(|(_, m)| p.fns.get(m)).any(|s| gives(p, &mut self.s.props, d, s) && Builder { p, props: &mut self.s.props }.needs_alloc(s));
        if grows && !allocates {
            self.check_home_of_handler(service, value, home);
        }
    }
}
