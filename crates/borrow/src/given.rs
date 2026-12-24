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
            return Holder::Here(i);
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
    fn is_alloc(&self, service: Ty) -> bool {
        matches!(service.kind(), TyKind::Service(d, _) if Some(d) == self.p.lang.items.get(&sym::ALLOC).copied())
    }
    fn region_around(&mut self, provided: usize) -> Set {
        let around = self.provides[..provided].iter().rev().find(|x| self.is_alloc(x.0)).map(|x| x.1);
        self.token(around.map_or(Token::Caller { alloc: true }, |handler| Token::Region { handler }))
    }

    pub fn give_to_services(&mut self, callee: Callee, sig: Option<&FnSig>, targs: Tys, first: usize, span: Span) {
        let Some(sig) = sig.filter(|_| self.reach) else { return };
        let allocates = Builder { p: self.p, props: &mut self.s.props }.needs_alloc(sig);
        for s in &sig.needs {
            self.give_all_to(s.subst(targs), sig, targs, first, span);
        }
        let Callee::Service { service, method, .. } = callee else { return };
        if self.is_alloc(service) {
            return;
        }
        if self.p.has_body(method) {
            self.give_all_to(service, sig, targs, first, span);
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
    fn give_all_to(&mut self, service: Ty, sig: &FnSig, targs: Tys, first: usize, span: Span) {
        let bits = self.given_bits(service);
        let allocates = Builder { p: self.p, props: &mut self.s.props }.needs_alloc(sig);
        if bits & props::SLOTS == 0 {
            return;
        }
        if self.keeps_nothing_given(service) {
            return self.give(service, Val::NONE, allocates, span);
        }
        let (mut all, mut home) = (Set::EMPTY, Set::EMPTY);
        for i in first..self.pending.len() {
            if self.hands_nothing_over(sig, i - first, targs) {
                continue;
            }
            let op = self.pending[i];
            let is_callback = !op.ty.is_address() && matches!(op.ty.kind(), TyKind::Closure(..) | TyKind::Fn(_)) || self.is_callback(op.ty);
            let slots: &[usize] = match op.mode {
                _ if is_callback => &[OWNED, DEEP],
                Mode::Read if self.is_copy(op.ty) => &[OWNED, TOP, DEEP],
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
        self.give(service, Val { owned, top: views, deep: views, home }, allocates, span);
    }

    fn give(&mut self, service: Ty, mut v: Val, allocates: bool, span: Span) {
        let here = self.alloc_region();
        let holder = self.holder_of(service);
        let around = match holder {
            Holder::Here(i) => self.region_around(i),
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
        let all = v.all(&mut self.s.sets);
        if let Some(t) = self.s.sets.get(all).to_vec().into_iter().find(|t| !self.outlives(*t, holder)) {
            return self.report_given(t, service, span);
        }
        let foreign = self.s.sets.get(v.home).iter().copied().find(|t| !self.s.sets.get(around).contains(t) && (matches!(holder, Holder::Here(_)) || !matches!(self.s.tokens.all[*t as usize], Token::Param { .. })));
        if foreign.is_some() {
            return self.report_given_elsewhere(service, span);
        }
        if let Holder::Here(i) = holder {
            self.keep_in_handler(self.provides[i].1, v, span);
        }
    }

    fn outlives(&self, t: u32, holder: Holder) -> bool {
        let born = |root: u32| self.s.state.born[root as usize];
        match (self.s.tokens.all[t as usize], holder) {
            (Token::Param { local, .. }, _) if self.closure_param(local).is_some() => false,
            (Token::Loan { root, exclusive, .. }, Holder::Here(i)) => !exclusive && self.is_body_local(root) && born(root) < born(self.provides[i].1.0),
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
        let place = Place { root: h.0, path: Path::ROOT, skipped: Some(0), lent, val: c.val, reach: Reach::Owned, behind: false, viewed: false, sliced: self.is_sliced(h), expr: ExprId::NONE };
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

    fn lends_views_to_change(&mut self, handler: Ty) -> bool {
        let mut seen = vec![handler];
        let mut next = 0;
        while let Some(t) = seen.get(next).copied() {
            next += 1;
            let parts: Vec<Ty> = match t.kind() {
                TyKind::MutRef(x) if self.props(if let TyKind::Slice(item) = x.kind() { item } else { x }) & props::SLOTS != 0 => return true,
                TyKind::Array(x, _) => vec![x],
                TyKind::Tuple(ts) => ts.to_vec(),
                TyKind::Adt(d, args) => self.p.adts.get(&d).into_iter().flat_map(|a| &a.variants).flat_map(|v| &v.fields).map(|f| f.ty.subst(args)).collect(),
                _ => continue,
            };
            for x in parts {
                if !seen.contains(&x) {
                    seen.push(x);
                }
            }
        }
        false
    }

    pub fn store_what_is_provided(&mut self, value: ExprId, held: Val) {
        if !self.lends_views_to_change(self.ty(value)) {
            return;
        }
        let all = held.all(&mut self.s.sets);
        let tokens = &self.s.tokens;
        let lent = |t: u32| matches!(tokens.all[t as usize], Token::Loan { exclusive: true, .. });
        let places = self.s.sets.filter(all, lent);
        let given = Val { owned: held.owned, top: self.s.sets.filter(held.top, |t| !lent(t)), deep: self.s.sets.filter(held.deep, |t| !lent(t)), home: Set::EMPTY };
        if !given.is_none() && !places.is_empty() {
            self.store_through(places, given, self.span(value), &mut vec![]);
        }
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
