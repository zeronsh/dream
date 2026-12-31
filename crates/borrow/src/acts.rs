use crate::check::{Checker, Operand, Run};
use crate::flow;
use crate::state::Val;
use crate::token::Token;
use dream_base::sym;
use dream_sema::resolve::{is_copy_in, normalize_in, with_supers};
use dream_sema::{any, owned};
use dream_thir::*;

struct Acts<'p, 'b> {
    p: &'p Program,
    given: &'b Generics,
    seen: Vec<Ty>,
}

fn acts_by(p: &Program, t: Ty, trait_: TraitRef) -> bool {
    with_supers(p, t, trait_).iter().any(|x| p.traits.get(&x.def).is_none_or(|t| t.methods.iter().any(|m| p.fns.get(&m.1).is_none_or(|s| s.has_self && s.params[0].mode != Mode::Read))))
}

impl Acts<'_, '_> {
    fn of(&mut self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Opaque(..) => true,
            TyKind::Fn(f) => matches!(f.kind, FnKind::Many | FnKind::Once),
            TyKind::MutRef(x) | TyKind::Ptr(x) | TyKind::Array(x, _) => self.of(x),
            TyKind::Slice(x) => self.of(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|x| self.of(*x)),
            TyKind::Any(parts) => !owned::is_owned_in(self.p, &self.given.bounds, t) && any::meets(self.p, parts).any(|(tr, _)| acts_by(self.p, t, tr)),
            TyKind::Assoc { .. } if let known = normalize_in(self.p, &self.given.bounds, t) && known != t => self.of(known),
            TyKind::Param(i, _) if matches!(self.given.params.get(i as usize), Some(GenericParam { kind: GenericKind::Implicit(_), .. })) => true,
            TyKind::Param(..) | TyKind::Assoc { .. } => {
                !is_copy_in(self.p, &self.given.bounds, t) && !owned::is_owned_in(self.p, &self.given.bounds, t) && self.given.bounds.iter().any(|b| b.ty == t && acts_by(self.p, t, b.trait_))
            }
            TyKind::Adt(d, args) => {
                if self.seen.contains(&t) {
                    return false;
                }
                self.seen.push(t);
                self.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| self.of(f.ty.subst(args))))
            }
            _ => false,
        }
    }
}

pub fn acts(p: &Program, given: &Generics, t: Ty) -> bool {
    Acts { p, given, seen: vec![] }.of(t)
}

impl Checker<'_> {
    pub fn acts(&self, t: Ty) -> bool {
        !matches!(t.kind(), TyKind::Closure(..)) && acts(self.p, self.sig.map_or(&Generics::default(), |s| &s.generics), t)
    }
    fn needed_by(&self, t: Ty, out: &mut Vec<Ty>, seen: &mut Vec<Ty>) -> bool {
        if seen.contains(&t) {
            return true;
        }
        match t.kind() {
            TyKind::Opaque(d, args) => {
                seen.push(t);
                let own = self.p.fns.get(&d).map_or(&[][..], |s| &s.needs);
                out.extend(own.iter().map(|n| n.subst(args)));
                args.iter().all(|x| matches!(x.kind(), TyKind::Service(..)) || self.needed_by(*x, out, seen))
            }
            TyKind::Closure(_, i, _) => {
                out.extend(self.served.iter().filter(|x| x.0.0 == i).map(|x| x.1));
                true
            }
            TyKind::MutRef(x) | TyKind::Ptr(x) | TyKind::Array(x, _) | TyKind::Slice(x) => self.needed_by(x, out, seen),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|x| self.needed_by(*x, out, seen)),
            TyKind::Adt(d, args) => {
                seen.push(t);
                self.p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| self.needed_by(f.ty.subst(args), out, seen)))
            }
            TyKind::Any(_) | TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Fn(_) => !self.acts(t),
            _ => true,
        }
    }
    pub fn services_within(&mut self, v: Val, t: Ty) -> Vec<(Ty, u32)> {
        let all = v.all(&mut self.s.sets);
        let mut out: Vec<(Ty, u32)> = vec![];
        let mut add = |service: Ty, at: u32| {
            if !out.contains(&(service, at)) {
                out.push((service, at));
            }
        };
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let is_alloc = |s: Ty| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc);
        for t in self.s.sets.get(all).iter().map(|x| self.s.tokens.all[*x as usize]) {
            match t {
                Token::Region { handler } => {
                    if let Some(i) = self.provides.iter().rposition(|x| x.1 == handler).filter(|i| !is_alloc(self.provides[*i].0)) {
                        add(self.provides[i].0, i as u32 + 1);
                    }
                }
                Token::Param { local, .. } => {
                    if let Some(l) = self.b.locals.raw.get(local.0 as usize)
                        && (self.acts(l.ty) || flow::callback_type(l.ty, self.sig.map_or(&Generics::default(), |s| &s.generics)).is_some())
                    {
                        add(Ty::ERROR, 0);
                    }
                }
                _ => {}
            }
        }
        let mut needed = vec![];
        let is_known = self.needed_by(t, &mut needed, &mut vec![]);
        if needed.contains(&Ty::ERROR) {
            add(Ty::ERROR, 0);
        }
        if self.s.sets.get(all).iter().any(|x| matches!(self.s.tokens.all[*x as usize], Token::Caller { alloc: false })) {
            if !is_known {
                needed.extend(self.sig.map_or(&[][..], |s| &s.needs));
            }
            needed.into_iter().filter(|s| *s != Ty::ERROR && !is_alloc(*s)).for_each(|s| add(s, 0));
        }
        out
    }
    pub fn runs_within(&mut self, v: Val, t: Ty, e: ExprId) {
        if self.runs.is_empty() || self.is_callback(t) || !self.acts(t) {
            return;
        }
        for (service, at) in self.services_within(v, t) {
            if service == Ty::ERROR { self.use_unknown(e) } else { self.use_service_at(service, at, self.span(e)) }
        }
    }
    pub fn check_given_to_handler(&mut self, callee: Callee, first: usize) {
        if !matches!(callee, Callee::Service { .. }) {
            return;
        }
        let gives = |c: &Self, op: &Operand| op.mode != Mode::Read && !c.is_callback(op.ty) && c.acts(op.ty);
        let given: Vec<usize> = (first..self.pending.len()).filter(|i| gives(self, &self.pending[*i])).collect();
        if given.is_empty() {
            return;
        }
        let Some(running) = self.entered_by(callee) else { return };
        for i in given {
            let op = self.pending[i];
            let span = self.span(op.expr);
            for (service, at) in self.services_within(op.val, op.ty) {
                if service != Ty::ERROR {
                    self.check_shared_service(service, at, Callbacks::IN_TURN, Some(running), span);
                } else if running.at == 0 {
                    self.report_callback_reentry(op.expr, running.service);
                }
            }
        }
    }
    pub fn callback_runs(&mut self, f: ExprId) {
        for k in 0..self.runs.len() {
            let Run { callbacks, entered, born, provides, closure, .. } = self.runs[k];
            if self.is_closure_made_since(f, born) {
                continue;
            }
            self.check_given_callback(f, true, callbacks, entered);
            let mut used = vec![];
            match self.ty(f).kind() {
                TyKind::Closure(_, i, _) => used.extend(self.served.iter().filter(|x| x.0.0 == i).map(|x| x.1)),
                TyKind::Fn(FnTy { kind: FnKind::Owned | FnKind::Single | FnKind::Address, .. }) => {}
                _ if self.is_callback(self.ty(f)) => used.push(Ty::ERROR),
                _ => {}
            }
            for s in used {
                if (s == Ty::ERROR || self.provided_at(s) <= provides) && !self.served.contains(&(closure, s)) {
                    self.served.push((closure, s));
                }
            }
        }
    }
}
