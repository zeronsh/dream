use crate::check::{Checker, Shared};
use crate::flow::Flows;
use dream_base::Span;
use dream_thir::reads::{Read, note, tracked};
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
    static SEEN: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
}

const RUNS_TO_ITS_END: u32 = 1 << 31;

fn may_lose(p: &Program, flows: &Flows<'_>, f: DefId, param: u32, runs_to_its_end: bool) -> bool {
    let Some(body) = flows.bodies.body(f) else { return false };
    let sig = p.sig(f);
    if dream_sema::resolve::is_copy_in(p, &sig.generics.bounds, Ty::new(TyKind::Param(param, sig.generics.params.get(param as usize).map_or(dream_base::sym::EMPTY, |q| q.name)))) {
        return false;
    }
    let keeps = |i: u32| sig.never_loses >> i.min(63) & 1 != 0;
    if keeps(param) && p.is_std(f) {
        return false;
    }
    if body.exprs.raw.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_)) || matches!(x.kind, ExprKind::Field(b, _) if keeps_memory(p, body.exprs[b].ty))) {
        let kept = match sig.generics.params.get(param as usize).map(|q| q.kind) {
            Some(GenericKind::Implicit(t)) => !t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i != param && !keeps(i))),
            _ => keeps(param),
        };
        return !kept && is_handed(sig, param);
    }
    let key = (f, if runs_to_its_end { param | RUNS_TO_ITS_END } else { param });
    if let Some(known) = flows.loses(key) {
        return known;
    }
    if OPEN.with_borrow(|o| o.contains(&key)) || SEEN.with_borrow(|s| s.contains(&key)) {
        return false;
    }
    OPEN.with_borrow_mut(|o| o.push(key));
    let mut shared = Shared::default();
    shared.props.linear_param = Some(param);
    shared.props.linear_runs_to_its_end = runs_to_its_end;
    let (found, reads) = tracked(|| {
        flows.bodies.body(f);
        crate::check_body(p, flows, &mut shared, f, body).diags
    });
    let loses = found.iter().any(|d| matches!(&*d.code, "E0508" | "E0509" | "E0511" | "E0521"));
    let outermost = OPEN.with_borrow_mut(|o| {
        o.pop();
        o.is_empty()
    });
    if outermost {
        SEEN.with_borrow_mut(Vec::clear);
    } else if !loses {
        SEEN.with_borrow_mut(|s| s.push(key));
    }
    if loses || outermost {
        flows.set_loses(key, loses, reads);
    }
    loses
}

fn keeps_memory(p: &Program, mut t: Ty) -> bool {
    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
        t = x;
    }
    matches!(t.kind(), TyKind::Adt(d, _) if p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_)))))
}

fn is_handed(sig: &FnSig, param: u32) -> bool {
    let named = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i == param));
    let by_callbacks = sig.generics.params.iter().any(|q| matches!(q.kind, GenericKind::Implicit(t) if named(t)));
    by_callbacks || sig.params.iter().any(|q| named(q.ty) && (q.mode != Mode::Read || q.ty.any(&mut |x| matches!(x.kind(), TyKind::Fn(_)))))
}

impl Checker<'_> {
    pub fn runs_to_its_end(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Opaque(..) => true,
            TyKind::Param(i, _) => self.s.props.linear_param == Some(i) && self.s.props.linear_runs_to_its_end,
            _ => false,
        }
    }
    pub fn check_linear_arguments(&mut self, callee: Callee, span: Span) {
        let (def, targs, self_ty) = match callee {
            Callee::Fn { def, args } => (def, args, None),
            Callee::Trait { method, args, self_ty } => (method, args, Some(self_ty)),
            Callee::Service { method, args, .. } => (method, args, None),
            Callee::Value(_) => return,
        };
        if !self.reach {
            return;
        }
        let Some(i) = (0..targs.len()).find(|i| self.is_linear(targs[*i])) else { return };
        let mut lost = (i..targs.len()).find(|i| self.is_linear(targs[*i]) && may_lose(self.p, self.flows, def, *i as u32, self.runs_to_its_end(targs[*i])));
        if lost.is_none() && !matches!(callee, Callee::Fn { .. }) && self.an_impl_may_lose(def, self_ty) {
            lost = Some(i);
        }
        if let Some(i) = lost {
            self.report_lost_in_call(def, targs[i], span);
        }
    }
    pub fn starts_task(&self, callee: Callee) -> bool {
        let Some(owner) = (match callee {
            Callee::Fn { def, .. } => self.p.impls.get(&self.p.defs[def].parent).and_then(|i| if let TyKind::Adt(d, _) = i.ty.kind() { Some((def, d)) } else { None }),
            Callee::Service { service, method, .. } => if let TyKind::Service(d, _) = service.kind() { Some((method, d)) } else { None },
            _ => None,
        }) else {
            return false;
        };
        self.p.defs[owner.1].sealed && self.p.sig(owner.0).callbacks == Callbacks::Overlapping
    }
    fn an_impl_may_lose(&self, method: DefId, self_ty: Option<Ty>) -> bool {
        let (owner, name) = (self.p.defs[method].parent, self.p.defs[method].name);
        note(Read::around(owner));
        let impls = self.p.impls_of_trait.get(&owner).or_else(|| self.p.impls_of_service.get(&owner));
        let fits = |t: Ty| match (self_ty.map(|s| s.kind()), t.kind()) {
            (Some(TyKind::Adt(a, _)), TyKind::Adt(b, _)) => a == b,
            _ => true,
        };
        impls.into_iter().flatten().filter(|d| self.p.meet(self.def, **d)).filter_map(|d| self.p.impls.get(d)).filter(|i| fits(i.ty)).any(|i| {
            i.methods.get(&name).is_some_and(|m| {
                let Some(sig) = self.p.fns.get(m) else { return false };
                let g = &sig.generics;
                let can_be_linear = |j: usize| g.params[j].kind == GenericKind::Type && !dream_sema::resolve::is_copy_in(self.p, &g.bounds, Ty::param(j as u32, g.params[j].name));
                (0..g.params.len()).any(|j| can_be_linear(j) && may_lose(self.p, self.flows, *m, j as u32, false))
            })
        })
    }
}
