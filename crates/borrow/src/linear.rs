use crate::check::{Checker, Shared};
use crate::flow::Flows;
use crate::props;
use dream_base::Span;
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
}

fn may_lose(p: &Program, flows: &Flows<'_>, f: DefId, param: u32) -> bool {
    let Some(sig) = p.fns.get(&f) else { return false };
    let Some(body) = flows.bodies.body(f) else { return false };
    if body.exprs.raw.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_))) {
        return false;
    }
    let key = (f, param);
    if let Some(known) = flows.loses.lock().unwrap().get(&key) {
        return *known;
    }
    if OPEN.with_borrow(|o| o.contains(&key)) {
        return false;
    }
    OPEN.with_borrow_mut(|o| o.push(key));
    let mut shared = Shared::default();
    shared.props.linear_param = Some(param);
    let abandoned = sig.generator.is_some() && sig.params.iter().any(|q| q.mode == Mode::Move && shared.props.of(p, q.ty) & props::LINEAR != 0);
    let found = crate::check_body(p, flows, &mut shared, f, body).diags;
    let loses = abandoned || found.iter().any(|d| matches!(&*d.code, "E0508" | "E0509" | "E0511" | "E0521"));
    let outermost = OPEN.with_borrow_mut(|o| {
        o.pop();
        o.is_empty()
    });
    if loses || outermost {
        flows.loses.lock().unwrap().insert(key, loses);
    }
    loses
}

impl Checker<'_> {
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
        let mut lost = (i..targs.len()).find(|i| self.is_linear(targs[*i]) && may_lose(self.p, self.flows, def, *i as u32));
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
        let impls = self.p.impls_of_trait.get(&owner).or_else(|| self.p.impls_of_service.get(&owner));
        let fits = |t: Ty| match (self_ty.map(|s| s.kind()), t.kind()) {
            (Some(TyKind::Adt(a, _)), TyKind::Adt(b, _)) => a == b,
            _ => true,
        };
        impls.into_iter().flatten().filter_map(|d| self.p.impls.get(d)).filter(|i| fits(i.ty)).any(|i| {
            i.methods.get(&name).is_some_and(|m| {
                let params = self.p.fns.get(m).map_or(0, |s| s.generics.params.len());
                (0..params).any(|j| self.p.sig(*m).generics.params[j].kind == GenericKind::Type && may_lose(self.p, self.flows, *m, j as u32))
            })
        })
    }
}
