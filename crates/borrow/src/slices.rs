use crate::check::Checker;
use crate::flow::Flows;
use dream_base::Span;
use dream_thir::*;

fn is_slice(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Slice(_))
}

fn may_replace_slice(p: &Program, declared: Ty, args: Tys) -> bool {
    !is_slice(declared) && is_slice(dream_sema::resolve::normalize(p, declared.subst(args)))
}

fn hands_on_slice(p: &Program, declared: Ty, args: Tys, seen: &mut Vec<Ty>) -> bool {
    declared.any(&mut |x| match x.kind() {
        TyKind::Fn(ft) => ft.params.iter().any(|(m, t)| *m == Mode::Mut && may_replace_slice(p, *t, args)),
        TyKind::MutRef(t) => may_replace_slice(p, t, args),
        TyKind::Adt(d, inner) => {
            let whole = x.subst(args);
            if inner.is_empty() || seen.contains(&whole) {
                return false;
            }
            seen.push(whole);
            let inner = subst_tys(inner, args);
            p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| hands_on_slice(p, f.ty, inner, seen)))
        }
        _ => false,
    })
}

fn mentions_slice(args: Tys) -> bool {
    args.iter().any(|t| t.any(&mut |x| is_slice(x)))
}

impl Checker<'_> {
    pub fn is_sliced(&self, l: LocalId) -> bool {
        self.sliced.contains(l.0 as usize)
    }
    pub fn lends_elements(&self, param: usize) -> bool {
        let Some(sig) = self.sig else { return false };
        let declared = &self.p.sig(Flows::contract(self.p, self.def).0).params;
        let own = sig.params.len() - declared.len();
        is_slice(sig.params[param].ty) && param.checked_sub(own).is_none_or(|i| is_slice(declared[i].ty))
    }
    pub fn check_slices_kept(&mut self, callee: Callee, sig: &FnSig, args: Tys, span: Span) {
        if !self.reach || !mentions_slice(args) {
            return;
        }
        let p = self.p;
        let mut seen = vec![];
        let bounds = sig.generics.params.iter().filter_map(|g| if let GenericKind::Implicit(b) = g.kind { Some(b) } else { None });
        let mentioned = bounds.chain(sig.params.iter().map(|q| q.ty)).chain([sig.ret]).chain(sig.fails.iter().copied());
        let replaces = sig.params.iter().any(|q| q.mode == Mode::Mut && may_replace_slice(p, q.ty, args)) || mentioned.into_iter().any(|t| hands_on_slice(p, t, args, &mut seen));
        if replaces && let Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } = callee {
            self.report_slice_may_be_replaced(def, span);
        }
    }
    pub fn check_slices_in(&mut self, e: ExprId) {
        let Some((d, args)) = self.ty(e).as_adt() else { return };
        if !self.reach || !mentions_slice(args) {
            return;
        }
        let whole = Ty::adt(d, args);
        let mut seen = vec![whole];
        if self.p.adts[&d].variants.iter().flat_map(|v| &v.fields).any(|f| hands_on_slice(self.p, f.ty, args, &mut seen)) {
            self.report_slice_may_be_replaced(d, self.span(e));
        }
    }
}
