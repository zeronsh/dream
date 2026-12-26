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
        TyKind::Opaque(d, inner) => {
            let whole = x.subst(args);
            if seen.contains(&whole) {
                return false;
            }
            seen.push(whole);
            let item = p.sig(d).generator.or_else(|| p.opaque.get(&d).map(|o| o.item));
            item.is_some_and(|t| hands_on_slice(p, t, subst_tys(inner, args), seen))
        }
        _ => false,
    })
}

fn gives_slices(p: &Program, holder: Ty, of: TraitRef, seen: &mut Vec<Ty>) -> bool {
    let Some((d, binds)) = dream_sema::resolve::find_impl(p, of.def, holder, of.args) else { return false };
    let given = &p.impls[&d];
    let named = if let ImplOf::Trait(t) = given.of { t.args } else { &[] };
    named.iter().chain(given.assoc.iter().map(|a| &a.1)).any(|t| hands_on_slice(p, *t, binds, seen))
}

fn trait_of(p: &Program, callee: Callee) -> Option<(Ty, TraitRef)> {
    let (Callee::Trait { method, args, .. } | Callee::Fn { def: method, args }) = callee else { return None };
    let def = p.defs[method].parent;
    let n = p.traits.get(&def)?.generics.params.len();
    Some((*args.first()?, TraitRef { def, args: intern_tys(args.get(1..n)?) }))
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
        let normal = |t: Ty| dream_sema::resolve::normalize(p, t);
        let met = sig.generics.bounds.iter().map(|b| (normal(b.ty.subst(args)), TraitRef { def: b.trait_.def, args: intern_tys(&b.trait_.args.iter().map(|t| normal(t.subst(args))).collect::<Vec<_>>()) }));
        let replaces = replaces || met.chain(trait_of(p, callee)).any(|(t, of)| gives_slices(p, t, of, &mut seen));
        if replaces && let Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. } = callee {
            self.report_slice_may_be_replaced(def, span);
        }
    }
    pub fn check_slices_behind(&mut self, held: Ty, any: Ty, e: ExprId) {
        if !self.reach || !held.any(&mut |t| is_slice(t)) {
            return;
        }
        let peel = |t: Ty| if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        let (held, any) = (peel(held), peel(any));
        let TyKind::Any(traits) = any.kind() else { return };
        let mut seen = vec![];
        if let Some((of, _)) = dream_sema::any::meets(self.p, traits).find(|(of, _)| gives_slices(self.p, held, *of, &mut seen)) {
            self.report_slice_may_be_replaced(of.def, self.span(e));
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
