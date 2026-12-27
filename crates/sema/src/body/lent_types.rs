use super::select::Sel;
use super::*;

pub struct LentType {
    slot: u32,
    var: u32,
    other: Ty,
}

impl<'a> Fcx<'a> {
    pub(super) fn lent_type(&self, sig: &FnSig, inst: &[Ty], slot: u32, var: u32, ids: &[ExprId]) -> Option<LentType> {
        let names = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k == slot));
        let is = self.s.infer.zonk(inst[slot as usize]);
        let inner = seen(is);
        let mut all_viewed = true;
        for (p, id) in sig.params.iter().zip(ids).filter(|(p, _)| names(p.ty)) {
            if id.is_none() {
                return None;
            }
            if p.mode != Mode::Read || !matches!(p.ty.kind(), TyKind::Param(..)) || p.default.is_some() {
                return None;
            }
            let of = self.body.exprs[*id].ty;
            if self.s.infer.leads_through(of, var) || seen(self.s.infer.zonk(of)) != inner {
                return None;
            }
            all_viewed &= matches!(self.s.infer.shallow(of).kind(), TyKind::View(_));
        }
        let other = if is == inner { Ty::view(inner) } else { inner };
        let fits = self.s.infer.bound_to(var) && !is.has(flags::INFER | flags::ERROR) && (is != inner || all_viewed) && !self.s.infer.is_copy(inner);
        fits.then_some(LentType { slot, var, other })
    }
    fn is_refused(&mut self, sig: &'a FnSig, inst: &[Ty], slot: u32) -> bool {
        let names = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k == slot));
        let (cause, depth, pending) = (self.cause, self.depth, self.pending.len());
        let mut refused = false;
        for b in sig.generics.bounds.iter().filter(|b| names(b.ty) || b.trait_.args.iter().any(|a| names(*a))) {
            let ty = self.normalize(b.ty.subst(inst));
            let ty = self.zonk(ty);
            if matches!(ty.kind(), TyKind::Infer(_)) {
                continue;
            }
            let snap = self.s.infer.snapshot();
            refused = matches!(self.select(ty, TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, inst) }), Sel::None);
            self.s.infer.rollback(snap);
            self.pending.truncate(pending);
            if refused {
                break;
            }
        }
        (self.cause, self.depth) = (cause, depth);
        refused
    }
    pub(super) fn settle_lent_types(&mut self, sig: &'a FnSig, inst: &[Ty], ids: &[ExprId], open: &[(u32, u32)]) {
        let names = |t: Ty, slot: u32| t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if k == slot));
        for (slot, var) in open {
            let Some(lent) = self.lent_type(sig, inst, *slot, *var, ids) else { continue };
            let is_view = matches!(lent.other.kind(), TyKind::View(_));
            if is_view && !sig.generics.bounds.iter().any(|b| b.trait_.def == self.cx.lang.copy && names(b.ty, *slot)) {
                continue;
            }
            if self.is_refused(sig, inst, *slot) {
                let was = self.s.infer.rebind(*var, lent.other);
                if self.is_refused(sig, inst, *slot) {
                    self.s.infer.rebind(*var, was);
                }
                continue;
            }
            let depends = |b: &Bound| b.ty.has(flags::PARAM) && names(b.ty, *slot) && (b.trait_.def == self.cx.lang.copy || b.trait_.def == self.cx.lang.is) || b.trait_.def == self.cx.lang.is && b.trait_.args.iter().any(|a| names(*a, *slot));
            let is_asked_back = sig.generics.params.iter().any(|g| matches!(g.kind, GenericKind::Implicit(b) if names(b, *slot)));
            if !is_view && !is_asked_back && !names(sig.ret, *slot) && !sig.generics.bounds.iter().any(depends) {
                self.lent_types.push(lent);
            }
        }
    }
    pub(super) fn owned_instead(&mut self, ty: Ty, t: TraitRef) -> bool {
        for k in 0..self.lent_types.len() {
            let LentType { var, other, .. } = self.lent_types[k];
            if !t.args.iter().any(|a| self.s.infer.leads_through(*a, var)) {
                continue;
            }
            let was = self.s.infer.rebind(var, other);
            if !matches!(self.select(ty, t), Sel::None) {
                self.lent_types.swap_remove(k);
                return true;
            }
            self.s.infer.rebind(var, was);
        }
        false
    }
}

fn seen(t: Ty) -> Ty {
    if let TyKind::View(x) = t.kind() { x } else { t }
}
