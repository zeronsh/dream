use crate::check::{Checker, Operand};
use crate::flow::{self, Builder, Flow, Flows};
use crate::props;
use crate::state::Val;
use dream_base::Span;
use dream_sema::resolve::candidates;
use dream_thir::reads::{Read, note};
use dream_thir::*;

fn is_open(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..))
}

fn bodies_of(p: &Program, method: DefId, of: Option<Ty>) -> Vec<DefId> {
    let parent = p.defs[method].parent;
    note(Read::around(parent));
    let name = p.defs[method].name;
    let body = |i: DefId| p.impls[&i].methods.get(&name).copied().unwrap_or(method);
    let of = of.map(|t| if let TyKind::View(x) = t.kind() { x } else { t });
    if let Some(TyKind::Opaque(f, _)) = of.map(|t| t.kind())
        && p.sig(f).generator.is_some()
    {
        return vec![f];
    }
    if let Some(t) = of.filter(|t| !is_open(*t)) {
        return candidates(p, parent, t).map(body).collect();
    }
    let is_of = |i: &Impl| match i.of {
        ImplOf::Trait(t) => t.def == parent,
        ImplOf::Service(s, _) => s == parent,
        ImplOf::Inherent => false,
    };
    let mut all: Vec<DefId> = p.impls.iter().filter(|(_, i)| is_of(i)).map(|(d, _)| body(*d)).chain([method]).collect();
    all.sort_unstable();
    all.dedup();
    all
}

impl Flows<'_> {
    fn links_in_a_body(&self, p: &Program, method: DefId, of: Option<Ty>) -> bool {
        bodies_of(p, method, of).into_iter().any(|d| self.links_by_its_body(p, d))
    }
}

impl Checker<'_> {
    pub fn hands_cells_on(&mut self, callee: Callee, op: &Operand, i: usize) -> bool {
        match callee {
            Callee::Trait { .. } if i == 0 && op.mode != Mode::Mut => false,
            Callee::Trait { method, self_ty, .. } => self.flows.links_in_a_body(self.p, method, Some(self_ty)),
            Callee::Service { method, .. } => self.flows.links_in_a_body(self.p, method, None),
            _ => false,
        }
    }
    pub fn hides_who_fills(&mut self, callee: Callee, sig: Option<&FnSig>, op: &Operand, i: usize) -> bool {
        let mut asked: Vec<(Ty, DefId)> = vec![];
        let (Callee::Fn { args, .. } | Callee::Trait { args, .. } | Callee::Service { args, .. }) = callee else { return false };
        if let Some(sig) = sig
            && let Some(q) = sig.params.get(i)
        {
            let traits = Builder { p: self.p, props: &mut self.s.props }.bounds_named(q.ty, &sig.generics);
            asked.extend(traits.into_iter().map(|b| (b.ty.subst(args), b.trait_.def)));
        }
        let from = self.behind_what_hides(op);
        let any = std::cell::RefCell::new(vec![]);
        flow::leads_to_one(self.p, op.ty, &|t| {
            if let TyKind::Any(ts) = t.kind() {
                let of = if t == op.ty { from } else { t };
                any.borrow_mut().extend(dream_sema::any::parts(ts).map(|x| (of, x.0)));
            }
            false
        });
        asked.extend(any.into_inner());
        let mut next = 0;
        while let Some((t, d)) = asked.get(next).copied() {
            next += 1;
            let Some(tr) = self.p.traits.get(&d) else { continue };
            for s in &tr.supers {
                if !asked.contains(&(t, s.def)) {
                    asked.push((t, s.def));
                }
            }
            for (_, m) in &tr.methods {
                let sig = self.p.sig(*m);
                let shows = sig.params.iter().enumerate().any(|(i, q)| if i == 0 && sig.has_self { q.mode == Mode::Mut } else { flow::callback_type(q.ty, &sig.generics).is_none() && self.props(q.ty) & (props::REFS | props::GENERIC) != 0 });
                if shows && bodies_of(self.p, *m, Some(t)).into_iter().any(|d| !self.p.is_std(d) && self.flows.links_by_its_body(self.p, d)) {
                    return true;
                }
            }
        }
        false
    }
    pub fn check_parts(&mut self, callee: Callee, sig: Option<&FnSig>, i: usize, op: &Operand, is_told: bool, span: Span) {
        let ty = self.behind_what_hides(op);
        let given = *op;
        let op = Operand { ty, ..given };
        let k = self.props(ty);
        if !self.reach || k & props::REFS == 0 || k & props::GENERIC != 0 && (ty.has(flags::PARAM) || !self.leads_to_any(ty)) || k & (props::LINKS | props::V1) == 0 {
            return;
        }
        let (mixes, puts_views) = {
            let mut b = Builder { p: self.p, props: &mut self.s.props };
            (b.may_mix_cells(ty), k & props::V1 != 0 && b.has_views_for_cells(ty))
        };
        let mut parts = if mixes || puts_views { self.parts_in_one_argument(op.val) } else { Val::NONE };
        if mixes && k & props::VIEWS_OWNED != 0 {
            let behind = parts.views(&mut self.s.sets);
            let behind = self.regions(behind);
            parts.owned = self.union(parts.owned, behind);
        }
        let mixes = mixes || self.leads_to_any(ty);
        if !mixes && !puts_views {
            return;
        }
        let homes = self.cells_of_two(&op).filter(|_| mixes);
        let views = Val { top: op.val.top, deep: op.val.deep, ..Val::NONE };
        if homes.is_none() && parts.is_none() && (!puts_views || views.is_none()) {
            return;
        }
        let of_a_trait = matches!(callee, Callee::Fn { def, .. } if (i > 0 || op.mode == Mode::Mut) && Flows::contract(self.p, def).0 != def && self.flows.links_by_its_body(self.p, def));
        let fills = of_a_trait || is_told && (self.fills_cells_on_its_own(callee) || self.hands_cells_on(callee, &op, i)) || self.hides_who_fills(callee, sig, &given, i);
        if !fills {
            return;
        }
        let of_two = homes.map(|all| Val { owned: all, deep: all, ..Val::NONE });
        for v in of_two.into_iter().chain([parts]).chain(puts_views.then_some(views)) {
            if !self.link(&op, v, span) {
                return;
            }
        }
    }
    fn leads_to_any(&self, t: Ty) -> bool {
        flow::leads_to_one(self.p, t, &|t| matches!(t.kind(), TyKind::Any(_)))
    }
    pub fn check_parts_of_items(&mut self, iter: ExprId, next: DefId, val: Val) {
        let ty = self.ty(iter);
        let op = Operand { place: None, mode: Mode::Mut, sliced: false, running: false, val, expr: iter, ty, linear: false, called: false, poison: 0 };
        self.check_parts(Callee::Fn { def: next, args: &[] }, None, 0, &op, false, self.span(iter));
    }
    pub fn behind_what_hides(&self, op: &Operand) -> Ty {
        let mut from = op.expr;
        while from.is_some() && let ExprKind::Coerce(Coercion::Behind | Coercion::Boxed, x) = self.b.exprs[from].kind {
            from = x;
        }
        if from.is_some() && matches!(op.ty.kind(), TyKind::Any(_)) { self.ty(from) } else { op.ty }
    }
    pub fn links_in(&mut self, callee: Callee, i: usize, first: usize) -> bool {
        let op = self.pending[i];
        if self.props(op.ty) & (props::REFS | props::GENERIC) == 0 {
            return false;
        }
        match callee {
            Callee::Fn { def, .. } => self.flows.links_by_its_body(self.p, def),
            _ => !self.p.is_std(self.def) && self.hands_cells_on(callee, &op, i - first),
        }
    }
}
