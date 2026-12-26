use crate::check::{Checker, Operand};
use crate::flow::Builder;
use crate::props;
use crate::state::Val;
use dream_base::Span;
use dream_thir::*;

impl Checker<'_> {
    pub fn check_parts(&mut self, callee: Callee, op: &Operand, is_told: bool, span: Span) {
        let ty = self.behind_what_hides(op);
        let op = Operand { ty, ..*op };
        let k = self.props(ty);
        if !self.reach || k & (props::REFS | props::GENERIC) != props::REFS || k & (props::LINKS | props::V1) == 0 {
            return;
        }
        let (mixes, puts_views) = {
            let mut b = Builder { p: self.p, props: &mut self.s.props };
            (b.may_mix_cells(ty), k & props::V1 != 0 && b.has_views_for_cells(ty))
        };
        if !mixes && !puts_views {
            return;
        }
        let parts = self.parts_in_one_argument(op.val);
        let homes = self.cells_of_two(&op).filter(|_| mixes);
        let views = Val { top: op.val.top, deep: op.val.deep, ..Val::NONE };
        if homes.is_none() && parts.is_none() && (!puts_views || views.is_none()) {
            return;
        }
        if !is_told || !self.fills_cells_on_its_own(callee) {
            return;
        }
        let of_two = homes.map(|all| Val { owned: all, deep: all, ..Val::NONE });
        for v in of_two.into_iter().chain([parts]).chain(puts_views.then_some(views)) {
            if !self.link(&op, v, span) {
                return;
            }
        }
    }
    pub fn behind_what_hides(&self, op: &Operand) -> Ty {
        let mut from = op.expr;
        while from.is_some() && let ExprKind::Coerce(Coercion::Behind | Coercion::Boxed, x) = self.b.exprs[from].kind {
            from = x;
        }
        if from.is_some() && matches!(op.ty.kind(), TyKind::Any(_)) { self.ty(from) } else { op.ty }
    }
}
