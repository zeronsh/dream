use crate::shared::Shared;
use crate::visit::children;
use dream_thir::*;

const DEEPEST: u32 = 8;

fn may_fail(bound: Ty) -> bool {
    !matches!(bound.kind(), TyKind::Fn(f) if !f.fails.is_empty())
}

impl Shared<'_> {
    pub fn fails_unseen(&self, within: DefId, b: &Body, e: ExprId) -> bool {
        self.failing(within, b, e, DEEPEST)
    }
    pub fn steps_fail_unseen(&self, within: DefId, b: &Body, iterated: Ty) -> bool {
        self.hands_failures(within, b, iterated, DEEPEST)
    }
    fn failing(&self, within: DefId, b: &Body, e: ExprId, depth: u32) -> bool {
        match b.exprs[e].kind {
            ExprKind::Call { callee, .. } => match callee {
                Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } | Callee::Service { method: def, args, .. } => self.hands_on(within, b, def, args, depth),
                Callee::Value(f) => self.hands_failures(within, b, b.ty(f), depth),
            },
            ExprKind::For { iter, source: IterSource::Generator | IterSource::Next { .. }, .. } => self.hands_failures(within, b, b.ty(iter), depth),
            _ => false,
        }
    }
    fn hands_on(&self, within: DefId, b: &Body, def: DefId, args: Tys, depth: u32) -> bool {
        let Some(sig) = self.p.fns.get(&def) else { return false };
        sig.generics.params.iter().zip(args).any(|(g, t)| matches!(g.kind, GenericKind::Implicit(bound) if may_fail(bound)) && self.hands_failures(within, b, *t, depth))
    }
    fn hands_failures(&self, within: DefId, b: &Body, t: Ty, depth: u32) -> bool {
        if depth == 0 {
            return true;
        }
        match t.kind() {
            TyKind::View(t) | TyKind::MutRef(t) => self.hands_failures(within, b, t, depth),
            TyKind::Param(i, _) => self.p.fns.get(&within).and_then(|s| s.generics.params.get(i as usize)).is_some_and(|g| matches!(g.kind, GenericKind::Implicit(bound) if may_fail(bound))),
            TyKind::Opaque(d, args) => self.hands_on(within, b, d, args, depth - 1),
            TyKind::Closure(d, id, _) if d == within => self.failing_below(within, b, b.closures[ClosureId(id)].body, depth - 1),
            TyKind::Closure(d, _, args) => self.hands_on(within, b, d, args, depth - 1),
            _ => false,
        }
    }
    fn failing_below(&self, within: DefId, b: &Body, e: ExprId, depth: u32) -> bool {
        let mut found = self.failing(within, b, e, depth);
        children(b, e, &mut |c| found = found || self.failing_below(within, b, c, depth));
        found
    }
}
