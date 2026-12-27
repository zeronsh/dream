use super::texts::Plan;
use super::*;

#[derive(Clone, Copy)]
pub(super) enum Seen {
    Value(ExprId),
    Names(PatId),
}

impl Fcx<'_> {
    pub(super) fn stays_with_its_list(&self, what: Seen, chain: ExprId, above: &[ExprId], plan: &Plan) -> bool {
        let mut lists = vec![];
        self.lists_below(chain, plan, &mut lists);
        lists.into_iter().all(|x| {
            let scope = self.where_it_ends(x, above);
            let mut known = vec![];
            match what {
                Seen::Value(e) => self.stays_in(e, scope, above, &mut known),
                Seen::Names(p) => self.names_stay_in(p, scope, above, &mut known),
            }
        })
    }
    fn lists_below(&self, e: ExprId, plan: &Plan, lists: &mut Vec<ExprId>) {
        let Some(&(_, now)) = plan.exprs.iter().rfind(|p| p.0 == e) else { return };
        match (now.kind(), self.body.exprs[e].kind) {
            (TyKind::Slice(_) | TyKind::View(_), _) => lists.push(e),
            (_, ExprKind::Call { args, .. }) => self.body.args[args].iter().for_each(|a| self.lists_below(a.value, plan, lists)),
            (_, ExprKind::Local(l)) => {
                if let Some((_, init, _)) = self.let_of(l) {
                    self.lists_below(init, plan, lists);
                }
            }
            _ => {}
        }
    }
    fn where_it_ends(&self, mut e: ExprId, above: &[ExprId]) -> ExprId {
        while let ExprKind::Coerce(_, x) | ExprKind::Field(x, _) | ExprKind::Index(x, _) = self.body.exprs[e].kind {
            e = x;
        }
        let place = if let ExprKind::Local(l) = self.body.exprs[e].kind { Some(self.body.locals[l].span) } else { None };
        loop {
            let up = above[e.0 as usize];
            if up.is_none() {
                return e;
            }
            let x = &self.body.exprs[up];
            match (place, x.kind) {
                (Some(s), ExprKind::Block { .. } | ExprKind::For { .. } | ExprKind::Match { .. } | ExprKind::If { .. } | ExprKind::While { .. } | ExprKind::Closure(_)) if x.span.lo <= s.lo && s.hi <= x.span.hi => return up,
                (None, ExprKind::Block { stmts, .. }) => return if self.body.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Let { init, .. } if init == e)) { up } else { e },
                (None, ExprKind::Closure(_)) => return e,
                _ => e = up,
            }
        }
    }
    fn stays_in(&self, mut e: ExprId, scope: ExprId, above: &[ExprId], known: &mut Vec<LocalId>) -> bool {
        let b = &self.body;
        loop {
            if self.holds_no_view(b.exprs[e].ty, 0) {
                return true;
            }
            let up = above[e.0 as usize];
            if e == scope || up.is_none() {
                return false;
            }
            match b.exprs[up].kind {
                ExprKind::Interp { .. } | ExprKind::Len(_) | ExprKind::Binary(..) => return true,
                ExprKind::Block { stmts, tail } if tail != e => {
                    return b.stmts[stmts].iter().any(|s| match s.kind {
                        StmtKind::Let { pat, init, .. } if init == e => self.names_stay_in(pat, scope, above, known),
                        StmtKind::Expr(x) => x == e,
                        _ => false,
                    });
                }
                ExprKind::Is(_, _, pat) => return self.names_stay_in(pat, scope, above, known),
                ExprKind::Match { scrut, arms, .. } if scrut == e => return b.arms[arms].iter().all(|a| self.names_stay_in(a.pat, scope, above, known)),
                ExprKind::For { iter, pat, .. } if iter == e => return self.names_stay_in(pat, scope, above, known),
                ExprKind::Assign { place, value } if value == e => {
                    let mut at = place;
                    while let ExprKind::Field(x, _) | ExprKind::Index(x, _) = b.exprs[at].kind {
                        at = x;
                    }
                    return matches!(b.exprs[at].kind, ExprKind::Local(l) if self.name_stays_in(l, scope, above, known));
                }
                ExprKind::Assign { place, .. } if place == e => return true,
                ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. } | Callee::Service { .. }, args, .. } => {
                    if b.args[args].iter().any(|a| a.mode == Mode::Mut && !self.holds_no_view(b.exprs[a.value].ty, 0)) {
                        return false;
                    }
                }
                ExprKind::Closure(_) | ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Yield(_) | ExprKind::Fail { .. } => return false,
                ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Slice { .. } | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Adt { .. } | ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::ElseOption { .. } | ExprKind::PropagateOption(_) => {}
                ExprKind::Coerce(c, _) if !matches!(c, Coercion::Closure | Coercion::Boxed | Coercion::ToMut) => {}
                _ => return false,
            }
            e = up;
        }
    }
    fn names_stay_in(&self, pat: PatId, scope: ExprId, above: &[ExprId], known: &mut Vec<LocalId>) -> bool {
        let b = &self.body;
        match b.pats[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Or(l) | PatKind::Tuple(l) => b.pat_lists[l].iter().all(|p| self.names_stay_in(*p, scope, above, known)),
            PatKind::Variant { fields, .. } => b.field_pats[fields].iter().all(|p| self.names_stay_in(p.1, scope, above, known)),
            PatKind::Bind { local, sub } if sub.is_none() => self.name_stays_in(local, scope, above, known),
            _ => false,
        }
    }
    fn name_stays_in(&self, l: LocalId, scope: ExprId, above: &[ExprId], known: &mut Vec<LocalId>) -> bool {
        if known.contains(&l) || self.holds_no_view(self.body.locals[l].ty, 0) {
            return true;
        }
        known.push(l);
        let (made, whole) = (self.body.locals[l].span, self.body.exprs[scope].span);
        whole.lo <= made.lo && made.hi <= whole.hi && self.uses_of(l).into_iter().all(|e| self.stays_in(e, scope, above, known))
    }
}
