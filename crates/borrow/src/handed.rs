use crate::check::Checker;
use dream_base::{Diag, Span};
use dream_thir::*;

fn holds(outer: Span, inner: Span) -> bool {
    outer.lo <= inner.lo && inner.hi <= outer.hi
}

impl Checker<'_> {
    pub fn hand_over_what_was_matched(&self, d: Diag, bound: LocalId) -> Diag {
        let mut uses = self.b.exprs.iter().filter(|x| matches!(x.kind, ExprKind::Local(l) if l == bound));
        let (Some(once), None) = (uses.next(), uses.next()) else { return d };
        if self.runs_again(once.span, self.b.locals[bound].span) {
            return d;
        }
        match self.looked_at_for(bound).filter(|(e, owner)| self.is_done_with(*owner, self.span(*e))) {
            Some((e, _)) => d.insert_before(self.span(e), "move "),
            None => d,
        }
    }
    fn looked_at_for(&self, bound: LocalId) -> Option<(ExprId, LocalId)> {
        let at = self.b.locals[bound].span;
        let binds = |p: PatId| p.is_some() && holds(self.b.pats[p].span, at);
        let in_exprs = self.b.exprs.iter().filter_map(|x| match x.kind {
            ExprKind::Is(e, Mode::Read, p) if binds(p) => Some((e, p)),
            ExprKind::Match { scrut, mode: Mode::Read, arms } => self.b.arms[arms].iter().find(|a| binds(a.pat)).map(|a| (scrut, a.pat)),
            ExprKind::For { pat, iter, mode: Mode::Read, .. } if binds(pat) => Some((iter, pat)),
            _ => None,
        });
        let in_lets = self.b.stmts.raw.iter().filter_map(|s| match s.kind {
            StmtKind::Let { pat, init, mode: Mode::Read, .. } if init.is_some() && binds(pat) => Some((init, pat)),
            _ => None,
        });
        let (e, _) = in_exprs.chain(in_lets).min_by_key(|(_, p)| self.b.pats[*p].span.hi - self.b.pats[*p].span.lo)?;
        Some((e, self.owner_of_the_place(e)?))
    }
    fn owner_of_the_place(&self, mut e: ExprId) -> Option<LocalId> {
        while let ExprKind::Field(x, _) | ExprKind::Coerce(_, x) = self.b.exprs[e].kind {
            e = x;
        }
        let ExprKind::Local(l) = self.b.exprs[e].kind else { return None };
        let owns = matches!(self.b.locals[l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && !matches!(self.b.locals[l].ty.kind(), TyKind::View(_) | TyKind::MutRef(_));
        owns.then_some(l)
    }
    fn is_done_with(&self, owner: LocalId, at: Span) -> bool {
        let is_used_later = |x: &Expr| matches!(x.kind, ExprKind::Local(l) if l == owner) && x.span.lo >= at.hi;
        !self.b.exprs.iter().any(is_used_later) && !self.runs_again(at, self.b.locals[owner].span)
    }
    fn runs_again(&self, at: Span, made: Span) -> bool {
        let is_around = |s: Span| holds(s, at) && !holds(s, made);
        self.b.exprs.iter().any(|x| match x.kind {
            ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::Closure(_) => is_around(x.span),
            ExprKind::For { iter, .. } => is_around(x.span) && !holds(self.span(iter), at),
            _ => false,
        })
    }
}
