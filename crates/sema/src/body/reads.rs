use super::select::Sel;
use super::*;

impl Fcx<'_> {
    pub fn asked(&mut self, e: ast::ExprId) -> ExprId {
        let v = self.meant_as(e, Ty::BOOL);
        let v = self.lent_as_bool(v);
        self.coerce(v, Ty::BOOL)
    }
    #[inline]
    pub fn lent_as_bool(&mut self, e: ExprId) -> ExprId {
        if self.body.exprs[e].ty.has_no_parts() {
            return e;
        }
        self.lent_where(e, |f, t| t == Ty::BOOL || f.s.infer.kind(t) == Some(Kind::Any)).unwrap_or(e)
    }
    pub fn lent_to_index(&mut self, e: ExprId) -> Option<ExprId> {
        self.lent_where(e, |f, t| matches!(t.kind(), TyKind::Array(..) | TyKind::Slice(_) | TyKind::Str) || f.view_of(t).is_some() || f.has_an_index(t))
    }
    fn has_an_index(&mut self, t: Ty) -> bool {
        let tr = self.cx.lang.index;
        if tr.is_none() {
            return false;
        }
        let before = self.s.infer.snapshot();
        let by = self.s.infer.fresh(Kind::Any, Span::NONE);
        let found = !matches!(self.select(t, TraitRef { def: tr, args: intern_tys(&[by]) }), Sel::None);
        self.s.infer.rollback(before);
        found
    }
    #[inline]
    pub fn compared(&mut self, op: ast::BinOp, e: ExprId) -> ExprId {
        if self.body.exprs[e].ty.has_no_parts() { e } else { self.compared_inside(op, e) }
    }
    fn compared_inside(&mut self, op: ast::BinOp, e: ExprId) -> ExprId {
        let e = self.opened(e, Mode::Read);
        let t = self.shallow_ty(e);
        if !op.is_compare() || self.lends(t).is_none() || self.compares_itself(op, t) {
            return e;
        }
        match self.lent_to_read(e, t, self.span_of(e)) {
            Some(lent) => self.compared_inside(op, lent),
            None => e,
        }
    }
    fn compares_itself(&mut self, op: ast::BinOp, t: Ty) -> bool {
        let l = &self.cx.lang;
        let tr = if matches!(op, ast::BinOp::Eq | ast::BinOp::Ne) { l.eq } else { l.ord };
        let t = self.see_through(t);
        tr.is_none() || !matches!(self.select(t, TraitRef { def: tr, args: &[] }), Sel::None)
    }
    fn lent_where(&mut self, mut e: ExprId, fits: impl Fn(&mut Self, Ty) -> bool) -> Option<ExprId> {
        let t = self.shallow_ty(e);
        self.lends(t)?;
        let outer = self.see_through(t);
        if fits(self, outer) {
            return None;
        }
        let (_, all) = self.lending(t)?;
        let steps = 1 + all.iter().position(|t| fits(self, *t))?;
        for _ in 0..steps {
            e = self.lent_to_read(e, self.shallow_ty(e), self.span_of(e))?;
        }
        self.lent_to_operators.push(e);
        Some(e)
    }
    #[inline]
    pub fn is_lent_to_an_operator(&self, e: ExprId) -> bool {
        !self.lent_to_operators.is_empty() && self.begins_with_what_is_lent(e)
    }
    fn begins_with_what_is_lent(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) = self.body.exprs[e].kind {
            e = b;
        }
        self.lent_to_operators.contains(&e)
    }
    pub fn stays_as_it_is(&self, mut e: ExprId) -> Diag {
        let d = Diag::error("E0208", self.span_of(e), "this cannot be changed here");
        while let ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) = self.body.exprs[e].kind {
            e = b;
        }
        match self.advice_on(e, Mode::Mut) {
            Some(said) => d.note(said),
            None => d,
        }
    }
    pub fn lent_at_last(&mut self, t: Ty) -> Option<Ty> {
        self.lending(t)?.1.last().copied()
    }
    pub fn test_of(&self, text: &str, t: Ty) -> Option<String> {
        let short = if text.len() < 30 && !text.contains('\n') { text } else { "value" };
        let lang = &self.cx.lang;
        Some(match t.kind() {
            TyKind::Str => format!("{short} != \"\""),
            TyKind::Slice(_) | TyKind::Array(..) => format!("{short}.len > 0"),
            TyKind::Adt(o, _) if o == lang.option => format!("{short} is Some(x)"),
            TyKind::Adt(o, _) if o == lang.vec || o == lang.string => format!("{short}.len > 0"),
            _ if t.is_numeric() || self.s.infer.kind(t).is_some() => format!("{short} != 0"),
            _ => return None,
        })
    }
    fn lender(&self, t: Ty) -> Option<(Symbol, dream_thir::Lends)> {
        let lends = self.lends(t)?;
        Some((self.cx.name(self.see_through(t).as_adt()?.0), lends))
    }
    pub fn why_only_read(&self, e: ExprId) -> Option<String> {
        let (by, lends) = self.lender(self.shallow_ty(e))?;
        Some(lends.why_only_read(by, self.cx.sm.text(self.span_of(e))))
    }
    fn taken_from(&self, at: Span, lends: dream_thir::Lends) -> String {
        let text = self.cx.sm.text(at);
        let short = if text.contains([' ', '\n']) { "value" } else { text };
        format!("{short}.{}()", lends.method)
    }
    pub fn told_to_take(&self, d: Diag, at: Span, t: Ty) -> Diag {
        let Some((by, lends)) = self.lender(t) else { return d };
        let d = d.note(format!("`{by}` lends it, and `{}` takes it out", self.taken_from(at, lends)));
        if self.cx.sm.text(at).contains([' ', '\n']) { d } else { d.insert_after(at, format!(".{}()", lends.method)) }
    }
    pub fn told_what_is_lent(&self, d: Diag, e: ExprId) -> Diag {
        let Some((by, lends)) = self.lender(self.shallow_ty(e)) else { return d };
        d.note(format!("comparisons, `!`, `[..]` and conditions read what `{by}` lends, anything else takes it out first: `{}`", self.taken_from(self.span_of(e), lends)))
    }
    pub fn told_who_compares(&self, d: Diag, op: ast::BinOp, e: ExprId) -> Diag {
        let Some((by, lends)) = self.lender(self.shallow_ty(e)) else { return d };
        let own = if matches!(op, ast::BinOp::Eq | ast::BinOp::Ne) { "an `Eq`" } else { "an `Ord`" };
        d.note(format!("`{by}` has {own} of its own, which compares it as a whole: `{}` is what it lends", self.taken_from(self.span_of(e), lends)))
    }
    pub fn told_what_a_pattern_means(&mut self, known: usize, at: Span, t: Ty) {
        let Some((by, lends)) = self.lender(self.s.infer.shallow(t)) else { return };
        if let Some(d) = self.diags[known..].iter_mut().find(|d| d.code == "E0200" && d.span.lo == at.lo && d.notes.is_empty()) {
            d.notes.push(format!("a pattern means the `{by}` itself: match on what its `{}()` gives", lends.method));
        }
    }
}
