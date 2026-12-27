use super::select::Sel;
use super::*;

impl Fcx<'_> {
    pub fn index_call(&mut self, base: ExprId, t: Ty, i: ast::ExprId, span: Span) -> ExprId {
        let tr = self.cx.lang.index;
        let t = self.see_through(t);
        let by = self.s.infer.fresh(Kind::Any, span);
        let known = if tr.is_some() { self.select(t, TraitRef { def: tr, args: intern_tys(&[by]) }) } else { Sel::None };
        if matches!(known, Sel::None) {
            return self.cannot_be_indexed(base, t, i, span);
        }
        let mut key = ExprId::NONE;
        if matches!(known, Sel::Unknown) {
            key = self.expr(i, NO);
            self.settle();
            let k = self.see_through(self.shallow_ty(key));
            if k == Ty::ERROR {
                return self.error(span);
            }
            if !self.s.infer.unify(by, k) || matches!(self.select(t, TraitRef { def: tr, args: intern_tys(&[by]) }), Sel::None) {
                self.diags.push(Diag::error("E0207", self.span_of(key), format!("{} cannot be indexed by {}", self.quoted(t), self.quoted(k))));
                return self.error(span);
            }
        }
        let target = self.trait_target(tr, self.cx.p.traits[&tr].methods[0].1, t, Some(vec![by]), span);
        let sig = &self.cx.p.fns[&target.def];
        let to = sig.params[1].ty.subst(&target.inst);
        let to = self.normalize(to);
        if key.is_none() {
            key = self.expr(i, to);
        }
        let key = self.read_as(key, to);
        let call = self.finish_call(target.def, target.trait_, sig, target.inst, &[base, key], vec![], span, span);
        self.by_index.push((call, by));
        call
    }

    pub fn to_change(&mut self, e: ExprId) -> ExprId {
        let x = self.body.exprs[e];
        let (ExprKind::Field(b, _) | ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, b)) = x.kind else {
            return match self.by_index.iter().find(|c| c.0 == e) {
                Some(&(_, by)) => self.index_to_change(x, by),
                None if self.by_lending.contains(&e) => self.lending_to_change(x).unwrap_or(e),
                None => e,
            };
        };
        let n = self.to_change(b);
        if n == b {
            return e;
        }
        match x.kind {
            ExprKind::Field(_, i) => {
                let from = self.see_through(self.shallow_ty(n));
                let kept = match from.kind() {
                    TyKind::Adt(d, args) => self.cx.p.adts[&d].variants[0].fields[i as usize].ty.subst(args),
                    TyKind::Tuple(ts) => ts[i as usize],
                    _ => x.ty,
                };
                let kept = self.normalize(kept);
                let ty = match (kept.kind(), self.s.infer.shallow(x.ty).kind()) {
                    (TyKind::View(_), _) => x.ty,
                    (_, TyKind::View(t)) => t,
                    _ => x.ty,
                };
                let n = self.lent_by_call(n);
                self.push(ExprKind::Field(n, i), ty, x.span)
            }
            ExprKind::Index(_, i) => self.push(ExprKind::Index(n, i), x.ty, x.span),
            ExprKind::Slice { lo, hi, inclusive, .. } => self.push(ExprKind::Slice { base: n, lo, hi, inclusive }, x.ty, x.span),
            ExprKind::Coerce(c, _) => self.push(ExprKind::Coerce(c, n), x.ty, x.span),
            _ => unreachable!(),
        }
    }

    fn index_to_change(&mut self, x: Expr, by: Ty) -> ExprId {
        let ExprKind::Call { args, .. } = x.kind else { unreachable!() };
        let [base, key] = self.body.args[args] else { unreachable!() };
        let base = self.to_change(base.value);
        let t = self.see_through(self.shallow_ty(base));
        let tr = self.cx.lang.index_mut;
        if tr.is_none() || matches!(self.select(t, TraitRef { def: tr, args: intern_tys(&[by]) }), Sel::None) {
            self.diags.push(Diag::error("E0207", x.span, format!("what {} gives for `[..]` can only be read", self.quoted(t))).note(format!("`impl IndexMut<{}>` for it says which place is changed", self.show(by))));
            return self.error(x.span);
        }
        let target = self.trait_target(tr, self.cx.p.traits[&tr].methods[0].1, t, Some(vec![by]), x.span);
        let sig = &self.cx.p.fns[&target.def];
        let base = self.lent_by_call(base);
        let call = self.finish_call(target.def, target.trait_, sig, target.inst, &[base, key.value], vec![], x.span, x.span);
        self.given_place(call)
    }

    fn cannot_be_indexed(&mut self, base: ExprId, t: Ty, i: ast::ExprId, span: Span) -> ExprId {
        self.expr(i, NO);
        let d = Diag::error("E0207", span, format!("{} cannot be indexed", self.quoted(t)));
        let place = self.cx.sm.text(self.span_of(base));
        let d = match t.kind() {
            TyKind::Adt(d2, _) if d2 == self.cx.lang.map && !place.contains('\n') => {
                let key = self.cx.sm.text(self.ast.exprs[i].span);
                d.note(format!("a key may be missing: read it with `{place}.get({key}) else {{ .. }}`, set it with `{place}.insert({key}, value)`"))
            }
            TyKind::Opaque(..) => d.note("an iterator has no positions: collect it first, `let all: Vec<_> = ...collect()`, or take one with `.nth(i)`"),
            TyKind::Tuple(_) => d.note("the parts of a tuple are `.0`, `.1` and so on"),
            TyKind::Adt(..) if let Some(inside) = self.lent_at_last(t) => d.note(format!("neither can the {} that it lends", self.quoted(inside))),
            TyKind::Adt(..) => d.note(format!("`impl Index<usize> for {}` says what `[..]` gives", self.show(t))),
            _ => d,
        };
        self.diags.push(d);
        self.error(span)
    }
}
