use super::*;

impl Fcx<'_> {
    pub fn change_behind(&mut self, v: ExprId, source: Ty, any: Tys, declared: bool) -> ExprId {
        let span = self.span_of(v);
        let v = if let TyKind::MutRef(x) = self.shallow_ty(v).kind() { self.push(ExprKind::Coerce(Coercion::Through, v), x, span) } else { v };
        if declared && let Some(put) = self.put_behind(v, source, any, Mode::Mut) {
            return put;
        }
        let (from, to) = (self.show(source), self.show(Ty::new(TyKind::Any(any))));
        let d = Diag::error("E0208", span, format!("`{to}` can be replaced as a whole here, so this `{from}` cannot be lent for it"));
        self.diags.push(d.note(format!("a parameter that is written `mut {to}` takes a `{from}` too; elsewhere keep it in a variable of the type `{to}`")));
        self.error(span)
    }

    pub fn keep_behind(&mut self) {
        let lent = |l: &Local| l.kind == LocalKind::Param(Mode::Mut) && matches!(l.ty.kind(), TyKind::Any(_));
        let handed = |t: Ty| {
            !t.has_no_parts() && match t.kind() {
                TyKind::MutRef(x) => x.is_lent_behind(),
                TyKind::Any(_) => t.is_lent_behind(),
                _ => false,
            }
        };
        if !self.body.locals.iter().any(lent) && !self.body.exprs.iter().any(|x| handed(x.ty)) {
            return;
        }
        let whole = |e: ExprId| {
            let x = self.body.exprs.get(e)?;
            let is_lent = matches!(x.kind, ExprKind::Local(l) if lent(&self.body.locals[l]));
            (is_lent || handed(x.ty)).then_some(e)
        };
        let gives_places = self.cx.p.fns.get(&self.owner).is_some_and(|s| matches!(s.ret.kind(), TyKind::MutRef(x) if !x.is_lent_behind()));
        let mut found: Vec<ExprId> = vec![];
        for x in self.body.exprs.iter() {
            match x.kind {
                ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => found.extend(whole(place)),
                ExprKind::Match { scrut, mode: Mode::Mut, .. } | ExprKind::Is(scrut, Mode::Mut, _) if !handed(self.body.exprs[scrut].ty) => found.extend(whole(scrut)),
                ExprKind::Adt { fields, .. } => found.extend(self.body.field_inits[fields].iter().filter(|f| f.mode == Mode::Mut).filter_map(|f| whole(f.value))),
                ExprKind::Call { callee, args, .. } => {
                    let args = self.body.args[args].iter().enumerate();
                    found.extend(args.filter(|(i, a)| a.mode == Mode::Mut && !self.leaves_whole(callee, *i)).filter_map(|(_, a)| whole(a.value)));
                }
                ExprKind::Coerce(Coercion::ToMut, y) if !handed(x.ty) => found.extend(whole(y)),
                ExprKind::Return(v) if gives_places => self.ends_of(v, &mut |e| found.extend(whole(e))),
                _ => {}
            }
        }
        let bound = |s: &Stmt| if let StmtKind::Let { init, els: ExprId::NONE, mode: Mode::Mut, .. } = s.kind { whole(init).filter(|e| !handed(self.body.exprs[*e].ty)) } else { None };
        found.extend(self.body.stmts.raw.iter().filter_map(bound));
        if gives_places {
            self.ends_of(self.body.value.0, &mut |e| found.extend(whole(e)));
        }
        for e in found {
            let mut root = e;
            while let ExprKind::Coerce(_, x) = self.body.exprs[root].kind {
                root = x;
            }
            let at = if let ExprKind::Local(l) = self.body.exprs[root].kind { Some(self.body.locals[l].span) } else { None };
            let (name, ty) = (self.cx.sm.text(self.span_of(e)), self.show(self.see_through(self.body.exprs[e].ty)));
            let d = Diag::error("E0208", self.span_of(e), format!("`{name}` cannot be replaced as a whole: a value of one certain type may have been lent for this `{ty}`"));
            let d = if let Some(at) = at { d.label(at, "lent here") } else { d };
            self.diags.push(d.note("its methods can change it; to put another value in its place, let the caller do that, or take it as a field of a struct"));
        }
    }
    fn leaves_whole(&self, callee: Callee, i: usize) -> bool {
        let p = &self.cx.p;
        let declared = |d: DefId| p.fns.get(&d).and_then(|s| s.params.get(i)).is_some_and(|q| matches!(q.ty.kind(), TyKind::Any(_)));
        let sees_what_is_inside = |d: DefId| {
            let home = p.defs[d].parent;
            let of = p.impls.get(&home).map_or(home, |x| if let ImplOf::Trait(t) = x.of { t.def } else { DefId::NONE });
            i == 0 && of.is_some() && of == self.cx.lang.downcast
        };
        match callee {
            Callee::Fn { def, .. } | Callee::Service { method: def, .. } => declared(def) || sees_what_is_inside(def),
            Callee::Trait { method, args, .. } => declared(method) || sees_what_is_inside(method) || i == 0 && crate::any::dispatches(p, method, args),
            Callee::Value(_) => false,
        }
    }
    fn ends_of(&self, e: ExprId, each: &mut impl FnMut(ExprId)) {
        let Some(x) = self.body.exprs.get(e) else { return };
        match x.kind {
            ExprKind::Block { tail, .. } => self.ends_of(tail, each),
            ExprKind::If { then, els, .. } => {
                self.ends_of(then, each);
                self.ends_of(els, each);
            }
            ExprKind::Match { arms, .. } => self.body.arms[arms].iter().for_each(|a| self.ends_of(a.body, each)),
            ExprKind::Coerce(_, x) => self.ends_of(x, each),
            _ => each(e),
        }
    }
}
