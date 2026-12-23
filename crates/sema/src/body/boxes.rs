use super::*;

impl Fcx<'_> {
    pub fn in_a_box(&self, t: Ty) -> Option<Ty> {
        match t.kind() {
            TyKind::Adt(d, args) if d == self.cx.lang.boxed && d.is_some() => Some(self.s.infer.shallow(args[0])),
            _ => None,
        }
    }
    pub fn past_a_box(&self, want: Ty) -> Ty {
        if want == NO {
            return want;
        }
        self.in_a_box(self.s.infer.shallow(want)).unwrap_or(want)
    }
    pub fn boxed(&mut self, e: ExprId, source: Ty, to: Ty, read: bool) -> Option<ExprId> {
        let target = self.see_through(to);
        let unknown = |t: Ty| matches!(t.kind(), TyKind::Infer(_));
        let span = self.span_of(e);
        match (self.in_a_box(source), self.in_a_box(target)) {
            (None, Some(inside)) if !read && target == to && !unknown(source) => {
                let v = self.coerce(e, inside);
                let target = self.inherent(to, sym::NEW)?;
                let sig = self.cx.p.fns.get(&target.def)?;
                Some(self.finish_call(target.def, target.trait_, sig, target.inst, &[v], vec![], span, span))
            }
            (Some(inside), None) if !unknown(target) && (read || target != to || self.is_copy(inside)) => {
                let lent = self.unboxed(e, source, span)?;
                Some(self.convert(lent, to, read))
            }
            _ => None,
        }
    }
    fn unboxed(&mut self, e: ExprId, t: Ty, span: Span) -> Option<ExprId> {
        self.in_a_box(self.see_through(t))?;
        self.lent_by(e, t, span)
    }
    pub fn opened(&mut self, e: ExprId, mode: Mode) -> ExprId {
        let t = self.shallow_ty(e);
        let boxed = self.see_through(t);
        if self.in_a_box(boxed).is_none() {
            return e;
        }
        let span = self.span_of(e);
        if mode == Mode::Move && t == boxed {
            let Some(target) = self.inherent(boxed, Symbol::intern("unbox")) else {
                return e;
            };
            let sig = &self.cx.p.fns[&target.def];
            return self.finish_call(target.def, target.trait_, sig, target.inst, &[e], vec![], span, span);
        }
        let Some(lent) = self.unboxed(e, t, span) else {
            return e;
        };
        let lent = if mode == Mode::Mut { self.to_change(lent) } else { lent };
        self.opened(lent, mode)
    }
}
