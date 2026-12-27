use super::Fcx;
use dream_thir::*;

impl Fcx<'_> {
    pub(super) fn keep_as_written(&mut self, v: ExprId) {
        if self.early.is_some() || v.is_none() {
            return;
        }
        let x = self.body.exprs[v];
        match x.kind {
            ExprKind::Coerce(Coercion::ArrayToSlice, _) if self.is_written(v) => {
                self.make_vec(v);
                let ExprKind::Coerce(_, vec) = self.body.exprs[v].kind else { return };
                let made = self.push(ExprKind::Comptime(vec), self.body.exprs[vec].ty, x.span);
                self.body.exprs[v].kind = ExprKind::Coerce(Coercion::VecToSlice, made);
            }
            ExprKind::Coerce(_, inner) => self.keep_as_written(inner),
            ExprKind::Block { tail, .. } => self.keep_as_written(tail),
            ExprKind::If { then, els, .. } => {
                self.keep_as_written(then);
                self.keep_as_written(els);
            }
            ExprKind::Match { arms, .. } => {
                let bodies: Vec<ExprId> = self.body.arms[arms].iter().map(|a| a.body).collect();
                bodies.into_iter().for_each(|b| self.keep_as_written(b));
            }
            ExprKind::Adt { fields, base, .. } if base.is_none() => {
                let values: Vec<ExprId> = self.body.field_inits[fields].iter().map(|f| f.value).collect();
                values.into_iter().for_each(|v| self.keep_as_written(v));
            }
            _ => {}
        }
    }
    pub(super) fn is_lasting(&mut self, place: ExprId) -> bool {
        let ExprKind::Field(of, i) = self.body.exprs[place].kind else { return false };
        let mut t = self.shallow_ty(of);
        while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
            t = self.s.infer.shallow(x);
        }
        let field = t.as_adt().and_then(|(d, _)| self.cx.p.adts.get(&d)?.variants.first()?.fields.get(i as usize));
        field.is_some_and(|f| f.lasting)
    }
    fn make_vec(&mut self, v: ExprId) {
        let x = self.body.exprs[v];
        let parts = match x.kind {
            ExprKind::Coerce(Coercion::ArrayToSlice, list) => {
                let TyKind::Slice(item) = self.s.infer.shallow(x.ty).kind() else { return };
                let kind = match self.body.exprs[list].kind {
                    ExprKind::Array(l) => ExprKind::VecLit(l),
                    ExprKind::Repeat(value, n) => {
                        let Some(n) = n.as_const() else { return };
                        let count = self.push(ExprKind::Int(n), Ty::USIZE, x.span);
                        ExprKind::VecRepeat(value, count)
                    }
                    _ => return,
                };
                self.body.exprs[list].kind = kind;
                self.body.exprs[list].ty = Ty::adt(self.cx.lang.vec, &[item]);
                self.body.exprs[v].kind = ExprKind::Coerce(Coercion::VecToSlice, list);
                match kind {
                    ExprKind::VecLit(l) => self.body.expr_lists[l].to_vec(),
                    ExprKind::VecRepeat(value, _) => vec![value],
                    _ => vec![],
                }
            }
            ExprKind::Array(l) | ExprKind::Tuple(l) => self.body.expr_lists[l].to_vec(),
            ExprKind::Repeat(value, _) => vec![value],
            ExprKind::Adt { fields, .. } => self.body.field_inits[fields].iter().map(|f| f.value).collect(),
            _ => return,
        };
        parts.into_iter().for_each(|x| self.make_vec(x));
    }
    fn is_written(&self, v: ExprId) -> bool {
        let all = |l: &[ExprId]| l.iter().all(|x| self.is_written(*x));
        match self.body.exprs[v].kind {
            ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Const(..) => true,
            ExprKind::Coerce(Coercion::ArrayToSlice, x) => matches!(self.body.exprs[x].kind, ExprKind::Array(_) | ExprKind::Repeat(..)) && self.is_written(x),
            ExprKind::Repeat(x, n) => n.as_const().is_some() && self.is_written(x),
            ExprKind::Unary(_, _, x) | ExprKind::Field(x, _) => self.is_written(x),
            ExprKind::Binary(_, _, a, b) => self.is_written(a) && self.is_written(b),
            ExprKind::Array(l) | ExprKind::Tuple(l) => all(&self.body.expr_lists[l]),
            ExprKind::Adt { fields, base, .. } if base.is_none() => self.body.field_inits[fields].iter().all(|f| f.mode == Mode::Move && self.is_written(f.value)),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } if args.is_empty() => self.cx.src[def].thunk.is_some() && self.cx.p.fns[&def].needs.is_empty(),
            _ => false,
        }
    }
}
