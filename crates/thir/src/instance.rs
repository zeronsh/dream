use crate::*;

impl Callee {
    fn with(self, f: &mut dyn FnMut(Ty) -> Ty) -> Callee {
        match self {
            Callee::Fn { def, args } => Callee::Fn { def, args: each(args, f) },
            Callee::Trait { method, self_ty, args } => Callee::Trait { method, self_ty: f(self_ty), args: each(args, f) },
            Callee::Service { service, method, args } => Callee::Service { service: f(service), method, args: each(args, f) },
            Callee::Value(e) => Callee::Value(e),
        }
    }
}
fn each(ts: Tys, f: &mut dyn FnMut(Ty) -> Ty) -> Tys {
    intern_tys(&ts.iter().map(|t| f(*t)).collect::<Vec<_>>())
}
fn of_errors(m: ErrorMap, f: &mut dyn FnMut(Ty) -> Ty) -> ErrorMap {
    match m {
        ErrorMap::From { def, args } => ErrorMap::From { def, args: each(args, f) },
        _ => m,
    }
}

impl Body {
    pub fn with_types(&self, f: &mut dyn FnMut(Ty) -> Ty) -> Body {
        let mut b = self.clone();
        for x in &mut b.exprs.raw {
            x.ty = f(x.ty);
            match &mut x.kind {
                ExprKind::Const(_, args) | ExprKind::FnItem(_, args) => *args = each(args, f),
                ExprKind::Intrinsic { targs, .. } => *targs = each(targs, f),
                ExprKind::ConstParam(t) | ExprKind::Repeat(_, t) | ExprKind::Fail { set: t, .. } => *t = f(*t),
                ExprKind::Call { callee, fails, .. } => (*callee, *fails) = (callee.with(f), f(*fails)),
                ExprKind::For { source: IterSource::Next { args, .. }, .. } => *args = each(args, f),
                ExprKind::Propagate { map, .. } | ExprKind::PropagateResult { map, .. } => *map = of_errors(*map, f),
                _ => {}
            }
        }
        for q in &mut b.pats.raw {
            q.ty = f(q.ty);
            match &mut q.kind {
                PatKind::ErrorCase { ty, .. } => *ty = f(*ty),
                PatKind::IterSeq { next, .. } => *next = next.with(f),
                _ => {}
            }
        }
        for part in &mut b.interp.raw {
            if let InterpPart::Expr { method, .. } = part {
                *method = method.with(f);
            }
        }
        for s in &mut b.stmts.raw {
            if let StmtKind::Provide { service, .. } = &mut s.kind {
                *service = f(*service);
            }
        }
        b.locals.raw.iter_mut().for_each(|l| l.ty = f(l.ty));
        for c in &mut b.closures.raw {
            c.ret = f(c.ret);
            c.needs.iter_mut().chain(&mut c.fails).chain(c.given.iter_mut().map(|g| &mut g.0)).for_each(|t| *t = f(*t));
        }
        b.asks.clear();
        b.copies.clear();
        b.needs_at.iter_mut().for_each(|n| n.0 = f(n.0));
        b
    }
}
