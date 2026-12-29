use dream_base::FxHashMap;
use dream_thir::order::{children, stmt_children};
use dream_thir::*;

pub struct BoxThatStays {
    pub made: ExprId,
    pub statements: Vec<ExprId>,
}

pub fn boxed_closure(b: &Body, e: ExprId) -> Option<ClosureId> {
    let TyKind::Fn(f) = b.exprs[e].ty.kind() else { return None };
    if f.kind != FnKind::Owned {
        return None;
    }
    match b.exprs[e].kind {
        ExprKind::Closure(c) => Some(c),
        ExprKind::Coerce(Coercion::Closure, x) => match b.exprs[x].kind {
            ExprKind::Closure(c) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

pub fn boxes_that_stay(p: &Program, b: &Body, is_alloc: &dyn Fn(Ty) -> bool, stays: &dyn Fn(ClosureId) -> bool) -> Vec<BoxThatStays> {
    let boxes: Vec<ExprId> = b.exprs.iter_enumerated().map(|x| x.0).filter(|e| boxed_closure(b, *e).is_some_and(|c| stays(c) && takes_no_closure(p, b, c))).collect();
    if boxes.is_empty() {
        return vec![];
    }
    let ways = Ways::of(p, b, is_alloc);
    let found = boxes.into_iter().filter(|e| ways.nobody_else_holds(*e)).map(|made| BoxThatStays { made, statements: ways.statements_around(made) });
    found.filter(|x| !x.statements.is_empty()).collect()
}

fn takes_no_closure(p: &Program, b: &Body, c: ClosureId) -> bool {
    b.closures[c].captures.iter().all(|q| q.ghost || !may_hold_a_closure(p, b.locals[q.local].ty, &mut vec![]))
}

fn may_hold_a_closure(p: &Program, t: Ty, seen: &mut Vec<Ty>) -> bool {
    match t.kind() {
        TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::Param(..) => true,
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| may_hold_a_closure(p, *t, seen)),
        TyKind::Array(x, _) | TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) => may_hold_a_closure(p, x, seen),
        TyKind::Adt(d, args) => {
            if seen.contains(&t) {
                return false;
            }
            if seen.len() > 40 {
                return true;
            }
            seen.push(t);
            args.iter().any(|t| may_hold_a_closure(p, *t, seen)) || p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| may_hold_a_closure(p, f.ty.subst(args), seen)))
        }
        TyKind::Never | TyKind::Str | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => false,
        _ => t != Ty::UNIT,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Above {
    Nothing,
    Expr(ExprId),
    Statement { block: ExprId, pat: PatId, is_plain: bool },
}

struct Ways<'a> {
    p: &'a Program,
    b: &'a Body,
    is_alloc: &'a dyn Fn(Ty) -> bool,
    above: FxHashMap<ExprId, Above>,
}

impl<'a> Ways<'a> {
    fn of(p: &'a Program, b: &'a Body, is_alloc: &'a dyn Fn(Ty) -> bool) -> Ways<'a> {
        let mut above = FxHashMap::default();
        for (e, x) in b.exprs.iter_enumerated() {
            children(b, e, &mut |c| _ = above.insert(c, Above::Expr(e)));
            let ExprKind::Block { stmts, tail } = x.kind else { continue };
            for s in &b.stmts[stmts] {
                let pat = if let StmtKind::Let { pat, .. } = s.kind { pat } else { PatId::NONE };
                let is_plain = matches!(s.kind, StmtKind::Let { els, .. } if els.is_none()) || matches!(s.kind, StmtKind::Expr(_) | StmtKind::Expect(_));
                stmt_children(s, &mut |c| _ = above.insert(c, Above::Statement { block: e, pat, is_plain }));
            }
            if tail.is_some() {
                above.insert(tail, Above::Statement { block: e, pat: PatId::NONE, is_plain: true });
            }
        }
        Ways { p, b, is_alloc, above }
    }
    fn above(&self, e: ExprId) -> Above {
        self.above.get(&e).copied().unwrap_or(Above::Nothing)
    }
    fn holds(&self, t: Ty) -> bool {
        may_hold_a_closure(self.p, t, &mut vec![])
    }
    fn is_the_tail(&self, block: ExprId, e: ExprId) -> bool {
        matches!(self.b.exprs[block].kind, ExprKind::Block { tail, .. } if tail == e)
    }
    fn nobody_else_holds(&self, made: ExprId) -> bool {
        let b = self.b;
        let mut e = made;
        loop {
            let up = match self.above(e) {
                Above::Nothing => return false,
                Above::Statement { block, is_plain, .. } if self.is_the_tail(block, e) && is_plain => block,
                Above::Statement { pat, is_plain, .. } => return is_plain && pat.is_some() && e != made && self.is_only_looked_at_by_its_name(pat),
                Above::Expr(up) => up,
            };
            let goes_on = match b.exprs[up].kind {
                ExprKind::Call { .. } => self.is_a_plain_call(up, e),
                ExprKind::Adt { base, .. } => base.is_none(),
                ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Field(..) | ExprKind::Block { .. } => true,
                ExprKind::Index(of, _) => of == e,
                ExprKind::Coerce(c, _) => !matches!(c, Coercion::Boxed | Coercion::ToGhost),
                ExprKind::If { cond, .. } => cond != e,
                ExprKind::Match { scrut, .. } => scrut != e,
                _ => false,
            };
            if !goes_on {
                return false;
            }
            if !self.holds(b.exprs[up].ty) && matches!(b.exprs[up].kind, ExprKind::Call { .. }) {
                return true;
            }
            e = up;
        }
    }
    fn is_a_plain_call(&self, call: ExprId, with: ExprId) -> bool {
        let b = self.b;
        let ExprKind::Call { callee, args, jumps: false, .. } = b.exprs[call].kind else { return false };
        let others = b.args[args].iter().filter(|a| a.value != with);
        let keeps_nothing = match callee {
            Callee::Fn { def, .. } => self.p.sig(def).needs.iter().all(|n| (self.is_alloc)(*n)),
            Callee::Value(f) => f == with || !self.holds(b.exprs[f].ty),
            _ => false,
        };
        keeps_nothing && others.into_iter().all(|a| a.mode != Mode::Mut && !self.holds(b.exprs[a.value].ty)) && b.args[args].iter().all(|a| a.value != with || a.mode != Mode::Mut)
    }
    fn is_only_looked_at_by_its_name(&self, pat: PatId) -> bool {
        let PatKind::Bind { local, sub } = self.b.pats[pat].kind else { return false };
        if sub.is_some() || self.b.locals[local].mutable || matches!(self.b.locals[local].ty.kind(), TyKind::Fn(_) | TyKind::Closure(..)) {
            return false;
        }
        self.is_only_looked_at(local)
    }
    fn is_only_looked_at(&self, l: LocalId) -> bool {
        let b = self.b;
        if b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l)) {
            return false;
        }
        b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(x) if x == l)).all(|x| self.is_a_look(x.0))
    }
    fn is_a_look(&self, mut e: ExprId) -> bool {
        let b = self.b;
        loop {
            let Above::Expr(up) = self.above(e) else { return false };
            match b.exprs[up].kind {
                ExprKind::Field(..) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, _) => {}
                ExprKind::Index(of, _) if of == e => {}
                ExprKind::Len(_) => return true,
                ExprKind::Call { callee: Callee::Value(f), .. } if f == e => return !self.holds(b.exprs[up].ty),
                ExprKind::Call { args, .. } => {
                    let is_read = b.args[args].iter().all(|a| a.value != e || a.mode == Mode::Read);
                    return is_read && self.is_a_plain_call(up, e) && !self.holds(b.exprs[up].ty);
                }
                ExprKind::For { iter, pat, mode: Mode::Read, .. } if iter == e => {
                    let PatKind::Bind { local, sub } = b.pats[pat].kind else { return false };
                    return sub.is_none() && !b.locals[local].mutable && self.is_only_called(local);
                }
                _ => return false,
            }
            e = up;
        }
    }
    fn is_only_called(&self, l: LocalId) -> bool {
        let b = self.b;
        let calls = |e: ExprId| match self.above(e) {
            Above::Expr(up) => matches!(b.exprs[up].kind, ExprKind::Call { callee: Callee::Value(f), .. } if f == e) && !self.holds(b.exprs[up].ty),
            _ => false,
        };
        !b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l)) && b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(x) if x == l)).all(|x| calls(x.0))
    }
    fn statements_around(&self, made: ExprId) -> Vec<ExprId> {
        let (b, mut e, mut out) = (self.b, made, vec![]);
        loop {
            match self.above(e) {
                Above::Nothing => return out,
                Above::Statement { block, is_plain, .. } => {
                    let ExprKind::Block { stmts, .. } = b.exprs[block].kind else { return out };
                    if !is_plain || b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { .. })) {
                        if is_plain {
                            out.push(e);
                        }
                        return out;
                    }
                    out.push(e);
                    e = block;
                }
                Above::Expr(up) => match b.exprs[up].kind {
                    ExprKind::Closure(_) | ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::Call { jumps: true, .. } => return out,
                    ExprKind::For { iter, .. } if iter != e => return out,
                    ExprKind::Break { id, .. } => {
                        let Some(around) = b.exprs.iter_enumerated().find(|x| matches!(x.1.kind, ExprKind::Loop { id: of, .. } if of == id)) else { return out };
                        e = around.0;
                    }
                    _ => e = up,
                },
            }
        }
    }
}
