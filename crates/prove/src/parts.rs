use crate::law::lawful;
use crate::shared::Shared;
use dream_base::FxHashSet;
use dream_sema::resolve;
use dream_thir::*;

struct Sides<'p> {
    sh: &'p Shared<'p>,
    b: &'p Body,
    bounds: &'p [Bound],
}

pub fn compares_parts<'p>(sh: &'p Shared<'p>, bounds: &'p [Bound], eq: DefId) -> bool {
    let Some(b) = sh.p.body(eq) else { return false };
    let [own, other] = b.params[..] else { return false };
    let Some(value) = b.value.0.some() else { return false };
    if !b.requires.is_empty() {
        return false;
    }
    let sides = Sides { sh, b, bounds };
    let value = sides.bare(value);
    match b.exprs[value].kind {
        ExprKind::Match { scrut, arms, .. } => sides.variants(scrut, &b.arms[arms], own, other),
        _ => sides.all_equal(value, &[(own, other)]),
    }
}

impl Sides<'_> {
    fn bare(&self, mut e: ExprId) -> ExprId {
        while let ExprKind::Block { stmts, tail } = self.b.exprs[e].kind
            && self.b.stmts[stmts].is_empty()
            && tail.is_some()
        {
            e = tail;
        }
        e
    }
    fn all_equal(&self, e: ExprId, pairs: &[(LocalId, LocalId)]) -> bool {
        let e = self.bare(e);
        match self.b.exprs[e].kind {
            ExprKind::Bool(holds) => holds,
            ExprKind::Logic(LogicOp::And, x, y) => self.all_equal(x, pairs) && self.all_equal(y, pairs),
            ExprKind::Binary(BinOp::Eq, _, x, y) => self.same_part(x, y, pairs),
            ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } => {
                let [x, y] = self.b.args[args] else { return false };
                let of = self.b.exprs[x.value].ty.erase_views();
                let found = resolve::find_impl_in(self.sh.p, self.bounds, self.sh.ids.eq, of, &[], 0);
                found.is_some_and(|(im, _)| self.sh.p.impls[&im].methods.values().any(|m| *m == def)) && self.same_part(x.value, y.value, pairs)
            }
            _ => false,
        }
    }
    fn same_part(&self, x: ExprId, y: ExprId, pairs: &[(LocalId, LocalId)]) -> bool {
        let t = self.b.exprs[x].ty;
        t.erase_views() == self.b.exprs[y].ty.erase_views() && self.lawful(t) && self.same_place(x, y, pairs)
    }
    fn same_place(&self, x: ExprId, y: ExprId, pairs: &[(LocalId, LocalId)]) -> bool {
        match (self.b.exprs[x].kind, self.b.exprs[y].kind) {
            (ExprKind::Local(x), ExprKind::Local(y)) => pairs.contains(&(x, y)),
            (ExprKind::Field(x, i), ExprKind::Field(y, j)) => i == j && self.same_place(x, y, pairs),
            _ => false,
        }
    }
    fn lawful(&self, t: Ty) -> bool {
        match t.erase_views().kind() {
            TyKind::Bool | TyKind::Int(_) | TyKind::Char | TyKind::Str => true,
            TyKind::Slice(x) | TyKind::Array(x, _) => self.lawful(x),
            TyKind::Tuple(ts) => ts.iter().all(|x| self.lawful(*x)),
            TyKind::Adt(d, args) => {
                let ids = &self.sh.ids;
                if d == ids.string || [ids.vec, ids.option, ids.result].contains(&d) {
                    return args.iter().all(|x| self.lawful(*x));
                }
                matches!(resolve::find_impl_in(self.sh.p, self.bounds, ids.eq, t.erase_views(), &[], 0), Some((im, [])) if !self.sh.is_std(im) && lawful(self.sh, im))
            }
            _ => false,
        }
    }
    fn variants(&self, scrut: ExprId, arms: &[Arm], own: LocalId, other: LocalId) -> bool {
        let ExprKind::Tuple(both) = self.b.exprs[scrut].kind else { return false };
        let [x, y] = self.b.expr_lists[both] else { return false };
        if !self.same_place(x, y, &[(own, other)]) {
            return false;
        }
        let mut seen = FxHashSet::default();
        arms.iter().enumerate().all(|(i, arm)| {
            if arm.guard.is_some() {
                return false;
            }
            match self.b.pats[arm.pat].kind {
                PatKind::Wild => i + 1 == arms.len() && matches!(self.b.exprs[self.bare(arm.body)].kind, ExprKind::Bool(false)),
                PatKind::Tuple(sides) => {
                    let [x, y] = self.b.pat_lists[sides] else { return false };
                    let (PatKind::Variant { variant, fields: xs }, PatKind::Variant { variant: too, fields: ys }) = (self.b.pats[x].kind, self.b.pats[y].kind) else { return false };
                    let (xs, ys) = (&self.b.field_pats[xs], &self.b.field_pats[ys]);
                    variant == too && seen.insert(variant) && xs.len() == ys.len() && self.pairs(xs, ys).is_some_and(|pairs| self.all_equal(arm.body, &pairs))
                }
                _ => false,
            }
        })
    }
    fn pairs(&self, xs: &[(u32, PatId)], ys: &[(u32, PatId)]) -> Option<Vec<(LocalId, LocalId)>> {
        let bound = |p: PatId| match self.b.pats[p].kind {
            PatKind::Bind { local, sub } if sub.is_none() => Some(Some(local)),
            PatKind::Wild => Some(None),
            _ => None,
        };
        let mut pairs = vec![];
        for (x, y) in xs.iter().zip(ys) {
            match (x.0 == y.0, bound(x.1)?, bound(y.1)?) {
                (true, Some(a), Some(b)) => pairs.push((a, b)),
                (true, None, None) => {}
                _ => return None,
            }
        }
        Some(pairs)
    }
}
