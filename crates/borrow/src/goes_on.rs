use dream_base::{FxHashMap, FxHashSet};
use dream_thir::*;
use std::rc::Rc;

#[derive(Clone)]
struct Holder {
    local: LocalId,
    is_boxed: bool,
    beside: Beside,
}
type Beside = Rc<FxHashSet<LocalId>>;

struct Uses<'a> {
    b: &'a Body,
    fine: FxHashSet<ExprId>,
    lent_in_a_box: FxHashSet<ExprId>,
    near: FxHashMap<ExprId, Beside>,
    holders: FxHashMap<ExprId, Holder>,
}

pub fn closures_that_go_on(b: &Body, shown: &[Vec<LocalId>]) -> Vec<(ClosureId, LocalId)> {
    let mut all = vec![];
    if shown.iter().all(Vec::is_empty) {
        return all;
    }
    let uses = Uses::of(b, shown);
    for (e, x) in b.exprs.raw.iter().enumerate() {
        if let ExprKind::Closure(c) = x.kind
            && !shown[c.0 as usize].is_empty()
            && b.closures[c].kind != FnKind::Once
            && !uses.stays_here(ExprId(e as u32), shown, &shown[c.0 as usize], &mut vec![])
        {
            all.push((c, shown[c.0 as usize][0]));
        }
    }
    all
}

impl<'a> Uses<'a> {
    fn of(b: &'a Body, shown: &[Vec<LocalId>]) -> Uses<'a> {
        let wanted: FxHashSet<LocalId> = shown.iter().flatten().copied().collect();
        let mut uses = Uses { b, fine: FxHashSet::default(), lent_in_a_box: FxHashSet::default(), near: FxHashMap::default(), holders: FxHashMap::default() };
        let roots: Vec<(ExprId, Vec<LocalId>)> = b.closures.raw.iter().map(|c| (c.body, c.params.iter().map(|q| q.local).collect())).chain([(b.value.0, b.params.to_vec())]).collect();
        for (e, x) in b.exprs.raw.iter().enumerate() {
            match x.kind {
                ExprKind::Call { callee, args, .. } => {
                    if let Callee::Value(f) = callee {
                        uses.is_fine(f);
                    }
                    for a in b.args[args].iter().filter(|a| a.mode == Mode::Read) {
                        uses.is_fine(a.value);
                        if matches!(b.exprs[a.value].ty.kind(), TyKind::Fn(f) if f.kind == FnKind::Owned) {
                            uses.lent_in_a_box.insert(place_of(b, a.value));
                        }
                    }
                }
                ExprKind::Block { stmts, tail } => {
                    let mut named: FxHashSet<LocalId> = roots.iter().filter(|r| r.0 == ExprId(e as u32)).flat_map(|r| r.1.iter().copied()).collect();
                    for s in &b.stmts[stmts] {
                        let beside: Beside = Rc::new(named.clone());
                        let StmtKind::Let { pat, init, els, .. } = s.kind else {
                            if let StmtKind::Expr(e) = s.kind {
                                uses.is_near(e, &beside);
                            }
                            continue;
                        };
                        uses.is_near(init, &beside);
                        if let PatKind::Bind { local, sub } = b.pats[pat].kind
                            && sub.is_none()
                            && els.is_none()
                            && init.is_some()
                            && !b.locals[local].mutable
                        {
                            let is_boxed = !matches!(b.locals[local].ty.kind(), TyKind::Closure(..));
                            uses.hold(init, &Holder { local, is_boxed, beside: beside.clone() });
                        }
                        bound_by(b, pat, &mut |l| if wanted.contains(&l) {
                            named.insert(l);
                        });
                    }
                    uses.is_near(tail, &Rc::new(named));
                }
                _ => {}
            }
        }
        uses
    }
    fn is_fine(&mut self, e: ExprId) {
        self.fine.insert(place_of(self.b, e));
    }
    fn is_near(&mut self, e: ExprId, beside: &Beside) {
        if e.is_none() {
            return;
        }
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Closure(_) => _ = self.near.insert(e, beside.clone()),
            ExprKind::Call { .. } | ExprKind::Coerce(..) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Interp { .. } | ExprKind::Is(..) | ExprKind::Len(_) | ExprKind::Cast(_) | ExprKind::Return(_) | ExprKind::ToResult(_) | ExprKind::Propagate { .. } | ExprKind::PropagateOption(_) | ExprKind::PropagateResult { .. } | ExprKind::Adt { .. } | ExprKind::Slice { .. } | ExprKind::Assign { .. } | ExprKind::Binary { .. } | ExprKind::Unary { .. } => order::children(b, e, &mut |x| self.is_near(x, beside)),
            _ => {}
        }
    }
    fn hold(&mut self, e: ExprId, by: &Holder) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Coerce(_, x) => self.hold(x, by),
            ExprKind::Adt { fields, base, .. } if base.is_none() => b.field_inits[fields].iter().for_each(|f| self.hold(f.value, by)),
            ExprKind::Tuple(all) | ExprKind::Array(all) | ExprKind::VecLit(all) => b.expr_lists[all].iter().for_each(|x| self.hold(*x, by)),
            _ => _ = self.holders.insert(e, by.clone()),
        }
    }
    fn is_used_beside(&self, l: LocalId, body: ExprId) -> bool {
        let all = self.b.exprs.raw.iter().filter(|x| matches!(x.kind, ExprKind::Local(x) if x == l)).count();
        all > uses_below(self.b, body, l)
    }
    fn stays_here(&self, e: ExprId, all: &[Vec<LocalId>], shown: &[LocalId], open: &mut Vec<LocalId>) -> bool {
        let lasts = |beside: &Beside| shown.iter().all(|l| beside.contains(l));
        if self.fine.contains(&e) {
            let is_literal = matches!(self.b.exprs[e].kind, ExprKind::Closure(_));
            return !is_literal || !self.lent_in_a_box.contains(&e) || self.near.get(&e).is_some_and(lasts);
        }
        let Some(h) = self.holders.get(&e) else { return false };
        if open.contains(&h.local) || !lasts(&h.beside) {
            return false;
        }
        open.push(h.local);
        let shows_it = |c: usize| h.is_boxed || self.b.closures.raw[c].kind == FnKind::Once && all[c].contains(&h.local);
        let is_taken = self.b.closures.raw.iter().enumerate().any(|(i, c)| shows_it(i) && c.captures.iter().any(|q| q.local == h.local && !q.ghost && (c.moves || q.mode != Mode::Read)));
        let goes_with_another = self.b.closures.raw.iter().any(|c| c.captures.iter().any(|q| q.local == h.local && !q.ghost && (c.moves || q.mode == Mode::Move)) && self.is_used_beside(h.local, c.body));
        !is_taken && !goes_with_another && self.b.exprs.raw.iter().enumerate().all(|(e, x)| !matches!(x.kind, ExprKind::Local(l) if l == h.local) || self.stays_here(ExprId(e as u32), all, shown, open))
    }
}

fn uses_below(b: &Body, e: ExprId, l: LocalId) -> usize {
    let mut n = matches!(b.exprs[e].kind, ExprKind::Local(x) if x == l) as usize;
    order::children(b, e, &mut |x| n += uses_below(b, x, l));
    n
}

pub(crate) fn place_of(b: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Coerce(_, x) | ExprKind::Field(x, _) | ExprKind::Index(x, _) = b.exprs[e].kind {
        e = x;
    }
    e
}

pub(crate) fn bound_by(b: &Body, pat: PatId, out: &mut dyn FnMut(LocalId)) {
    if pat.is_none() {
        return;
    }
    match b.pats[pat].kind {
        PatKind::Bind { local, sub } => {
            out(local);
            bound_by(b, sub, out);
        }
        PatKind::Struct { fields } | PatKind::Variant { fields, .. } => b.field_pats[fields].iter().for_each(|f| bound_by(b, f.1, out)),
        PatKind::Tuple(items) => b.pat_lists[items].iter().for_each(|p| bound_by(b, *p, out)),
        _ => {}
    }
}
