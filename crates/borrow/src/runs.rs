use crate::Flows;
use crate::check::Checker;
use crate::flow;
use crate::path::Path;
use crate::shown::without_open_answers;
use dream_thir::reads::tracked;
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<Vec<DefId>> = const { RefCell::new(vec![]) };
}

pub fn once_params(sig: Option<&FnSig>) -> u64 {
    let Some(s) = sig.filter(|s| s.params.len() <= 64) else { return 0 };
    s.params.iter().enumerate().filter(|(_, q)| flow::callback_type(q.ty, &s.generics).is_some_and(|ft| ft.kind == FnKind::Once)).fold(0, |m, (i, _)| m | 1 << i)
}

pub fn always_runs(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    if runs_the_body_of_a_scope(p, callee, param) {
        return true;
    }
    let Callee::Fn { def, .. } = callee else { return false };
    let sig = p.sig(def);
    if once_params(Some(sig)) >> param & 1 == 0 || sig.generator.is_some() {
        return false;
    }
    if let Some(known) = flows.skipped(def) {
        return known >> param & 1 == 0;
    }
    let Some(body) = flows.bodies.body(def) else { return false };
    if OPEN.with_borrow(|o| o.contains(&def)) {
        return false;
    }
    OPEN.with_borrow_mut(|o| o.push(def));
    let ((skipped, reads), rests_on_known) = without_open_answers(|| tracked(|| {
        flows.bodies.body(def);
        flows.apart(|s| crate::check_body(p, flows, s, def, body).skipped)
    }));
    let outermost = OPEN.with_borrow_mut(|o| {
        o.pop();
        o.is_empty()
    });
    if rests_on_known && (skipped == 0 || outermost) {
        flows.set_skipped(def, skipped, reads);
    }
    skipped >> param & 1 == 0
}
fn runs_the_body_of_a_scope(p: &Program, callee: Callee, param: usize) -> bool {
    let (Callee::Fn { def, .. } | Callee::Service { method: def, .. }) = callee else { return false };
    let sig = p.sig(def);
    let gets_a_scope = |f: &FnTy| f.kind == FnKind::Once && f.params.iter().any(|q| q.0 == Mode::Mut && crate::beside::is_scope(p, q.1.erase_views()));
    p.is_std(def) && sig.params.get(param).and_then(|q| flow::callback_type(q.ty, &sig.generics)).is_some_and(gets_a_scope)
}

pub fn only_runs(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return false };
    let s = p.sig(def);
    let runs = |q: &Param| q.mode == Mode::Read && flow::callback_type(q.ty, &s.generics).is_some_and(|f| f.kind != FnKind::Owned);
    s.params.get(param).is_some_and(runs) && crate::outlive::may_run_later(p, flows, callee, param) == crate::beside::Later::No
}

pub fn may_go_to_no_task(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    let Callee::Fn { def, .. } = callee else { return false };
    if once_params(Some(p.sig(def))) >> param & 1 == 0 || always_runs(p, flows, callee, param) || crate::outlive::may_run_later(p, flows, callee, param) != crate::beside::Later::WithAScope {
        return false;
    }
    let Some(body) = flows.bodies.body(def).filter(|_| !p.is_std(def)) else { return false };
    without_open_answers(|| flows.apart(|s| crate::check_with(p, flows, s, def, body, crate::Asks { tasks_run: true, ..Default::default() }))).0.skipped >> param & 1 == 1
}

impl Checker<'_> {
    pub fn always_runs(&self, callee: Callee, param: usize) -> bool {
        always_runs(self.p, self.flows, callee, param) || self.tasks_run && crate::outlive::may_run_later(self.p, self.flows, callee, param).may_be()
    }
    pub fn note_skipped_callbacks(&mut self) {
        for i in flow::bits(self.once_params & !self.skipped) {
            let c = self.s.state.cells[self.b.params[i].0 as usize];
            let finished = self.s.sets.get(c.done).iter().any(|d| self.s.tokens.paths[*d as usize] == Path::ROOT);
            let run = self.s.sets.get(c.gone).iter().all(|g| self.ran.contains(&self.s.tokens.gone[*g as usize].span));
            if !finished || !run {
                self.skipped |= 1 << i;
            }
        }
    }

    pub fn rejects_only_plain(&mut self, pat: PatId) -> bool {
        let q = self.b.pats[pat];
        let PatKind::Variant { variant, fields } = q.kind else { return false };
        let TyKind::Adt(d, args) = q.ty.kind() else { return false };
        let adt = &self.p.adts[&d];
        let others_plain = adt.variants.iter().enumerate().all(|(i, v)| i as u32 == variant || v.fields.iter().all(|f| !self.is_linear(f.ty.subst(args))));
        others_plain && self.b.field_pats[fields].iter().all(|f| self.is_irrefutable(f.1))
    }
    pub fn forget_unmatched(&mut self, cond: ExprId, holds: bool) {
        if !self.reach || self.linears.is_empty() {
            return;
        }
        match self.b.exprs[cond].kind {
            ExprKind::Coerce(_, x) => self.forget_unmatched(x, holds),
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => self.forget_unmatched(tail, holds),
            ExprKind::Unary(UnOp::Not, _, x) => self.forget_unmatched(x, !holds),
            ExprKind::Logic(op, a, b) => {
                let both = op == if holds { LogicOp::And } else { LogicOp::Or };
                if both {
                    self.forget_unmatched(a, holds);
                }
                if both || !holds {
                    self.forget_unmatched(b, holds);
                }
            }
            ExprKind::Is(_, _, pat) if !holds => {
                let whole = self.b.pats[pat].span;
                for l in self.linears.clone() {
                    let span = self.b.locals[l].span;
                    if whole.lo <= span.lo && span.hi <= whole.hi {
                        let mut c = self.s.state.cells[l.0 as usize];
                        self.take(&mut c, Path::ROOT, span, true);
                        if let Some(homes) = self.homes.as_mut() {
                            homes.lasting.insert(l.0 as usize);
                        }
                        self.s.state.set(l.0 as usize, c);
                    }
                }
            }
            _ => {}
        }
    }
    pub fn is_irrefutable(&self, pat: PatId) -> bool {
        match self.b.pats[pat].kind {
            PatKind::Wild => true,
            PatKind::Bind { sub, .. } => sub.is_none() || self.is_irrefutable(sub),
            PatKind::Struct { fields } => self.b.field_pats[fields].iter().all(|f| self.is_irrefutable(f.1)),
            PatKind::Tuple(l) => self.b.pat_lists[l].iter().all(|x| self.is_irrefutable(*x)),
            _ => false,
        }
    }
}
