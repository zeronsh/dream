use super::owners::Kept;
use super::stays::Seen;
use super::*;
use crate::resolve;
use dream_base::List;

const MOST_NESTED: u32 = 6;

pub(super) type Above = [ExprId];

#[derive(Default)]
pub(super) struct Plan {
    pub(super) exprs: Vec<(ExprId, Ty)>,
    pub(super) callees: Vec<(ExprId, Callee)>,
    pub(super) rets: Vec<(ClosureId, Ty)>,
    pub(super) pats: Vec<(PatId, Ty)>,
    pub(super) locals: Vec<(LocalId, Ty, LocalKind)>,
    pub(super) literals: Vec<ExprId>,
    pub(super) allocs: Vec<(ClosureId, Ty)>,
    pub(super) moved: Vec<ExprId>,
    pub(super) moved_last: Vec<(ExprId, ExprId, LocalId)>,
    pub(super) owned: Vec<(ExprId, ExprId)>,
    pub(super) shown: Vec<(ExprId, Ty)>,
    pub(super) nexts: Vec<(ExprId, Tys)>,
    pub(super) parts: Vec<(ExprId, ExprId, Callee)>,
    pub(super) makes: usize,
    pub(super) ends_of: Option<ClosureId>,
    pub(super) sources: usize,
    pub(super) most_sources: usize,
    pub(super) grows: bool,
    pub(super) keepers: Vec<LocalId>,
    pub(super) kept: Vec<Kept>,
    pub(super) asked: Vec<ExprId>,
    pub(super) views: Vec<LocalId>,
    pub(super) taken: Vec<(ExprId, ClosureId, usize)>,
}

impl Plan {
    pub(super) fn lengths(&self) -> [usize; 6] {
        [self.exprs.len(), self.literals.len(), self.owned.len(), self.moved.len(), self.locals.len(), self.pats.len()]
    }
    pub(super) fn cut_to(&mut self, to: [usize; 6]) {
        self.exprs.truncate(to[0]);
        self.literals.truncate(to[1]);
        self.owned.truncate(to[2]);
        self.moved.truncate(to[3]);
        self.locals.truncate(to[4]);
        self.pats.truncate(to[5]);
    }
}

struct Stage {
    ty: Ty,
    item: Ty,
}

pub(super) fn is_kept_text(x: &Expr) -> bool {
    x.ty == Ty::STR && matches!(x.kind, ExprKind::Interp { scratch: false, .. })
}

impl Fcx<'_> {
    pub(super) fn own_texts_of_iterators(&mut self) {
        let makes_texts = |c: &Closure| c.ret.any(&mut |t| t == Ty::STR);
        if !self.shows_texts || self.early.is_some() || self.spec {
            return;
        }
        let taken_apart = |x: &Expr| match x.kind {
            ExprKind::Match { scrut, mode, .. } | ExprKind::Is(scrut, mode, _) => mode != Mode::Mut && self.body.exprs[scrut].ty.any(&mut |t| t == Ty::STR),
            _ => false,
        };
        let by_closures = self.body.closures.iter().any(makes_texts);
        let (mut is_made, mut is_asked) = (false, by_closures);
        for x in self.body.exprs.iter() {
            match x.kind {
                ExprKind::Interp { .. } => is_made |= is_kept_text(x),
                ExprKind::Coerce(Coercion::StringToStr, of) => is_made |= by_closures && matches!(self.body.exprs[of].kind, ExprKind::Local(_)) || self.shows_what_is_made(x),
                ExprKind::Match { .. } | ExprKind::Is(..) if !is_asked => is_asked = taken_apart(x),
                _ => {}
            }
        }
        let may_own = if is_made { self.may_become_an_owner() } else { vec![] };
        if !is_made || !is_asked && may_own.is_empty() || self.diags.iter().any(|d| d.is_error()) {
            return;
        }
        let mut done: Vec<LocalId> = vec![];
        let mut above = self.what_is_above();
        let of_iterators = |s: &Self, e: ExprId, x: &Expr| by_closures && s.uses_up_an_iterator(e, x);
        let ends: Vec<(ExprId, bool)> = self.body.exprs.iter_enumerated().map(|(e, x)| (e, taken_apart(x))).filter(|(e, apart)| *apart || of_iterators(self, *e, &self.body.exprs[*e])).collect();
        for (e, is_taken_apart) in ends {
            if is_taken_apart {
                let mut plan = Plan::default();
                if self.plan_what_is_matched(e, &above, &mut plan).is_some() && plan.makes > 0 && self.follow_locals(&above, &mut plan).is_some() && self.lend_allocs(&above, &mut plan).is_some() {
                    done.extend(plan.keepers.iter().copied());
                    self.change_to(plan, &mut above);
                }
                continue;
            }
            let may_grow = self.grows(e);
            let tries = (1..=self.sources_of(e)).rev().flat_map(|n| [(n, true), (n, false)]).filter(|t| may_grow || !t.1);
            for (most_sources, grows) in tries {
                let mut plan = Plan { most_sources, grows, ..Plan::default() };
                if self.plan_the_end(e, &above, &mut plan).is_some() && plan.sources > 0 && self.follow_locals(&above, &mut plan).is_some() && self.lend_allocs(&above, &mut plan).is_some() {
                    done.extend(plan.keepers.iter().copied());
                    self.change_to(plan, &mut above);
                    break;
                }
            }
        }
        for l in may_own {
            if self.body.locals[l].kind != LocalKind::Var || done.contains(&l) {
                continue;
            }
            let mut plan = Plan { keepers: vec![l], ..Plan::default() };
            if self.follow_locals(&above, &mut plan).is_some() && plan.makes > 0 && self.lend_allocs(&above, &mut plan).is_some() {
                done.extend(plan.keepers.iter().copied());
                self.change_to(plan, &mut above);
            }
        }
    }
    pub(super) fn what_is_above(&self) -> Vec<ExprId> {
        let mut above = vec![ExprId::NONE; self.body.exprs.len()];
        for (e, _) in self.body.exprs.iter_enumerated() {
            dream_thir::order::children(&self.body, e, &mut |x| above[x.0 as usize] = e);
        }
        above
    }
    pub(super) fn shows_what_is_made(&self, x: &Expr) -> bool {
        let of = |x: ExprId| self.body.exprs[x];
        matches!(x.kind, ExprKind::Coerce(Coercion::StringToStr, x) if matches!(of(x).kind, ExprKind::Call { .. } | ExprKind::Block { .. } | ExprKind::If { .. } | ExprKind::Match { .. }) && of(x).ty == self.string())
    }
    fn with_its_text(&self, t: Ty) -> Ty {
        if t == Ty::STR { self.string() } else { t.map(&mut |t| if matches!(t.kind(), TyKind::Str | TyKind::Tuple(_)) { self.with_its_text(t) } else { t }) }
    }
    pub(super) fn string(&self) -> Ty {
        Ty::adt(self.cx.lang.string, &[])
    }
    fn takes_iterators(&self, x: ExprKind) -> Option<(DefId, Tys, List<Arg>)> {
        let (d, given, args) = match x {
            ExprKind::Call { callee: Callee::Fn { def: d, args: given } | Callee::Trait { method: d, args: given, .. }, args, .. } => (d, given, args),
            _ => return None,
        };
        (!given.is_empty() && !args.is_empty()).then_some((d, given, args))
    }
    pub(super) fn is_a_method_of_iterators(&self, d: DefId) -> bool {
        self.cx.p.lang.items.get(&sym::ITER) == Some(&self.cx.p.defs[d].parent)
    }
    fn uses_up_an_iterator(&self, e: ExprId, x: &Expr) -> bool {
        match x.kind {
            ExprKind::For { source, mode, .. } => mode != Mode::Mut && matches!(source, IterSource::Generator),
            _ => !matches!(x.ty.kind(), TyKind::Opaque(..)) && self.sources_of(e) > 0,
        }
    }
    fn grown_by(&self, d: DefId, given: Tys) -> Vec<usize> {
        let Some(sig) = self.cx.p.fns.get(&d).filter(|_| self.is_a_method_of_iterators(d)) else { return vec![] };
        let returns = |i: usize| {
            sig.generics.params.iter().any(|g| matches!(g.kind, GenericKind::Implicit(b) if matches!(b.kind(), TyKind::Fn(f) if matches!(f.ret.kind(), TyKind::Param(k, _) if k as usize == i) && f.params.iter().any(|p| p.0 == Mode::Move && p.1 == f.ret))))
        };
        let starts = |i: usize| sig.params.iter().any(|p| p.mode == Mode::Move && matches!(p.ty.kind(), TyKind::Param(k, _) if k as usize == i));
        (2..given.len()).filter(|i| self.with_its_text(given[*i]) != given[*i] && matches!(given[*i].kind(), TyKind::Str | TyKind::Tuple(_)) && starts(*i) && returns(*i)).collect()
    }
    fn grows(&self, e: ExprId) -> bool {
        match self.body.exprs[e].kind {
            ExprKind::For { iter, .. } => self.grows(iter),
            kind => self.takes_iterators(kind).is_some_and(|(d, given, args)| !self.grown_by(d, given).is_empty() || self.body.args[args].iter().any(|a| matches!(self.body.exprs[a.value].ty.kind(), TyKind::Opaque(..)) && self.grows(a.value))),
        }
    }
    fn sources_of(&self, e: ExprId) -> usize {
        match self.body.exprs[e].kind {
            ExprKind::For { iter, .. } => self.sources_of(iter),
            ExprKind::Local(_) => self.named_chain(e).map_or(0, |c| self.sources_of(c.1)),
            kind => self.takes_iterators(kind).map_or(0, |(_, _, args)| {
                let args = &self.body.args[args];
                let of_a_closure = |e: ExprId| self.inner_iterator(e).map_or(0, |e| self.sources_of(e)).max(self.makes_a_text(e) as usize);
                args.iter().map(|a| if matches!(self.body.exprs[a.value].ty.kind(), TyKind::Opaque(..)) { self.sources_of(a.value) } else { of_a_closure(a.value) }).sum::<usize>()
            }),
        }
    }
    fn named_chain(&self, e: ExprId) -> Option<(PatId, ExprId)> {
        let x = &self.body.exprs[e];
        let (ExprKind::Local(l), TyKind::Opaque(..)) = (x.kind, x.ty.kind()) else { return None };
        let is_captured = self.body.closures.iter().any(|c| c.captures.iter().any(|x| x.local == l));
        let (pat, init, mode) = self.let_of(l)?;
        (mode != Mode::Mut && !is_captured && self.uses_of(l).len() == 1).then_some((pat, init))
    }
    fn closure_in(&self, mut e: ExprId) -> Option<ClosureId> {
        while let ExprKind::Coerce(Coercion::Closure, x) = self.body.exprs[e].kind {
            e = x;
        }
        if let ExprKind::Closure(c) = self.body.exprs[e].kind { Some(c) } else { None }
    }
    fn inner_iterator(&self, e: ExprId) -> Option<ExprId> {
        let c = &self.body.closures[self.closure_in(e)?];
        matches!(c.ret.kind(), TyKind::Opaque(..)).then_some(c.body)
    }
    fn makes_a_text(&self, e: ExprId) -> bool {
        self.closure_in(e).is_some_and(|c| self.body.closures[c].ret.any(&mut |t| t == Ty::STR))
    }

    fn plan_the_end(&self, e: ExprId, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        if let ExprKind::For { iter, pat, .. } = self.body.exprs[e].kind {
            let of = self.stage(iter, self.body.pats[pat].ty, plan)?;
            return self.retype_pat(pat, of.item, Mode::Move, plan);
        }
        let now = self.stage(e, NO, plan)?.ty;
        self.follow(e, now, above, plan)
    }
    fn plan_what_is_matched(&self, e: ExprId, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        let (ExprKind::Match { scrut, .. } | ExprKind::Is(scrut, ..)) = self.body.exprs[e].kind else { return None };
        let owned = self.with_its_text(self.body.exprs[scrut].ty);
        self.retype_ends(scrut, owned, plan)?;
        self.follow_up(scrut, owned, above, plan)
    }
    fn follow_locals(&self, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        let (mut k, mut owners) = (0, 0);
        loop {
            while k < plan.locals.len() {
                let (l, ty, _) = plan.locals[k];
                k += 1;
                if plan.locals[..k - 1].iter().any(|p| p.0 == l) {
                    continue;
                }
                let captured = self.body.closures.iter().any(|c| c.captures.iter().any(|x| x.local == l));
                if captured || ty == self.string() && self.body.locals[l].mutable {
                    return None;
                }
                for e in self.uses_of(l) {
                    if !plan.moved.contains(&e) {
                        self.follow(e, ty, above, plan)?;
                    }
                }
            }
            let Some(&l) = plan.keepers.get(owners) else { break };
            owners += 1;
            self.plan_owner(l, above, plan)?;
        }
        let is_right = (0..plan.moved.len()).all(|i| self.is_used_no_more(plan.moved[i], above, plan)) && plan.locals.iter().all(|l| self.stays_as_long_as_it_is_seen(l, above, plan)) && self.owners_hold(above, plan);
        is_right.then_some(())
    }
    fn is_used_no_more(&self, moved: ExprId, above: &[ExprId], plan: &mut Plan) -> bool {
        let ExprKind::Local(l) = self.body.exprs[moved].kind else { return true };
        let ways = |mut e: ExprId| {
            let mut way = vec![e];
            while let Some(up) = above[e.0 as usize].some() {
                way.push(up);
                e = up;
            }
            way.reverse();
            way
        };
        let gives = ways(moved);
        self.uses_of(l).into_iter().filter(|e| *e != moved).all(|e| {
            let other = ways(e);
            let together = gives.iter().zip(&other).take_while(|(x, y)| x == y).count();
            let is_put_off = other.windows(2).any(|w| if let ExprKind::Block { stmts, .. } = self.body.exprs[w[0]].kind { self.body.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Defer(d) if d == w[1])) } else { false });
            let side_by_side = together > 0 && matches!(self.body.exprs[gives[together - 1]].kind, ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Adt { .. });
            if is_put_off || !side_by_side || self.body.exprs[moved].span.lo >= self.body.exprs[e].span.lo {
                return !is_put_off;
            }
            let whole = gives[together - 1];
            let is_only_put_together = gives[together - 1..gives.len() - 1].iter().all(|x| matches!(self.body.exprs[*x].kind, ExprKind::Coerce(Coercion::StringToStr, _)) || !self.parts_put_together(*x).is_empty());
            if !is_only_put_together || plan.moved.contains(&e) || !self.holds_no_view(self.body.exprs[other[together]].ty, 0) {
                return false;
            }
            plan.moved_last.push((whole, gives[together], l));
            true
        })
    }
    fn parts_put_together(&self, e: ExprId) -> Vec<ExprId> {
        match self.body.exprs[e].kind {
            ExprKind::Tuple(l) => self.body.expr_lists[l].to_vec(),
            ExprKind::Adt { fields, base, .. } if base.is_none() && self.body.field_inits[fields].iter().all(|f| f.mode != Mode::Mut) => self.body.field_inits[fields].iter().map(|f| f.value).collect(),
            _ => vec![],
        }
    }
    fn move_last(&mut self, moved: Vec<(ExprId, ExprId, LocalId)>) {
        let mut done: Vec<ExprId> = vec![];
        for &(whole, _, of) in &moved {
            if done.contains(&whole) {
                continue;
            }
            done.push(whole);
            let mut stmts = vec![];
            for part in self.parts_put_together(whole) {
                if moved.iter().any(|m| m.0 == whole && m.1 == part) {
                    continue;
                }
                let x = self.body.exprs[part];
                let asked = self.body.exprs.push(x);
                let (l, made) = self.declare(of, x.ty, asked);
                self.body.locals[l].mutable = false;
                stmts.push(made);
                self.body.exprs[part].kind = ExprKind::Local(l);
            }
            let x = self.body.exprs[whole];
            let tail = self.body.exprs.push(x);
            self.body.exprs[whole].kind = ExprKind::Block { stmts: self.body.stmts.extend(stmts), tail };
        }
    }
    fn stays_as_long_as_it_is_seen(&self, &(l, ty, kind): &(LocalId, Ty, LocalKind), above: &[ExprId], plan: &Plan) -> bool {
        if !matches!(ty.kind(), TyKind::View(_)) && !matches!(kind, LocalKind::Borrow) {
            return true;
        }
        let made = self.body.locals[l].span;
        let holds = |outer: Span, inner: Span| outer.lo <= inner.lo && inner.hi <= outer.hi;
        let end_of = |mut e: ExprId| {
            let mut end = self.body.exprs[e].span.hi;
            while e.is_some() {
                let x = &self.body.exprs[e];
                if matches!(x.kind, ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. }) && !holds(x.span, made) {
                    end = end.max(x.span.hi);
                }
                e = above[e.0 as usize];
            }
            end
        };
        let end = self.uses_of(l).into_iter().map(end_of).max().unwrap_or(made.hi);
        let walked = self.body.exprs.iter().find_map(|x| if let ExprKind::For { pat, iter, .. } = x.kind && holds(self.body.pats[pat].span, made) { Some(self.body.exprs[iter].span.hi) } else { None });
        let from = walked.unwrap_or(made.hi);
        let changes = |o: LocalId| self.body.locals[o].mutable && self.uses_of(o).into_iter().any(|e| (from..end).contains(&self.body.exprs[e].span.lo));
        !plan.locals.iter().any(|o| o.0 != l && changes(o.0))
    }
    fn follow(&self, e: ExprId, now: Ty, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        let was = self.body.exprs[e].ty;
        if was == now {
            return Some(());
        }
        if was == Ty::STR && now == self.string() && !self.is_a_place(e) && self.keeper_of(e, above).is_none() && self.names_the_value_of(above[e.0 as usize], e) {
            plan.exprs.push((e, now));
            return self.follow_up(e, now, above, plan);
        }
        if was == Ty::STR && (now == self.string() || matches!(now.kind(), TyKind::View(t) if t == self.string())) {
            if now == self.string()
                && matches!(self.body.exprs[e].kind, ExprKind::Local(_) | ExprKind::Call { .. })
                && let Some(l) = self.keeper_of(e, above)
            {
                plan.asked.push(e);
                if !plan.keepers.contains(&l) {
                    plan.keepers.push(l);
                }
                return Some(());
            }
            plan.shown.push((e, now));
            return self.goes_nowhere(e, above, &plan.keepers).then_some(());
        }
        plan.exprs.push((e, now));
        self.follow_up(e, now, above, plan)
    }
    fn names_the_value_of(&self, block: ExprId, e: ExprId) -> bool {
        let ExprKind::Block { stmts, .. } = (if block.is_some() { self.body.exprs[block].kind } else { return false }) else { return false };
        self.body.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Let { init, .. } if init == e))
    }
    fn follow_up(&self, e: ExprId, now: Ty, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        let up = above[e.0 as usize].some()?;
        let seen = if let TyKind::View(t) = now.kind() { t } else { now };
        let b = &self.body;
        let to = b.exprs[up].ty;
        let known = |mode: Mode| if self.is_a_place(e) { mode } else { Mode::Move };
        match b.exprs[up].kind {
            ExprKind::Len(_) => Some(()),
            ExprKind::Field(..) if matches!(seen.kind(), TyKind::Adt(..)) => self.holds_no_view(to, 0).then_some(()),
            ExprKind::Field(_, i) if let TyKind::Tuple(ts) = seen.kind() => self.follow(up, *ts.get(i as usize)?, above, plan),
            ExprKind::Coerce(Coercion::VecToSlice, _) if let (TyKind::Adt(d, args), TyKind::Slice(_)) = (now.kind(), to.kind()) && d == self.cx.lang.vec => self.follow(up, Ty::new(TyKind::Slice(args[0])), above, plan),
            ExprKind::Index(x, _) if x == e && let TyKind::Slice(t) = now.kind() => self.follow(up, t, above, plan),
            ExprKind::For { pat, iter, source: IterSource::Slice, mode, .. } if iter == e && mode != Mode::Mut => {
                let item = match now.kind() {
                    TyKind::Slice(t) => t,
                    TyKind::Adt(d, args) if d == self.cx.lang.vec => args[0],
                    _ => return None,
                };
                self.retype_pat(pat, item, mode, plan)
            }
            ExprKind::Interp { parts, .. } => {
                let method = b.interp[parts].iter().find_map(|p| if let InterpPart::Expr { value, method, .. } = p && *value == e { Some(*method) } else { None })?;
                let Callee::Fn { def, args } = method else { return None };
                let (sig, mut new) = (self.cx.p.fns.get(&def)?, args.to_vec());
                self.settle_on(sig.params.first()?.ty, now, args, &mut new)?;
                self.bounds_hold(&sig.generics, args, &new).then_some(())?;
                plan.parts.push((up, e, Callee::Fn { def, args: intern_tys(&new) }));
                Some(())
            }
            ExprKind::For { pat, iter, source: IterSource::Next { .. }, mode, .. } if iter == e && mode != Mode::Mut && let TyKind::Adt(d, args) = now.kind() && self.is_peekable(d) => {
                plan.nexts.push((up, args));
                self.retype_pat(pat, args[0], Mode::Move, plan)
            }
            ExprKind::For { pat, iter, source: IterSource::Generator, mode, .. } if iter == e && mode != Mode::Mut && let TyKind::Opaque(d, args) = now.kind() => {
                self.stays_with_its_list(Seen::Names(pat), e, above, plan).then_some(())?;
                self.retype_pat(pat, self.item_after(d, args)?, Mode::Move, plan)
            }
            ExprKind::PropagateOption(_) => self.follow(up, self.inside_an_option(now)?, above, plan),
            ExprKind::ElseOption { value, block } if value == e => {
                let inner = self.inside_an_option(now)?;
                self.retype_ends(block, inner, plan)?;
                self.follow(up, inner, above, plan)
            }
            ExprKind::Is(_, mode, pat) if mode != Mode::Mut => self.retype_pat(pat, now, known(mode), plan),
            ExprKind::Match { scrut, mode, arms } if scrut == e && mode != Mode::Mut => {
                for a in &b.arms[arms] {
                    self.retype_pat(a.pat, now, known(mode), plan)?;
                }
                Some(())
            }
            ExprKind::Block { stmts, tail } if tail != e => b.stmts[stmts].iter().find_map(|s| match s.kind {
                StmtKind::Let { pat, init, mode, .. } if init == e => Some(self.retype_pat(pat, now, known(mode), plan)),
                StmtKind::Expr(x) if x == e => Some(Some(())),
                _ => None,
            })?,
            ExprKind::Call { callee: Callee::Fn { def, args: given }, .. } if given.is_empty() => {
                let def = self.the_same_for_strings(def)?;
                plan.callees.push((up, Callee::Fn { def, args: given }));
                Some(())
            }
            ExprKind::Call { .. } => {
                let of = self.stage(up, NO, plan)?.ty;
                if !matches!(of.kind(), TyKind::Opaque(..)) {
                    self.stays_with_its_list(Seen::Value(up), up, above, plan).then_some(())?;
                }
                self.follow(up, of, above, plan)
            }
            _ => None,
        }
    }
    fn is_a_place(&self, mut e: ExprId) -> bool {
        while let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) = self.body.exprs[e].kind {
            e = x;
        }
        matches!(self.body.exprs[e].kind, ExprKind::Local(_))
    }
    fn is_peekable(&self, d: DefId) -> bool {
        self.cx.in_std(d) && self.cx.p.defs[d].name.as_str() == "Peekable"
    }
    fn inside_an_option(&self, t: Ty) -> Option<Ty> {
        t.as_adt().filter(|x| x.0 == self.cx.lang.option).map(|x| x.1[0])
    }
    fn the_same_for_strings(&self, d: DefId) -> Option<DefId> {
        let of = |t: Ty| self.cx.inherent.get(&(head_key(t)?, self.cx.p.defs[d].name))?.iter().find(|x| self.cx.p.impls[&x.0].ty == t).map(|x| x.1);
        let list = |t: Ty| of(Ty::new(TyKind::Slice(t)));
        list(Ty::STR).filter(|m| *m == d).and_then(|_| list(self.string()))
    }
    fn stage(&self, e: ExprId, item: Ty, plan: &mut Plan) -> Option<Stage> {
        let x = self.body.exprs[e];
        if let Some(&(_, ty)) = plan.exprs.iter().rfind(|p| p.0 == e) {
            let item = if let TyKind::Opaque(d, args) = ty.kind() { self.item_after(d, args)? } else { NO };
            return Some(Stage { ty, item });
        }
        if let (ExprKind::Local(l), Some((pat, init))) = (x.kind, self.named_chain(e)) {
            let made = self.stage(init, item, plan)?;
            if made.ty != x.ty {
                plan.exprs.push((e, made.ty));
                plan.pats.push((pat, made.ty));
                plan.locals.push((l, made.ty, self.body.locals[l].kind));
                plan.moved.push(e);
            }
            return Some(made);
        }
        let Some((d, given, args)) = self.takes_iterators(x.kind) else { return Some(Stage { ty: x.ty, item }) };
        let sig = self.cx.p.fns.get(&d)?;
        let args = &self.body.args[args];
        let (mut now, mut first) = (given.to_vec(), 0);
        if self.is_a_method_of_iterators(d) && given.len() > 1 {
            let from = self.stage(args[0].value, given[1], plan).filter(|s| s.item != NO)?;
            (now[0], now[1]) = (from.ty, from.item);
            first = 1;
        }
        let walked = now[..2 * first].to_vec();
        let bound_of = |t: Ty| if let TyKind::Param(i, _) = t.kind() { sig.generics.params.get(i as usize).and_then(|g| if let GenericKind::Implicit(b) = g.kind { Some((i as usize, b)) } else { None }) } else { None };
        if plan.grows {
            self.grown_by(d, given).into_iter().for_each(|i| now[i] = self.with_its_text(now[i]));
        }
        for (a, p) in args[first..].iter().zip(&sig.params[first..]) {
            let bound = bound_of(p.ty);
            match bound {
                Some((_, b)) if let TyKind::Fn(f) = b.kind() => self.plan_closure((e, a.value), f, given, &mut now, plan)?,
                Some((i, b)) => {
                    let of = *b.as_adt()?.1.first()?;
                    let other = self.stage(a.value, of.subst(given), plan)?;
                    now[i] = other.ty;
                    self.settle_on(of, other.item, given, &mut now)?;
                }
                None if let Some(&(_, ty)) = plan.exprs.iter().rfind(|p| p.0 == a.value) => self.settle_on(p.ty, ty, given, &mut now)?,
                None if p.ty.subst(given) == p.ty.subst(&now) => {}
                None => self.retype_ends(a.value, p.ty.subst(&now), plan)?,
            }
        }
        for b in &sig.generics.bounds {
            if let (TyKind::Param(i, _), true) = (b.ty.kind(), self.speaks_of_iterators(b))
                && now[i as usize] != given[i as usize]
                && let TyKind::Opaque(d, args) = now[i as usize].kind()
                && let Some(t) = b.trait_.args.first()
            {
                self.settle_on(*t, self.item_after(d, args)?, given, &mut now)?;
            }
        }
        if now[..] == given[..] {
            return Some(Stage { ty: x.ty, item: self.item_after(d, given).unwrap_or(item) });
        }
        (now[..2 * first] == walked[..] && self.bounds_hold(&sig.generics, given, &now)).then_some(())?;
        args[first..].iter().zip(&sig.params[first..]).all(|(a, p)| self.is_given_as_told(a.value, p.ty, bound_of(p.ty).map(|b| b.1), (given, &now), plan)).then_some(())?;
        let now = intern_tys(&now);
        let ty = match x.ty.kind() {
            TyKind::Opaque(o, told) if o == d => Ty::new(TyKind::Opaque(d, intern_tys(&[now, &told[given.len()..]].concat()))),
            _ => sig.ret.subst(now),
        };
        let callee = match x.kind {
            ExprKind::Call { callee: Callee::Fn { def, .. }, .. } => Callee::Fn { def, args: now },
            _ => Callee::Trait { method: d, self_ty: now[0], args: now },
        };
        plan.callees.push((e, callee));
        plan.exprs.push((e, ty));
        Some(Stage { ty, item: self.item_after(d, now).unwrap_or(NO) })
    }
    fn bounds_hold(&self, g: &Generics, given: Tys, now: &[Ty]) -> bool {
        let holds = |b: &Bound| b.ty.subst(now) == b.ty.subst(given) || resolve::holds(&self.cx.p, &[], b.ty.subst(now), b.trait_);
        g.bounds.iter().all(|b| self.speaks_of_iterators(b) || holds(b))
    }
    fn speaks_of_iterators(&self, b: &Bound) -> bool {
        self.cx.p.lang.items.get(&sym::ITER) == Some(&b.trait_.def)
    }
    fn item_after(&self, d: DefId, args: Tys) -> Option<Ty> {
        self.cx.p.opaque.get(&d).map(|o| o.item.subst(args))
    }
    fn settle_on(&self, declared: Ty, found: Ty, given: Tys, now: &mut [Ty]) -> Option<()> {
        if declared.subst(now) == found {
            return Some(());
        }
        let own = |i: u32| now[i as usize] == given[i as usize];
        match (declared.kind(), found.kind()) {
            (TyKind::Param(i, _), _) if own(i) => now[i as usize] = found,
            (TyKind::Slice(x), TyKind::Slice(y)) | (TyKind::View(x), TyKind::View(y)) => self.settle_on(x, y, given, now)?,
            (TyKind::Tuple(xs), TyKind::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.settle_on(*x, *y, given, now)?;
                }
            }
            (TyKind::Adt(d, xs), TyKind::Adt(f, ys)) if d == f => {
                for (x, y) in xs.iter().zip(ys) {
                    self.settle_on(*x, *y, given, now)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
    fn plan_closure(&self, (call, e): (ExprId, ExprId), f: &FnTy, given: Tys, now: &mut [Ty], plan: &mut Plan) -> Option<()> {
        let of = |t: Ty, args: &[Ty]| t.subst(args);
        let takes_others = f.params.iter().any(|p| of(p.1, given) != of(p.1, now));
        let Some(c) = self.closure_in(e) else {
            return (!takes_others && of(f.ret, given) == of(f.ret, now)).then_some(());
        };
        let closure = &self.body.closures[c];
        for (i, (p, (_, t))) in closure.params.iter().zip(f.params).enumerate() {
            let t = of(*t, now);
            if t == self.body.locals[p.local].ty {
                continue;
            }
            let is_taken = p.mode == Mode::Read && self.asks_each_item(call).is_some() && self.puts_away(p);
            let (mode, kind) = if is_taken { (Mode::Move, LocalKind::Param(Mode::Move)) } else { (p.mode, self.body.locals[p.local].kind) };
            if is_taken {
                plan.taken.push((call, c, i));
            }
            plan.locals.push((p.local, t, kind));
            if p.pat.is_some() {
                self.retype_pat(p.pat, t, mode, plan)?;
            }
        }
        let returned = of(f.ret, now);
        if returned != closure.ret {
            let makes = (plan.makes, plan.owned.len());
            self.retype_results(closure.body, returned, plan)?;
            plan.sources += (makes != (plan.makes, plan.owned.len())) as usize;
            plan.rets.push((c, returned));
            return Some(());
        }
        if let Some(inner) = self.inner_iterator(e) {
            let made = self.retype_iterator(inner, plan)?;
            if made != closure.ret {
                self.returns_in(closure.body).is_empty().then_some(())?;
                self.settle_on(f.ret, made, given, now)?;
                plan.rets.push((c, made));
            }
            return Some(());
        }
        if plan.sources < plan.most_sources && self.makes_a_text(e) {
            let owned = self.with_its_text(closure.ret);
            let (before, makes, mut trial) = (plan.lengths(), plan.makes, now.to_vec());
            if self.settle_on(f.ret, owned, given, &mut trial).is_some() && self.retype_results(closure.body, owned, plan).is_some() && plan.makes > makes {
                plan.rets.push((c, owned));
                plan.sources += 1;
                now.copy_from_slice(&trial);
            } else {
                plan.cut_to(before);
                plan.makes = makes;
            }
        }
        Some(())
    }
    fn provides_an_alloc(&self, stmts: List<Stmt>) -> bool {
        self.body.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { service, .. } if matches!(service.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc)))
    }
    fn leave_an_alloc(&self, literals: &[ExprId], body: ExprId) -> bool {
        let holds = |outer: Span, inner: Span| outer.lo <= inner.lo && inner.hi <= outer.hi;
        let whole = self.body.exprs[body].span;
        !literals.is_empty() && self.body.exprs.iter().any(|x| matches!(x.kind, ExprKind::Block { stmts, .. } if holds(whole, x.span) && literals.iter().any(|e| holds(x.span, self.body.exprs[*e].span)) && self.provides_an_alloc(stmts)))
    }
    fn returns_in(&self, body: ExprId) -> Vec<ExprId> {
        let (mut open, mut out) = (vec![body], vec![]);
        while let Some(e) = open.pop() {
            match self.body.exprs[e].kind {
                ExprKind::Closure(_) => continue,
                ExprKind::Return(x) => out.push(x),
                _ => {}
            }
            dream_thir::order::children(&self.body, e, &mut |x| open.push(x));
        }
        out
    }
    fn retype_results(&self, body: ExprId, ty: Ty, plan: &mut Plan) -> Option<()> {
        let around = plan.ends_of;
        plan.ends_of = self.body.closures.iter_enumerated().find(|c| c.1.body == body).map(|c| c.0);
        let known = plan.literals.len();
        let done = self.returns_in(body).into_iter().all(|e| e.is_some() && self.retype_ends(e, ty, plan).is_some()) && !self.leave_an_alloc(&plan.literals[known..], body) && self.retype_ends(body, ty, plan).is_some();
        plan.ends_of = around;
        done.then_some(())
    }
    fn is_given_as_told(&self, e: ExprId, declared: Ty, bound: Option<Ty>, (given, now): (Tys, &[Ty]), plan: &Plan) -> bool {
        let becomes = |e: ExprId| plan.exprs.iter().rfind(|p| p.0 == e).map_or(self.body.exprs[e].ty, |p| p.1);
        let f = match bound.map(|b| (b, b.kind())) {
            None => return becomes(e) == declared.subst(now),
            Some((_, TyKind::Fn(f))) => f,
            Some((t, _)) => {
                let Some(item) = t.as_adt().and_then(|t| t.1.first().copied()) else { return false };
                let gives = match becomes(e).kind() {
                    _ if becomes(e) == self.body.exprs[e].ty => Some(item.subst(given)),
                    TyKind::Opaque(d, args) => self.item_after(d, args),
                    _ => None,
                };
                return gives == Some(item.subst(now));
            }
        };
        let Some(c) = self.closure_in(e) else {
            return f.ret.subst(given) == f.ret.subst(now) && f.params.iter().all(|p| p.1.subst(given) == p.1.subst(now));
        };
        let closure = &self.body.closures[c];
        let of = |l: LocalId| plan.locals.iter().rfind(|p| p.0 == l).map_or(self.body.locals[l].ty, |p| p.1);
        let ret = plan.rets.iter().rfind(|r| r.0 == c).map_or(closure.ret, |r| r.1);
        ret == f.ret.subst(now) && closure.params.iter().zip(f.params).all(|(p, (_, t))| of(p.local) == t.subst(now))
    }
    fn retype_iterator(&self, e: ExprId, plan: &mut Plan) -> Option<Ty> {
        let ExprKind::Block { tail, .. } = self.body.exprs[e].kind else { return Some(self.stage(e, NO, plan)?.ty) };
        let ty = self.retype_iterator(tail.some()?, plan)?;
        plan.exprs.push((e, ty));
        Some(ty)
    }
    pub(super) fn retype_pat(&self, pat: PatId, ty: Ty, mode: Mode, plan: &mut Plan) -> Option<()> {
        let p = &self.body.pats[pat];
        if p.ty == ty {
            return Some(());
        }
        let (seen, mode) = if let (TyKind::View(t), PatKind::Tuple(_)) = (ty.kind(), p.kind) { (t, Mode::Read) } else { (ty, mode) };
        match (p.kind, seen.kind()) {
            (PatKind::Wild | PatKind::Lit(_), _) => {}
            (PatKind::Or(l), _) => {
                for p in &self.body.pat_lists[l] {
                    self.retype_pat(*p, ty, mode, plan)?;
                }
            }
            (PatKind::Bind { local, sub }, _) if sub.is_none() => {
                let kind = match self.body.locals[local].kind {
                    _ if mode == Mode::Read && !resolve::is_copy(&self.cx.p, ty) => LocalKind::Borrow,
                    LocalKind::Borrow if mode == Mode::Move => LocalKind::Var,
                    kind => kind,
                };
                plan.locals.push((local, ty, kind));
            }
            (PatKind::Tuple(l), TyKind::Tuple(ts)) => {
                for (p, t) in self.body.pat_lists[l].iter().zip(ts) {
                    self.retype_pat(*p, *t, mode, plan)?;
                }
            }
            (PatKind::Variant { fields, .. }, TyKind::Adt(d, of)) if d == self.cx.lang.option => {
                for (_, p) in &self.body.field_pats[fields] {
                    self.retype_pat(*p, of[0], mode, plan)?;
                }
            }
            _ => return None,
        }
        plan.pats.push((pat, ty));
        Some(())
    }
    pub(super) fn retype_ends(&self, e: ExprId, ty: Ty, plan: &mut Plan) -> Option<()> {
        let x = &self.body.exprs[e];
        if x.ty == ty {
            return Some(());
        }
        match x.kind {
            _ if x.ty == Ty::NEVER => return Some(()),
            ExprKind::Interp { scratch: false, .. } if x.ty == Ty::STR && ty == self.string() => plan.makes += 1,
            ExprKind::Str(_) if ty == self.string() => plan.literals.push(e),
            ExprKind::Coerce(Coercion::StringToStr, of) if ty == self.string() && self.shows_what_is_made(x) => {
                plan.owned.push((e, of));
                plan.makes += 1;
            }
            ExprKind::Coerce(Coercion::StringToStr, of) if ty == self.string() && self.ends_with_its_closure(of, plan.ends_of) => {
                plan.owned.push((e, of));
                plan.moved.push(of);
                plan.makes += 1;
            }
            ExprKind::Local(l) if plan.locals.iter().any(|p| p.0 == l && p.1 == ty) && (self.is_given_to_a_closure(l) || self.is_of_the_closure(l, plan.ends_of)) => plan.moved.push(e),
            ExprKind::Local(l) if ty == self.string() && self.is_of_the_closure(l, plan.ends_of) => {
                let (pat, init, mode) = self.let_of(l)?;
                let makes = plan.makes;
                self.retype_ends(init, ty, plan)?;
                (plan.makes > makes).then_some(())?;
                self.retype_pat(pat, ty, mode, plan)?;
                plan.moved.push(e);
            }
            ExprKind::Coerce(Coercion::NeverToAny, _) => {}
            ExprKind::Coerce(Coercion::ArrayToSlice, list) if let (TyKind::Slice(t), TyKind::Array(_, n)) = (ty.kind(), self.body.exprs[list].ty.kind()) => self.retype_ends(list, Ty::new(TyKind::Array(t, n)), plan)?,
            ExprKind::Array(l) if let TyKind::Array(t, _) = ty.kind() => {
                for x in &self.body.expr_lists[l] {
                    self.retype_ends(*x, t, plan)?;
                }
            }
            ExprKind::Block { stmts, tail } if tail.is_some() => {
                let known = plan.literals.len();
                self.retype_ends(tail, ty, plan)?;
                (plan.literals.len() == known || !self.provides_an_alloc(stmts)).then_some(())?;
            }
            ExprKind::If { then, els, .. } if els.is_some() => {
                self.retype_ends(then, ty, plan)?;
                self.retype_ends(els, ty, plan)?;
            }
            ExprKind::Match { arms, .. } => {
                for a in &self.body.arms[arms] {
                    self.retype_ends(a.body, ty, plan)?;
                }
            }
            ExprKind::Tuple(l) if let TyKind::Tuple(ts) = ty.kind() => {
                for (x, t) in self.body.expr_lists[l].iter().zip(ts) {
                    self.retype_ends(*x, *t, plan)?;
                }
            }
            ExprKind::Adt { fields, base, .. } if base.is_none() && matches!(ty.kind(), TyKind::Adt(d, _) if d == self.cx.lang.option) => {
                for f in &self.body.field_inits[fields] {
                    self.retype_ends(f.value, ty.as_adt()?.1[0], plan)?;
                }
            }
            _ => return None,
        }
        plan.exprs.push((e, ty));
        Some(())
    }

    fn ends_with_its_closure(&self, e: ExprId, closure: Option<ClosureId>) -> bool {
        matches!(self.body.exprs[e].kind, ExprKind::Local(l) if self.body.locals[l].ty == self.string() && self.is_of_the_closure(l, closure))
    }
    fn is_of_the_closure(&self, l: LocalId, closure: Option<ClosureId>) -> bool {
        let Some(c) = closure else { return false };
        let (x, whole) = (&self.body.locals[l], self.body.exprs[self.body.closures[c].body].span);
        let is_captured = || self.body.closures.iter().any(|c| c.captures.iter().any(|x| x.local == l));
        x.kind == LocalKind::Var && whole.lo <= x.span.lo && x.span.hi <= whole.hi && !is_captured()
    }
    pub(super) fn let_of(&self, l: LocalId) -> Option<(PatId, ExprId, Mode)> {
        let binds = |p: PatId| matches!(self.body.pats[p].kind, PatKind::Bind { local, sub } if local == l && sub.is_none());
        self.body.stmts.raw.iter().find_map(|s| match s.kind {
            StmtKind::Let { pat, init, els, mode } if init.is_some() && els.is_none() && binds(pat) => Some((pat, init, mode)),
            _ => None,
        })
    }
    fn is_given_to_a_closure(&self, l: LocalId) -> bool {
        self.body.closures.iter().any(|c| c.params.iter().any(|p| p.local == l && p.mode == Mode::Move))
    }
    pub(super) fn uses_of(&self, l: LocalId) -> Vec<ExprId> {
        self.body.exprs.iter_enumerated().filter(|(_, x)| matches!(x.kind, ExprKind::Local(m) if m == l)).map(|x| x.0).collect()
    }
    pub(super) fn goes_nowhere(&self, shown: ExprId, above: &[ExprId], keepers: &[LocalId]) -> bool {
        let (b, mut e) = (&self.body, shown);
        loop {
            if e != shown && self.holds_no_view(b.exprs[e].ty, 0) {
                return true;
            }
            let up = above[e.0 as usize];
            if up.is_none() {
                return false;
            }
            match b.exprs[up].kind {
                ExprKind::Interp { .. } | ExprKind::Len(_) => return true,
                ExprKind::Binary(..) => return true,
                ExprKind::Index(x, _) if x == e => {}
                ExprKind::Slice { base, .. } if base == e => {}
                ExprKind::Coerce(c, _) if !matches!(c, Coercion::Closure | Coercion::Boxed | Coercion::ToMut) => {}
                ExprKind::Match { scrut, arms, .. } if scrut == e => return b.arms[arms].iter().all(|a| self.names_go_nowhere(a.pat, shown, above, keepers)),
                ExprKind::Is(_, _, pat) => return self.names_go_nowhere(pat, shown, above, keepers),
                ExprKind::Field(x, _) if x == e => {}
                ExprKind::For { iter, pat, mode, .. } if iter == e => return mode != Mode::Mut && matches!(b.exprs[shown].kind, ExprKind::Local(_)) && self.names_go_nowhere(pat, shown, above, keepers),
                ExprKind::Block { stmts, .. } => {
                    let named = b.stmts[stmts].iter().find_map(|s| match s.kind {
                        StmtKind::Let { pat, init, els, mode } if init == e => Some((pat, els.is_none() && mode != Mode::Mut)),
                        _ => None,
                    });
                    return named.is_some_and(|(pat, is_plain)| is_plain && self.names_go_nowhere(pat, shown, above, keepers));
                }
                ExprKind::Tuple(_) if matches!(b.exprs[shown].kind, ExprKind::Local(_)) => {}
                ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. } | Callee::Service { .. }, args, .. } => {
                    let stays_out = |a: &Arg| a.mode != Mode::Mut && (a.value == e || matches!(b.exprs[a.value].ty.kind(), TyKind::Str)) || self.holds_no_view(b.exprs[a.value].ty, 0) || self.keeps_nothing(a.value);
                    if !b.args[args].iter().all(stays_out) {
                        return false;
                    }
                }
                _ => return false,
            }
            e = up;
        }
    }
    fn keeps_nothing(&self, e: ExprId) -> bool {
        self.closure_in(e).is_some_and(|c| self.body.closures[c].captures.iter().all(|x| self.holds_no_view(self.body.locals[x.local].ty, 0) || !self.body.locals[x.local].may_change()))
    }
    pub(super) fn names_go_nowhere(&self, pat: PatId, shown: ExprId, above: &[ExprId], keepers: &[LocalId]) -> bool {
        let all = |l: List<PatId>| self.body.pat_lists[l].iter().all(|p| self.names_go_nowhere(*p, shown, above, keepers));
        match self.body.pats[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Or(l) | PatKind::Tuple(l) => all(l),
            PatKind::Variant { fields, .. } => self.body.field_pats[fields].iter().all(|p| self.names_go_nowhere(p.1, shown, above, keepers)),
            PatKind::Bind { local, sub } => {
                let x = &self.body.locals[local];
                let stays = matches!(self.body.exprs[shown].kind, ExprKind::Local(l) if !self.body.locals[l].mutable || keepers.contains(&l)) && sub.is_none() && !x.mutable;
                let captured = || self.body.closures.iter().any(|c| c.captures.iter().any(|x| x.local == local));
                self.holds_no_view(x.ty, 0) || stays && !captured() && self.uses_of(local).into_iter().all(|e| self.goes_nowhere(e, above, keepers))
            }
            _ => false,
        }
    }
    pub(super) fn holds_no_view(&self, t: Ty, depth: u32) -> bool {
        let inner = |t: Ty| self.holds_no_view(t, depth + 1);
        match t.kind() {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never => true,
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().all(|t| inner(*t)),
            TyKind::Array(t, _) => inner(t),
            TyKind::Adt(d, args) if depth < MOST_NESTED => {
                let is_known = [self.cx.lang.string, self.cx.lang.vec, self.cx.lang.option].contains(&d);
                if is_known { args.iter().all(|t| inner(*t)) } else { self.cx.p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| inner(f.ty.subst(args)))) }
            }
            _ => false,
        }
    }

    fn lend_allocs(&self, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        let alloc = |ts: &[Ty]| ts.iter().copied().find(|t| matches!(t.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc));
        let known = plan.rets.iter().find_map(|r| alloc(&self.body.closures[r.0].needs));
        for e in plan.literals.iter().copied() {
            let mut up = above[e.0 as usize];
            while up.is_some() {
                if let ExprKind::Closure(c) = self.body.exprs[up].kind {
                    let closure = &self.body.closures[c];
                    if closure.given.iter().any(|g| alloc(&[g.0]).is_some()) {
                        break;
                    }
                    if alloc(&closure.needs).is_none() {
                        plan.allocs.push((c, known?));
                    }
                }
                up = above[up.0 as usize];
            }
        }
        Some(())
    }
    fn change_to(&mut self, plan: Plan, above: &mut Vec<ExprId>) {
        for (c, alloc) in plan.allocs {
            let needs = &mut self.body.closures[c].needs;
            if !needs.contains(&alloc) {
                needs.push(alloc);
            }
        }
        for (e, ty) in plan.exprs {
            self.body.exprs[e].ty = ty;
        }
        for (e, to) in plan.callees {
            if let ExprKind::Call { callee, .. } = &mut self.body.exprs[e].kind {
                *callee = to;
            }
        }
        for e in plan.literals {
            let ExprKind::Str(s) = self.body.exprs[e].kind else { continue };
            let parts = if s.as_str().is_empty() { vec![] } else { vec![InterpPart::Lit(s)] };
            self.body.exprs[e].kind = ExprKind::Interp { parts: self.body.interp.extend(parts), scratch: false };
        }
        for (e, x) in plan.owned {
            self.body.exprs[e].kind = self.body.exprs[x].kind;
            let mut below = vec![];
            dream_thir::order::children(&self.body, e, &mut |x| below.push(x));
            below.into_iter().for_each(|x| above[x.0 as usize] = e);
        }
        plan.rets.into_iter().for_each(|(c, ret)| self.body.closures[c].ret = ret);
        plan.pats.into_iter().for_each(|(p, ty)| self.body.pats[p].ty = ty);
        for (e, now) in plan.nexts {
            if let ExprKind::For { source: IterSource::Next { args, .. }, .. } = &mut self.body.exprs[e].kind {
                *args = now;
            }
        }
        for (e, x, now) in plan.parts {
            let ExprKind::Interp { parts, .. } = self.body.exprs[e].kind else { continue };
            for p in self.body.interp.get_mut(parts) {
                if let InterpPart::Expr { value, method, .. } = p
                    && *value == x
                {
                    *method = now;
                }
            }
        }
        for (l, ty, kind) in plan.locals {
            (self.body.locals[l].ty, self.body.locals[l].kind) = (ty, kind);
        }
        let is_moved_around = !plan.kept.is_empty() || !plan.taken.is_empty() || !plan.moved_last.is_empty();
        self.take_what_is_asked(&plan.taken);
        let views = self.give_views(&plan.views);
        for (e, ty) in plan.shown {
            match (self.body.exprs[e].kind, ty == self.string()) {
                (ExprKind::Local(l), true) if let Some(v) = views.iter().find(|v| v.0 == l) => self.body.exprs[e].kind = ExprKind::Local(v.1),
                _ => self.show_as_text(e, ty, above),
            }
        }
        if !plan.kept.is_empty() || !plan.taken.is_empty() {
            self.give_owners(plan.kept, &views);
        }
        if is_moved_around {
            self.move_last(plan.moved_last);
            *above = self.what_is_above();
        }
    }
    fn show_as_text(&mut self, e: ExprId, owner: Ty, above: &mut Vec<ExprId>) {
        let x = self.body.exprs[e];
        let owned = self.body.exprs.push(Expr { ty: owner, ..x });
        self.body.exprs[e] = Expr { ty: Ty::STR, kind: ExprKind::Coerce(Coercion::StringToStr, owned), ..x };
        above.push(e);
        let mut below = vec![];
        dream_thir::order::children(&self.body, owned, &mut |x| below.push(x));
        below.into_iter().for_each(|x| above[x.0 as usize] = owned);
    }
}
