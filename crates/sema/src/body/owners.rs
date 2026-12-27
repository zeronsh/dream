use super::texts::{Above, Plan, is_kept_text};
use super::*;
use dream_base::List;

#[derive(Clone, Copy)]
pub(super) struct Kept {
    pub leaf: ExprId,
    by: LocalId,
    slot: usize,
    of: LocalId,
    is_handed_on: bool,
}

fn holds(outer: Span, inner: Span) -> bool {
    outer.lo <= inner.lo && inner.hi <= outer.hi
}
fn is_a_loop(x: &Expr) -> bool {
    matches!(x.kind, ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. })
}

impl Fcx<'_> {
    pub(super) fn may_become_an_owner(&self) -> Vec<LocalId> {
        let b = &self.body;
        let mut out = vec![];
        for x in b.exprs.iter() {
            if let ExprKind::Assign { place, .. } = x.kind
                && let ExprKind::Local(l) = b.exprs[place].kind
                && b.locals[l].mutable
                && b.locals[l].kind == LocalKind::Var
                && b.locals[l].ty.any(&mut |t| t == Ty::STR || matches!(t.kind(), TyKind::Adt(..)))
                && !self.holds_no_view(b.locals[l].ty, 0)
                && !out.contains(&l)
            {
                out.push(l);
            }
        }
        out
    }
    pub(super) fn asks_each_item(&self, call: ExprId) -> Option<bool> {
        let ExprKind::Call { callee: Callee::Fn { def: d, .. } | Callee::Trait { method: d, .. }, .. } = self.body.exprs[call].kind else { return None };
        match self.cx.p.defs[d].name.as_str() {
            _ if !self.is_a_method_of_iterators(d) => None,
            "any" => Some(true),
            "all" => Some(false),
            _ => None,
        }
    }
    fn method_of_iterators(&self, name: &str) -> Option<DefId> {
        let of = self.cx.p.lang.items.get(&sym::ITER)?;
        self.cx.p.fns.keys().copied().find(|d| self.cx.p.defs[*d].parent == *of && self.cx.p.defs[*d].name.as_str() == name)
    }
    pub(super) fn puts_away(&self, p: &ClosureParam) -> bool {
        let above = self.what_is_above();
        let mut names = vec![p.local];
        if p.pat.is_some() {
            self.names_in(p.pat, &mut names);
        }
        names.into_iter().any(|l| self.uses_of(l).into_iter().any(|e| self.keeper_of(e, &above).is_some()))
    }
    pub(super) fn take_what_is_asked(&mut self, taken: &[(ExprId, ClosureId, usize)]) {
        for &(e, c, i) in taken {
            let x = self.body.exprs[e];
            let ExprKind::Call { callee, args, fails, jumps } = x.kind else { continue };
            let (Some(wanted), Some(map), Some(contains)) = (self.asks_each_item(e), self.method_of_iterators("map"), self.method_of_iterators("contains")) else { continue };
            let (Callee::Fn { args: given, .. } | Callee::Trait { args: given, .. }) = callee else { continue };
            let to = |def: DefId, args: Tys| if let Callee::Trait { .. } = callee { Callee::Trait { method: def, self_ty: args[0], args } } else { Callee::Fn { def, args } };
            self.body.closures[c].params[i].mode = Mode::Move;
            let mut asked = given.to_vec();
            asked.insert(2, Ty::BOOL);
            let asked = intern_tys(&asked);
            let answers = Ty::new(TyKind::Opaque(map, asked));
            let inner = self.put(ExprKind::Call { callee: to(map, asked), args, fails, jumps }, answers, x.span);
            let yes = self.put(ExprKind::Bool(wanted), Ty::BOOL, x.span);
            let args = self.body.args.extend(vec![Arg { mode: Mode::Move, value: inner }, Arg { mode: Mode::Read, value: yes }]);
            let found = ExprKind::Call { callee: to(contains, intern_tys(&[answers, Ty::BOOL])), args, fails, jumps };
            self.body.exprs[e].kind = if wanted { found } else { ExprKind::Unary(UnOp::Not, Overflow::Trap, self.put(found, Ty::BOOL, x.span)) };
        }
    }
    pub(super) fn keeper_of(&self, e: ExprId, above: &Above) -> Option<LocalId> {
        let b = &self.body;
        let mut e = e;
        loop {
            let up = above[e.0 as usize].some()?;
            match b.exprs[up].kind {
                ExprKind::Assign { place, value } if value == e => {
                    let ExprKind::Local(l) = b.exprs[place].kind else { return None };
                    return Some(l);
                }
                ExprKind::Block { stmts, .. } if let Some(l) = self.variable_from(stmts, e) => return Some(l),
                ExprKind::Block { tail, .. } if tail == e => {}
                ExprKind::If { cond, .. } if cond != e => {}
                ExprKind::Match { scrut, arms, .. } if scrut != e && b.arms[arms].iter().any(|a| a.body == e) => {}
                ExprKind::Tuple(_) => {}
                ExprKind::Adt { base, .. } if base.is_none() => {}
                _ => return None,
            }
            e = up;
        }
    }
    fn variable_from(&self, stmts: List<Stmt>, e: ExprId) -> Option<LocalId> {
        self.body.stmts[stmts].iter().find_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if init == e => match self.body.pats[pat].kind {
                PatKind::Bind { local, sub } if sub.is_none() && self.body.locals[local].mutable => Some(local),
                _ => None,
            },
            _ => None,
        })
    }
    fn where_let(&self, l: LocalId) -> Option<(ExprId, usize, ExprId)> {
        let b = &self.body;
        b.exprs.iter_enumerated().find_map(|(e, x)| {
            let ExprKind::Block { stmts, .. } = x.kind else { return None };
            b.stmts[stmts].iter().enumerate().find_map(|(i, s)| match s.kind {
                StmtKind::Let { pat, init, els, .. } if els.is_none() && init.is_some() && matches!(b.pats[pat].kind, PatKind::Bind { local, sub } if local == l && sub.is_none()) => Some((e, i, init)),
                _ => None,
            })
        })
    }
    fn set_by(&self, e: ExprId, above: &Above) -> Option<(ExprId, ExprId)> {
        let up = above[e.0 as usize].some()?;
        if let ExprKind::Assign { place, value } = self.body.exprs[up].kind && place == e { Some((up, value)) } else { None }
    }
    fn values_of(&self, l: LocalId, above: &Above) -> Vec<ExprId> {
        let set = |e: ExprId| self.set_by(e, above).map(|x| x.1);
        self.where_let(l).map(|x| x.2).into_iter().chain(self.uses_of(l).into_iter().filter_map(set)).collect()
    }
    fn changes_of(&self, l: LocalId, above: &Above, plan: &Plan) -> Vec<ExprId> {
        let is_set = |e: &ExprId| self.set_by(*e, above).is_some();
        self.uses_of(l).into_iter().filter(|e| is_set(e) || plan.kept.iter().any(|k| k.leaf == *e)).collect()
    }
    pub(super) fn plan_owner(&self, l: LocalId, above: &Above, plan: &mut Plan) -> Option<()> {
        let x = &self.body.locals[l];
        let is_moved = |c: &Closure| c.captures.iter().any(|q| q.local == l && (q.mode == Mode::Move || c.moves));
        if !x.mutable || x.kind != LocalKind::Var || self.where_let(l).is_none() || self.body.closures.iter().any(is_moved) {
            return None;
        }
        for v in self.values_of(l, above) {
            self.plan_leaves(v, l, &mut 0, above, plan)?;
        }
        Some(())
    }
    fn plan_leaves(&self, e: ExprId, by: LocalId, slot: &mut usize, above: &Above, plan: &mut Plan) -> Option<()> {
        let b = &self.body;
        let x = &b.exprs[e];
        match x.kind {
            ExprKind::Block { tail, .. } if tail.is_some() => self.plan_leaves(tail, by, slot, above, plan)?,
            ExprKind::If { then, els, .. } if els.is_some() => {
                let from = *slot;
                self.plan_leaves(then, by, slot, above, plan)?;
                let to = std::mem::replace(slot, from);
                self.plan_leaves(els, by, slot, above, plan)?;
                *slot = to.max(*slot);
            }
            ExprKind::Match { arms, .. } => {
                let (from, mut to) = (*slot, *slot);
                for a in &b.arms[arms] {
                    *slot = from;
                    self.plan_leaves(a.body, by, slot, above, plan)?;
                    to = to.max(*slot);
                }
                *slot = to;
            }
            ExprKind::Tuple(l) => {
                for x in &b.expr_lists[l] {
                    self.plan_leaves(*x, by, slot, above, plan)?;
                }
            }
            ExprKind::Adt { fields, base, .. } if base.is_none() => {
                for f in &b.field_inits[fields] {
                    self.plan_leaves(f.value, by, slot, above, plan)?;
                }
            }
            _ if x.ty == Ty::STR => {
                if let Some((of, is_handed_on)) = self.is_owned_from_here(e, by, above, plan) {
                    plan.kept.push(Kept { leaf: e, by, slot: *slot, of, is_handed_on });
                }
                *slot += 1;
            }
            _ => {}
        }
        Some(())
    }
    fn is_owned_from_here(&self, e: ExprId, by: LocalId, above: &Above, plan: &mut Plan) -> Option<(LocalId, bool)> {
        let b = &self.body;
        let owned = self.string();
        let ExprKind::Local(l) = b.exprs[e].kind else {
            if matches!(b.exprs[e].kind, ExprKind::Call { .. }) && plan.exprs.iter().rfind(|p| p.0 == e).is_some_and(|p| p.1 == owned) {
                return Some((LocalId::NONE, false));
            }
            let is_made = is_kept_text(&b.exprs[e]) || self.shows_what_is_made(&b.exprs[e]);
            if is_made {
                self.retype_ends(e, owned, plan)?;
                plan.makes += 1;
            }
            return is_made.then_some((LocalId::NONE, false));
        };
        if let Some(p) = plan.locals.iter().find(|p| p.0 == l && p.1 == owned) {
            if !matches!(p.2, LocalKind::Var | LocalKind::Param(Mode::Move)) {
                return None;
            }
            plan.exprs.push((e, owned));
            return Some((l, false));
        }
        if l == by {
            return None;
        }
        if b.locals[l].mutable {
            if b.locals[l].ty != Ty::STR || self.where_let(l).is_none() || !self.is_set_anew(l, e, above) {
                return None;
            }
            if !plan.keepers.contains(&l) {
                plan.keepers.push(l);
            }
            return Some((l, true));
        }
        let (block, at, init) = self.where_let(l)?;
        let ExprKind::Block { stmts, .. } = b.exprs[block].kind else { return None };
        let StmtKind::Let { pat, mode, .. } = b.stmts[stmts][at].kind else { return None };
        let (before, makes) = (plan.lengths(), plan.makes);
        let made = plan.owned.len();
        if self.retype_ends(init, owned, plan).is_none() || plan.makes == makes && plan.owned.len() == made || self.retype_pat(pat, owned, mode, plan).is_none() {
            plan.cut_to(before);
            plan.makes = makes;
            return None;
        }
        plan.makes += 1;
        plan.exprs.push((e, owned));
        Some((l, false))
    }
    fn is_set_anew(&self, l: LocalId, e: ExprId, above: &Above) -> bool {
        let b = &self.body;
        let up = above[e.0 as usize];
        if up.is_none() || !matches!(b.exprs[up].kind, ExprKind::Assign { value, .. } if value == e) || above[up.0 as usize].is_none() {
            return false;
        }
        let ExprKind::Block { stmts, tail } = b.exprs[above[up.0 as usize]].kind else { return false };
        let is_named = |span: Span| self.uses_of(l).iter().any(|u| holds(span, b.exprs[*u].span));
        let mut after = b.stmts[stmts].iter().skip_while(|s| !matches!(s.kind, StmtKind::Expr(x) if x == up)).skip(1);
        let next = after.find(|s| is_named(s.span)).map(|s| if let StmtKind::Expr(x) = s.kind { x } else { ExprId::NONE });
        let next = next.or_else(|| tail.some().filter(|t| *t != up && is_named(b.exprs[*t].span)));
        let is_captured = b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l) && holds(b.exprs[c.body].span, b.exprs[e].span));
        let sets = |x: ExprId| matches!(b.exprs[x].kind, ExprKind::Assign { place, value } if matches!(b.exprs[place].kind, ExprKind::Local(m) if m == l) && !is_named(b.exprs[value].span));
        !is_captured && next.is_some_and(|x| x.is_some() && sets(x))
    }

    fn way_up(&self, mut e: ExprId, above: &Above) -> Vec<ExprId> {
        let mut out = vec![];
        while e.is_some() {
            out.push(e);
            e = above[e.0 as usize];
        }
        out
    }
    fn exclude_each_other(&self, x: ExprId, y: ExprId, above: &Above) -> bool {
        let (xs, ys) = (self.way_up(x, above), self.way_up(y, above));
        let (mut i, mut k) = (xs.len(), ys.len());
        while i > 0 && k > 0 && xs[i - 1] == ys[k - 1] {
            (i, k) = (i - 1, k - 1);
        }
        if i == xs.len() || i == 0 || k == 0 {
            return false;
        }
        match self.body.exprs[xs[i]].kind {
            ExprKind::If { cond, .. } => xs[i - 1] != cond && ys[k - 1] != cond,
            ExprKind::Match { scrut, .. } => xs[i - 1] != scrut && ys[k - 1] != scrut && !self.is_asked_by_an_arm(xs[i], xs[i - 1]) && !self.is_asked_by_an_arm(xs[i], ys[k - 1]),
            _ => false,
        }
    }
    fn is_asked_by_an_arm(&self, m: ExprId, e: ExprId) -> bool {
        matches!(self.body.exprs[m].kind, ExprKind::Match { arms, .. } if !self.body.arms[arms].iter().any(|a| a.body == e))
    }
    fn share_a_loop(&self, x: Span, y: Span, but_not: Span) -> bool {
        self.body.exprs.iter().any(|l| is_a_loop(l) && holds(l.span, x) && holds(l.span, y) && !holds(l.span, but_not))
    }
    fn names_from(&self, l: LocalId) -> Vec<LocalId> {
        let b = &self.body;
        let mut out = vec![l];
        let mut k = 0;
        while k < out.len() {
            let uses: Vec<Span> = self.uses_of(out[k]).iter().map(|e| b.exprs[*e].span).collect();
            k += 1;
            let mut found = vec![];
            let mut see = |from: ExprId, pat: PatId| {
                if from.is_some() && uses.iter().any(|u| holds(b.exprs[from].span, *u)) {
                    self.names_in(pat, &mut found);
                }
            };
            for x in b.exprs.iter() {
                match x.kind {
                    ExprKind::Is(v, _, pat) | ExprKind::For { iter: v, pat, .. } => see(v, pat),
                    ExprKind::Match { scrut, arms, .. } => b.arms[arms].iter().for_each(|a| see(scrut, a.pat)),
                    ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().for_each(|s| {
                        if let StmtKind::Let { pat, init, .. } = s.kind {
                            see(init, pat);
                        }
                    }),
                    _ => {}
                }
            }
            for f in found {
                if !out.contains(&f) && !self.holds_no_view(b.locals[f].ty, 0) {
                    out.push(f);
                }
            }
        }
        out.remove(0);
        out
    }
    fn names_in(&self, pat: PatId, out: &mut Vec<LocalId>) {
        dream_thir::pat_nodes(&self.body, pat, &mut |p| {
            if let PatKind::Bind { local, .. } = self.body.pats[p].kind {
                out.push(local);
            }
        });
    }
    fn is_seen_after(&self, change: ExprId, by: LocalId, above: &Above) -> bool {
        let b = &self.body;
        let at = b.exprs[change].span;
        let whole = self.set_by(change, above).map(|x| x.0).or(above[change.0 as usize].some()).map_or(at, |u| b.exprs[u].span);
        self.names_from(by).into_iter().any(|n| {
            let made = b.locals[n].span;
            self.uses_of(n).into_iter().any(|u| {
                let seen = b.exprs[u].span;
                let later = made.lo < at.lo && seen.lo >= whole.hi && !self.exclude_each_other(u, change, above);
                later || self.share_a_loop(at, seen, made)
            })
        })
    }

    pub(super) fn owners_hold(&self, above: &Above, plan: &mut Plan) -> bool {
        let b = &self.body;
        let span = |e: ExprId| b.exprs[e].span;
        let is_kept = |plan: &Plan, e: ExprId| plan.kept.iter().any(|k| k.leaf == e);
        if plan.asked.iter().any(|e| !is_kept(plan, *e)) {
            return false;
        }
        for &l in &plan.keepers {
            let changes = self.changes_of(l, above, plan);
            for e in self.uses_of(l) {
                if !changes.contains(&e) && self.keeper_of(e, above) != Some(l) && !self.goes_nowhere(e, above, &plan.keepers) {
                    return false;
                }
            }
            let holds_it = |c: &Closure| c.captures.iter().any(|q| q.local == l);
            let made = b.exprs.iter_enumerated().filter(|(_, x)| matches!(x.kind, ExprKind::Closure(c) if holds_it(&b.closures[c])));
            for (e, _) in made {
                if !self.is_run_in_place(e, &changes, above, plan) {
                    return false;
                }
            }
            if changes.iter().any(|c| self.is_seen_after(*c, l, above)) {
                return false;
            }
        }
        for k in &plan.kept {
            let Some(whole) = self.way_up(k.leaf, above).into_iter().take_while(|e| above[e.0 as usize].is_some()).find(|e| {
                let up = above[e.0 as usize];
                match b.exprs[up].kind {
                    ExprKind::Assign { value, .. } => value == *e,
                    ExprKind::Block { stmts, .. } => self.variable_from(stmts, *e).is_some(),
                    _ => false,
                }
            }) else {
                return false;
            };
            let comes_after = |u: &ExprId| holds(span(whole), span(*u)) && !holds(span(k.leaf), span(*u)) && span(*u).lo >= span(k.leaf).hi && !self.exclude_each_other(*u, k.leaf, above);
            let names = self.names_from(k.by);
            if self.uses_of(k.by).iter().any(comes_after) || names.iter().any(|n| self.uses_of(*n).iter().any(comes_after)) {
                return false;
            }
            if k.is_handed_on && !self.is_only_owned(k.of, above, plan) {
                return false;
            }
        }
        let mut of: Vec<LocalId> = plan.kept.iter().filter(|k| !k.is_handed_on && k.of.is_some()).map(|k| k.of).collect();
        of.sort();
        of.dedup();
        for t in of {
            if !self.is_moved_once(t, above, plan) {
                return false;
            }
        }
        true
    }
    fn is_run_in_place(&self, closure: ExprId, changes: &[ExprId], above: &Above, plan: &Plan) -> bool {
        let b = &self.body;
        let mut e = closure;
        while let Some(up) = above[e.0 as usize].some() {
            if e != closure && !b.exprs[e].ty.has(flags::OPAQUE | flags::CLOSURE) {
                return true;
            }
            match b.exprs[up].kind {
                ExprKind::Coerce(..) | ExprKind::Call { .. } => {}
                ExprKind::For { iter, pat, body, .. } if iter == e => {
                    let is_changed = changes.iter().any(|c| holds(b.exprs[body].span, b.exprs[*c].span));
                    return !is_changed && self.names_go_nowhere(pat, closure, above, &plan.keepers);
                }
                ExprKind::Block { stmts, .. } => return b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Expr(x) if x == e)),
                _ => return false,
            }
            e = up;
        }
        false
    }
    fn is_only_owned(&self, l: LocalId, above: &Above, plan: &Plan) -> bool {
        self.values_of(l, above).into_iter().all(|v| self.ends_are_owned(v, l, plan))
    }
    fn ends_are_owned(&self, e: ExprId, l: LocalId, plan: &Plan) -> bool {
        let b = &self.body;
        match b.exprs[e].kind {
            _ if plan.kept.iter().any(|k| k.leaf == e) => true,
            ExprKind::Str(s) => s.as_str().is_empty(),
            ExprKind::Local(m) => m == l,
            ExprKind::Block { tail, .. } if tail.is_some() => self.ends_are_owned(tail, l, plan),
            ExprKind::If { then, els, .. } if els.is_some() => self.ends_are_owned(then, l, plan) && self.ends_are_owned(els, l, plan),
            ExprKind::Match { arms, .. } => b.arms[arms].iter().all(|a| self.ends_are_owned(a.body, l, plan)),
            _ => false,
        }
    }
    fn is_moved_once(&self, t: LocalId, above: &Above, plan: &mut Plan) -> bool {
        let b = &self.body;
        let span = |e: ExprId| b.exprs[e].span;
        let made = b.locals[t].span;
        let (shown, moves): (Vec<ExprId>, Vec<ExprId>) = self.uses_of(t).into_iter().partition(|e| plan.shown.iter().any(|s| s.0 == *e));
        for (i, m) in moves.iter().enumerate() {
            if self.share_a_loop(span(*m), span(*m), made) || moves[..i].iter().any(|n| !self.exclude_each_other(*m, *n, above)) {
                return false;
            }
        }
        let names = self.names_from(t);
        let mut is_seen_later = false;
        for k in plan.kept.iter().filter(|k| k.of == t && !k.is_handed_on) {
            let from = span(k.leaf);
            let is_later = |e: &ExprId| span(*e).lo >= from.hi && !self.exclude_each_other(*e, k.leaf, above);
            if names.iter().any(|n| self.uses_of(*n).iter().any(is_later)) {
                return false;
            }
            let later: Vec<ExprId> = shown.iter().copied().filter(is_later).collect();
            if later.is_empty() {
                continue;
            }
            is_seen_later = true;
            let whole = |c: ExprId| self.set_by(c, above).map(|x| x.0).or(above[c.0 as usize].some()).map_or(span(c), span);
            let others = self.changes_of(k.by, above, plan);
            let is_replaced = |c: &ExprId| {
                let is_this = holds(whole(*c), from);
                !is_this && later.iter().any(|u| span(*c).lo >= from.hi && span(*u).lo > span(*c).lo || self.share_a_loop(span(*c), span(*u), made))
            };
            if others.iter().any(is_replaced) {
                return false;
            }
        }
        if is_seen_later {
            if self.place_after(t).is_none() {
                return false;
            }
            plan.views.push(t);
        }
        true
    }
    fn place_after(&self, t: LocalId) -> Option<Place> {
        let b = &self.body;
        let binds = |p: PatId| {
            let mut found = vec![];
            if p.is_some() {
                self.names_in(p, &mut found);
            }
            found.contains(&t)
        };
        if let Some((block, at, _)) = self.where_let(t) {
            return Some(Place::Behind(block, at));
        }
        let walked = b.exprs.iter().find_map(|x| if let ExprKind::For { pat, body, .. } = x.kind && binds(pat) { Some(Place::Before(body)) } else { None });
        walked.or_else(|| b.closures.iter().find(|c| c.params.iter().any(|p| p.local == t || binds(p.pat))).map(|c| Place::Before(c.body)))
    }

    fn put(&mut self, kind: ExprKind, ty: Ty, span: Span) -> ExprId {
        self.body.exprs.push(Expr { kind, ty, span, ..self.body.exprs[ExprId(0)] })
    }
    fn statement(&mut self, kind: StmtKind, span: Span) -> Stmt {
        Stmt { kind, span }
    }
    pub(super) fn declare(&mut self, of: LocalId, ty: Ty, init: ExprId) -> (LocalId, Stmt) {
        let x = self.body.locals[of].clone();
        let span = x.span;
        let l = self.body.locals.push(Local { ty, mutable: true, kind: LocalKind::Var, ..x });
        let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: l, sub: PatId::NONE }, ty, span });
        (l, self.statement(StmtKind::Let { pat, init, els: ExprId::NONE, mode: Mode::Move }, span))
    }
    fn set(&mut self, l: LocalId, value: ExprId, span: Span) -> Stmt {
        let place = self.put(ExprKind::Local(l), self.body.locals[l].ty, span);
        let e = self.put(ExprKind::Assign { place, value }, Ty::UNIT, span);
        self.statement(StmtKind::Expr(e), span)
    }
    fn shown_by(&mut self, l: LocalId, span: Span) -> ExprId {
        let owner = self.put(ExprKind::Local(l), self.string(), span);
        self.put(ExprKind::Coerce(Coercion::StringToStr, owner), Ty::STR, span)
    }
    fn insert_at(&mut self, block: ExprId, at: usize, s: Stmt) {
        let ExprKind::Block { stmts, tail } = self.body.exprs[block].kind else { return };
        let mut all = self.body.stmts[stmts].to_vec();
        all.insert(at, s);
        self.body.exprs[block].kind = ExprKind::Block { stmts: self.body.stmts.extend(all), tail };
    }
    pub(super) fn give_views(&mut self, views: &[LocalId]) -> Vec<(LocalId, LocalId)> {
        let mut out = vec![];
        for &t in views {
            let span = self.body.locals[t].span;
            let Some(place) = self.place_after(t) else { continue };
            let init = self.shown_by(t, span);
            let (view, made) = self.declare(t, Ty::STR, init);
            match place {
                Place::Behind(block, at) => self.insert_at(block, at + 1, made),
                Place::Before(body) => {
                    let x = self.body.exprs[body];
                    let inner = self.body.exprs.push(x);
                    self.body.exprs[body].kind = ExprKind::Block { stmts: self.body.stmts.extend(vec![made]), tail: inner };
                }
            }
            out.push((t, view));
        }
        out
    }
    pub(super) fn give_owners(&mut self, kept: Vec<Kept>, views: &[(LocalId, LocalId)]) {
        let owned = self.string();
        let mut owners: Vec<((LocalId, usize), LocalId)> = vec![];
        let mut all: Vec<(LocalId, usize)> = kept.iter().flat_map(|k| [(k.by, k.slot), if k.is_handed_on { (k.of, 0) } else { (k.by, k.slot) }]).collect();
        all.sort();
        all.dedup();
        for (l, slot) in all {
            let Some((block, at, _)) = self.where_let(l) else { continue };
            let (parts, span) = (self.body.interp.extend(vec![]), self.body.locals[l].span);
            let init = self.put(ExprKind::Interp { parts, scratch: false }, owned, span);
            let (owner, made) = self.declare(l, owned, init);
            self.insert_at(block, at, made);
            for c in self.body.closures.iter_mut() {
                if let Some(q) = c.captures.iter().find(|q| q.local == l && q.mode == Mode::Mut).copied() {
                    c.captures.push(Capture { local: owner, ty: owned, ..q });
                }
            }
            owners.push(((l, slot), owner));
        }
        let owner_of = |l: LocalId, slot: usize| owners.iter().find(|o| o.0 == (l, slot)).map(|o| o.1);
        for k in kept {
            let Some(owner) = owner_of(k.by, k.slot) else { continue };
            let x = self.body.exprs[k.leaf];
            let value = match owner_of(k.of, 0) {
                Some(from) if k.is_handed_on => self.put(ExprKind::Local(from), owned, x.span),
                _ => self.body.exprs.push(Expr { ty: owned, ..x }),
            };
            let mut stmts = vec![self.set(owner, value, x.span)];
            if let Some((_, view)) = views.iter().find(|v| v.0 == k.of) {
                let shown = self.shown_by(owner, x.span);
                stmts.push(self.set(*view, shown, x.span));
            }
            let tail = self.shown_by(owner, x.span);
            let stmts = self.body.stmts.extend(stmts);
            self.body.exprs[k.leaf] = Expr { ty: Ty::STR, kind: ExprKind::Block { stmts, tail }, ..x };
        }
    }
}

#[derive(Clone, Copy)]
enum Place {
    Before(ExprId),
    Behind(ExprId, usize),
}
