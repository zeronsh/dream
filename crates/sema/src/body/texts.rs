use super::*;
use crate::resolve;
use dream_base::List;

const MOST_NESTED: u32 = 6;

#[derive(Default)]
struct Plan {
    exprs: Vec<(ExprId, Ty)>,
    callees: Vec<(ExprId, Callee)>,
    rets: Vec<(ClosureId, Ty)>,
    pats: Vec<(PatId, Ty)>,
    locals: Vec<(LocalId, Ty, LocalKind)>,
    literals: Vec<ExprId>,
    allocs: Vec<(ClosureId, Ty)>,
    moved: Vec<ExprId>,
    owned: Vec<(ExprId, ExprId)>,
    unwrapped: Option<ExprId>,
    makes: usize,
    sources: usize,
    most_sources: usize,
}

struct Stage {
    ty: Ty,
    item: Ty,
}

fn is_kept_text(x: &Expr) -> bool {
    x.ty == Ty::STR && matches!(x.kind, ExprKind::Interp { scratch: false, .. })
}

impl Fcx<'_> {
    pub(super) fn own_texts_of_iterators(&mut self) {
        let makes_texts = |c: &Closure| c.ret.any(&mut |t| t == Ty::STR);
        if self.early.is_some() || self.spec || !self.body.closures.iter().any(makes_texts) || !self.body.exprs.iter().any(is_kept_text) || self.diags.iter().any(|d| d.is_error()) {
            return;
        }
        let mut above = vec![ExprId::NONE; self.body.exprs.len()];
        for (e, _) in self.body.exprs.iter_enumerated() {
            dream_thir::order::children(&self.body, e, &mut |x| above[x.0 as usize] = e);
        }
        let ends: Vec<ExprId> = self.body.exprs.iter_enumerated().filter(|(e, x)| self.uses_up_an_iterator(*e, x)).map(|x| x.0).collect();
        for e in ends {
            for most_sources in (1..=self.sources_of(e)).rev() {
                let mut plan = Plan { most_sources, ..Plan::default() };
                let r = self.plan_the_end(e, &above, &mut plan).is_some();
                if r && plan.sources > 0 && plan.moved.iter().all(|e| self.is_used_no_more(*e, &above)) && plan.unwrapped.is_none_or(|e| self.is_named_and_shown(e, &above)) && plan.locals.iter().all(|l| self.is_only_shown(l.0, l.1, &above, &plan.moved)) && self.lend_allocs(&above, &mut plan).is_some() {
                    self.change_to(plan, &mut above);
                    break;
                }
            }
        }
    }
    fn with_its_text(&self, t: Ty) -> Ty {
        if t == Ty::STR { self.string() } else { t.map(&mut |t| if matches!(t.kind(), TyKind::Str | TyKind::Tuple(_)) { self.with_its_text(t) } else { t }) }
    }
    fn string(&self) -> Ty {
        Ty::adt(self.cx.lang.string, &[])
    }
    fn takes_iterators(&self, x: ExprKind) -> Option<(DefId, Tys, List<Arg>)> {
        let (d, given, args) = match x {
            ExprKind::Call { callee: Callee::Fn { def: d, args: given } | Callee::Trait { method: d, args: given, .. }, args, .. } => (d, given, args),
            _ => return None,
        };
        (!given.is_empty() && !args.is_empty()).then_some((d, given, args))
    }
    fn is_a_method_of_iterators(&self, d: DefId) -> bool {
        self.cx.p.lang.items.get(&sym::ITER) == Some(&self.cx.p.defs[d].parent)
    }
    fn uses_up_an_iterator(&self, e: ExprId, x: &Expr) -> bool {
        match x.kind {
            ExprKind::For { source: IterSource::Generator, mode, .. } => mode != Mode::Mut,
            _ => !matches!(x.ty.kind(), TyKind::Opaque(..)) && self.sources_of(e) > 0,
        }
    }
    fn sources_of(&self, e: ExprId) -> usize {
        match self.body.exprs[e].kind {
            ExprKind::For { iter, .. } => self.sources_of(iter),
            kind => self.takes_iterators(kind).map_or(0, |(_, _, args)| {
                let args = &self.body.args[args];
                args.iter().map(|a| if matches!(self.body.exprs[a.value].ty.kind(), TyKind::Opaque(..)) { self.sources_of(a.value) } else { self.makes_a_text(a.value) as usize }).sum::<usize>()
            }),
        }
    }
    fn closure_in(&self, mut e: ExprId) -> Option<ClosureId> {
        while let ExprKind::Coerce(Coercion::Closure, x) = self.body.exprs[e].kind {
            e = x;
        }
        if let ExprKind::Closure(c) = self.body.exprs[e].kind { Some(c) } else { None }
    }
    fn makes_a_text(&self, e: ExprId) -> bool {
        self.closure_in(e).is_some_and(|c| self.body.closures[c].ret.any(&mut |t| t == Ty::STR))
    }

    fn plan_the_end(&self, e: ExprId, above: &[ExprId], plan: &mut Plan) -> Option<()> {
        if let ExprKind::For { iter, pat, .. } = self.body.exprs[e].kind {
            let of = self.stage(iter, self.body.pats[pat].ty, plan)?;
            return self.retype_pat(pat, of.item, Mode::Move, plan);
        }
        let ty = self.body.exprs[e].ty;
        let now = self.stage(e, NO, plan)?.ty;
        if now == ty {
            return Some(());
        }
        let way_out = above[e.0 as usize];
        let is_an_option = matches!(now.kind(), TyKind::Adt(d, args) if d == self.cx.lang.option && args[0] == self.string()) && matches!(ty.kind(), TyKind::Adt(_, args) if args[0] == Ty::STR);
        if !is_an_option || way_out.is_none() {
            return None;
        }
        match self.body.exprs[way_out].kind {
            ExprKind::PropagateOption(_) => plan.unwrapped = Some(way_out),
            ExprKind::ElseOption { block, .. } => {
                self.retype_ends(block, self.string(), plan)?;
                plan.unwrapped = Some(way_out);
            }
            ExprKind::Is(_, mode, pat) if mode != Mode::Mut => self.retype_pat(pat, now, Mode::Move, plan)?,
            ExprKind::Match { scrut, mode, arms } if scrut == e && mode != Mode::Mut => {
                for a in &self.body.arms[arms] {
                    self.retype_pat(a.pat, now, Mode::Move, plan)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
    fn stage(&self, e: ExprId, item: Ty, plan: &mut Plan) -> Option<Stage> {
        let x = self.body.exprs[e];
        let Some((d, given, args)) = self.takes_iterators(x.kind) else { return Some(Stage { ty: x.ty, item }) };
        let sig = self.cx.p.fns.get(&d)?;
        let args = &self.body.args[args];
        let (mut now, mut first) = (given.to_vec(), 0);
        if self.is_a_method_of_iterators(d) && given.len() > 1 {
            let from = self.stage(args[0].value, given[1], plan)?;
            (now[0], now[1]) = (from.ty, from.item);
            first = 1;
        }
        let walked = now[..2 * first].to_vec();
        let bound_of = |t: Ty| if let TyKind::Param(i, _) = t.kind() { sig.generics.params.get(i as usize).and_then(|g| if let GenericKind::Implicit(b) = g.kind { Some((i as usize, b)) } else { None }) } else { None };
        for (a, p) in args[first..].iter().zip(&sig.params[first..]) {
            let bound = bound_of(p.ty);
            match bound {
                Some((_, b)) if let TyKind::Fn(f) = b.kind() => self.plan_closure(a.value, f, given, &mut now, plan)?,
                Some((i, b)) => {
                    let of = *b.as_adt()?.1.first()?;
                    let other = self.stage(a.value, of.subst(given), plan)?;
                    now[i] = other.ty;
                    self.settle_on(of, other.item, given, &mut now)?;
                }
                None if p.ty.subst(given) == p.ty.subst(&now) => {}
                None => self.retype_ends(a.value, p.ty.subst(&now), plan)?,
            }
        }
        if now[..] == given[..] {
            return Some(Stage { ty: x.ty, item: self.item_after(d, given).unwrap_or(item) });
        }
        let holds = |b: &Bound| b.ty.subst(&now) == b.ty.subst(given) || resolve::find_impl(&self.cx.p, b.trait_.def, b.ty.subst(&now), b.trait_.args).is_some();
        if now[..2 * first] != walked[..] || !sig.generics.bounds.iter().all(|b| self.speaks_of_iterators(b) || holds(b)) {
            return None;
        }
        args[first..].iter().zip(&sig.params[first..]).all(|(a, p)| self.is_given_as_told(a.value, p.ty, bound_of(p.ty).map(|b| b.1), (given, &now), plan)).then_some(())?;
        let now = intern_tys(&now);
        let ty = match x.ty.kind() {
            TyKind::Opaque(o, _) if o == d => Ty::new(TyKind::Opaque(d, now)),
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
            (TyKind::Adt(d, xs), TyKind::Adt(f, ys)) if d == f => {
                for (x, y) in xs.iter().zip(ys) {
                    self.settle_on(*x, *y, given, now)?;
                }
            }
            _ => return None,
        }
        Some(())
    }
    fn plan_closure(&self, e: ExprId, f: &FnTy, given: Tys, now: &mut [Ty], plan: &mut Plan) -> Option<()> {
        let of = |t: Ty, args: &[Ty]| t.subst(args);
        let takes_others = f.params.iter().any(|p| of(p.1, given) != of(p.1, now));
        let Some(c) = self.closure_in(e) else {
            return (!takes_others && of(f.ret, given) == of(f.ret, now)).then_some(());
        };
        let closure = &self.body.closures[c];
        for (p, (_, t)) in closure.params.iter().zip(f.params) {
            let t = of(*t, now);
            if t == self.body.locals[p.local].ty {
                continue;
            }
            plan.locals.push((p.local, t, self.body.locals[p.local].kind));
            if p.pat.is_some() {
                self.retype_pat(p.pat, t, p.mode, plan)?;
            }
        }
        let returned = of(f.ret, now);
        if returned != closure.ret {
            self.retype_results(closure.body, returned, plan)?;
            plan.rets.push((c, returned));
            return Some(());
        }
        if plan.sources < plan.most_sources && self.makes_a_text(e) {
            let owned = self.with_its_text(closure.ret);
            let (before, makes, mut trial) = ([plan.exprs.len(), plan.literals.len(), plan.owned.len(), plan.moved.len()], plan.makes, now.to_vec());
            if self.settle_on(f.ret, owned, given, &mut trial).is_some() && self.retype_results(closure.body, owned, plan).is_some() && plan.makes > makes {
                plan.rets.push((c, owned));
                plan.sources += 1;
                now.copy_from_slice(&trial);
            } else {
                plan.exprs.truncate(before[0]);
                plan.literals.truncate(before[1]);
                plan.owned.truncate(before[2]);
                plan.moved.truncate(before[3]);
            }
        }
        Some(())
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
        for e in self.returns_in(body) {
            self.retype_ends(e.some()?, ty, plan)?;
        }
        self.retype_ends(body, ty, plan)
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
    fn retype_pat(&self, pat: PatId, ty: Ty, mode: Mode, plan: &mut Plan) -> Option<()> {
        let p = &self.body.pats[pat];
        if p.ty == ty {
            return Some(());
        }
        match (p.kind, ty.kind()) {
            (PatKind::Wild, _) => {}
            (PatKind::Bind { local, sub }, _) if sub.is_none() => {
                let kind = if mode == Mode::Read && !resolve::is_copy(&self.cx.p, ty) { LocalKind::Borrow } else { self.body.locals[local].kind };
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
    fn retype_ends(&self, e: ExprId, ty: Ty, plan: &mut Plan) -> Option<()> {
        let x = &self.body.exprs[e];
        if x.ty == ty {
            return Some(());
        }
        match x.kind {
            _ if x.ty == Ty::NEVER => return Some(()),
            ExprKind::Interp { scratch: false, .. } if x.ty == Ty::STR && ty == self.string() => plan.makes += 1,
            ExprKind::Str(_) if ty == self.string() => plan.literals.push(e),
            ExprKind::Coerce(Coercion::StringToStr, x) if ty == self.string() && matches!(self.body.exprs[x].kind, ExprKind::Call { .. }) => plan.owned.push((e, x)),
            ExprKind::Local(l) if plan.locals.iter().any(|p| p.0 == l && p.1 == ty) && self.is_given_to_a_closure(l) => plan.moved.push(e),
            ExprKind::Coerce(Coercion::NeverToAny, _) => {}
            ExprKind::Block { tail, .. } if tail.is_some() => self.retype_ends(tail, ty, plan)?,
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

    fn is_given_to_a_closure(&self, l: LocalId) -> bool {
        self.body.closures.iter().any(|c| c.params.iter().any(|p| p.local == l && p.mode == Mode::Move))
    }
    fn is_used_no_more(&self, moved: ExprId, above: &[ExprId]) -> bool {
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
            !is_put_off && !(side_by_side && self.body.exprs[moved].span.lo < self.body.exprs[e].span.lo)
        })
    }
    fn is_only_shown(&self, l: LocalId, ty: Ty, above: &[ExprId], moved: &[ExprId]) -> bool {
        !self.body.closures.iter().any(|c| c.captures.iter().any(|x| x.local == l))
            && !self.body.locals[l].mutable
            && self.uses_of(l).into_iter().all(|e| moved.contains(&e) || self.shown_part(e, ty, above).is_some_and(|x| x.1 != self.string() || self.goes_nowhere(x.0, above)))
    }
    fn is_named_and_shown(&self, e: ExprId, above: &[ExprId]) -> bool {
        let named = self.body.stmts.raw.iter().find_map(|s| if let StmtKind::Let { pat, init, .. } = s.kind && init == e { Some(pat) } else { None });
        match named.map(|p| self.body.pats[p].kind) {
            Some(PatKind::Bind { local, sub }) if sub.is_none() => self.is_only_shown(local, self.string(), above, &[]),
            Some(PatKind::Wild) => true,
            Some(_) => false,
            None => self.goes_nowhere(e, above),
        }
    }
    fn uses_of(&self, l: LocalId) -> Vec<ExprId> {
        self.body.exprs.iter_enumerated().filter(|(_, x)| matches!(x.kind, ExprKind::Local(m) if m == l)).map(|x| x.0).collect()
    }
    fn shown_part(&self, mut e: ExprId, mut ty: Ty, above: &[ExprId]) -> Option<(ExprId, Ty)> {
        while ty != self.body.exprs[e].ty && ty != self.string() {
            let up = above[e.0 as usize];
            let (true, TyKind::Tuple(ts)) = (up.is_some(), ty.kind()) else { return None };
            let ExprKind::Field(_, i) = self.body.exprs[up].kind else { return None };
            (e, ty) = (up, *ts.get(i as usize)?);
        }
        Some((e, ty))
    }
    fn goes_nowhere(&self, shown: ExprId, above: &[ExprId]) -> bool {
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
                ExprKind::Match { scrut, arms, .. } if scrut == e && b.arms[arms].iter().all(|a| self.binds_nothing(a.pat)) => return true,
                ExprKind::Is(_, _, pat) if self.binds_nothing(pat) => return true,
                ExprKind::Call { callee: Callee::Fn { .. } | Callee::Trait { .. } | Callee::Service { .. }, args, .. } => {
                    let stays_out = |a: &Arg| a.value == e || matches!(b.exprs[a.value].ty.kind(), TyKind::Str) || self.holds_no_view(b.exprs[a.value].ty, 0);
                    if !b.args[args].iter().all(stays_out) {
                        return false;
                    }
                }
                _ => return false,
            }
            e = up;
        }
    }
    fn binds_nothing(&self, pat: PatId) -> bool {
        match self.body.pats[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Or(l) => self.body.pat_lists[l].iter().all(|p| self.binds_nothing(*p)),
            _ => false,
        }
    }
    fn holds_no_view(&self, t: Ty, depth: u32) -> bool {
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
        let string = self.string();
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
        if let Some(e) = plan.unwrapped {
            self.show_as_text(e, string, above);
        }
        for (l, ty, kind) in plan.locals {
            (self.body.locals[l].ty, self.body.locals[l].kind) = (ty, kind);
            for e in self.uses_of(l) {
                if plan.moved.contains(&e) {
                    continue;
                }
                let Some((part, of)) = self.shown_part(e, ty, above) else { continue };
                let (mut at, mut now) = (e, ty);
                while at != part {
                    self.body.exprs[at].ty = now;
                    at = above[at.0 as usize];
                    if let (TyKind::Tuple(ts), ExprKind::Field(_, i)) = (now.kind(), self.body.exprs[at].kind) {
                        now = ts[i as usize];
                    }
                }
                if of == string {
                    self.show_as_text(part, string, above);
                }
            }
        }
    }
    fn show_as_text(&mut self, e: ExprId, string: Ty, above: &mut Vec<ExprId>) {
        let x = self.body.exprs[e];
        let owned = self.body.exprs.push(Expr { ty: string, ..x });
        self.body.exprs[e].kind = ExprKind::Coerce(Coercion::StringToStr, owned);
        above.push(e);
        let mut below = vec![];
        dream_thir::order::children(&self.body, owned, &mut |x| below.push(x));
        below.into_iter().for_each(|x| above[x.0 as usize] = owned);
    }
}
