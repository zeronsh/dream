use super::exhaust::{Coverer, Gap, MOST_NAMED};
use super::select::Sel;
use super::*;
use crate::resolve::{UNBOUND, match_ty};
use crate::types::{int_max, int_min};

const OPEN: u16 = flags::INFER | flags::ASSOC | flags::VIEW;

fn is_final(t: Ty) -> bool {
    t == NO || !t.has(OPEN)
}

fn are_final(ts: Tys) -> bool {
    ts.iter().all(|t| !t.has(OPEN))
}

const MOST_ASKED: usize = 64;

fn is_one_of(constants: &[(DefId, Tys)], k: ExprKind) -> bool {
    matches!(k, ExprKind::Const(d, args) if constants.contains(&(d, args)))
}

impl<'a> Fcx<'a> {
    pub fn finish(&mut self) {
        self.unbind(0);
        self.settle();
        self.run_deferred();
        while self.literals_by_bounds() {
            self.settle();
        }
        self.s.infer.default_literals();
        self.settle();
        self.run_deferred();
        self.forget_dropped();
        self.settle();
        for (t, span, what) in std::mem::take(&mut self.counted) {
            let t = self.s.infer.shallow(t);
            self.counts(t, span, what);
        }
        self.close_those_without_an_end();
        if self.mean_this_impl() {
            self.settle();
        }
        self.report_open();
        self.check_changed_views();
        self.zonk_body();
        self.lend_choices();
        self.check_given();
        self.check_repeated();
        for (v, changed) in std::mem::take(&mut self.given_to_c) {
            let e = self.body.exprs[v];
            self.cx.check_given_to_c(self.s.infer.zonk(e.ty), changed, e.span, &mut self.diags);
        }
        self.take_items();
        self.keep_behind();
        self.take_those_that_run_once();
        self.captures();
        self.know_constants_in_patterns();
        self.cover();
        if !self.cx.in_std(self.owner) {
            self.keep_out_of_std();
        }
        self.put_first();
        self.own_texts_of_iterators();
        self.name_types_of_copies();
    }

    fn take_those_that_run_once(&mut self) {
        let count = self.body.exprs.len() as u32;
        let is_called = |s: &Self, e: ExprId| match s.body.exprs[e].kind {
            ExprKind::Call { callee: Callee::Value(f), .. } => {
                let t = s.body.exprs[f].ty;
                let seen = if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
                s.runs_once_and_is_owned(seen).then_some((f, seen, seen != t))
            }
            _ => None,
        };
        let calls: Vec<(ExprId, ExprId, Ty, bool)> = (0..count).map(ExprId).filter(|e| !self.spec_code.iter().any(|s| (s.range().0..s.range().1).contains(&e.0))).filter_map(|e| is_called(self, e).map(|(f, t, is_seen)| (e, f, t, is_seen))).collect();
        if calls.is_empty() {
            return;
        }
        let mut around: Vec<(ExprId, ExprId)> = vec![];
        for e in (0..count).map(ExprId) {
            if let ExprKind::Propagate { call: x, .. } | ExprKind::ToResult(x) | ExprKind::Catch { value: x, .. } | ExprKind::ElseFail { value: x, .. } | ExprKind::Coerce(Coercion::Reveal | Coercion::Subset, x) = self.body.exprs[e].kind {
                around.push((x, e));
            }
        }
        for (call, f, ty, is_seen) in calls {
            let span = self.body.exprs[f].span;
            if is_seen {
                self.only_borrowed_for_its_run(span, ty);
                continue;
            }
            let name = match self.body.exprs[f].kind {
                ExprKind::Local(l) => self.body.locals[l].name,
                _ => sym::UNDERSCORE,
            };
            self.owners.push(self.innermost_around(call));
            let own = self.body.locals.push(Local { name, ty, mutable: false, kind: LocalKind::Var, span });
            let named = self.push(ExprKind::Local(own), ty, span);
            if let ExprKind::Call { callee, .. } = &mut self.body.exprs[call].kind {
                *callee = Callee::Value(named);
            }
            let pat = self.body.pats.push(Pat { kind: PatKind::Bind { local: own, sub: PatId::NONE }, ty, span });
            let stmts = self.body.stmts.extend([Stmt { kind: StmtKind::Let { pat, init: f, els: ExprId::NONE, mode: Mode::Move }, span }]);
            self.begin_with(call, stmts, &mut around);
        }
        for lent in std::mem::take(&mut self.lent_out) {
            let ExprKind::Block { stmts, tail } = self.body.exprs[lent].kind else { continue };
            let waits_for_nobody = |e: ExprId| e.is_none() || matches!(self.body.exprs[e].kind, ExprKind::Local(_) | ExprKind::Closure(_) | ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Str(_));
            let is_of = |e: ExprId| match self.body.exprs[e].kind {
                ExprKind::Call { args, .. } => self.body.args[args].iter().any(|a| a.value == lent) && self.body.args[args].iter().all(|a| a.value == lent || waits_for_nobody(a.value)),
                _ => false,
            };
            let Some(call) = (0..self.body.exprs.len() as u32).map(ExprId).find(|e| is_of(*e)) else { continue };
            self.body.exprs[lent] = self.body.exprs[tail];
            self.body.exprs[tail].kind = ExprKind::Tuple(dream_base::List::EMPTY);
            self.body.exprs[tail].ty = Ty::UNIT;
            self.begin_with(call, stmts, &mut around);
        }
    }
    fn begin_with(&mut self, call: ExprId, stmts: dream_base::List<Stmt>, around: &mut [(ExprId, ExprId)]) {
        let mut whole = call;
        while let Some((_, above)) = around.iter().find(|x| x.0 == whole) {
            whole = *above;
        }
        let x = self.body.exprs[whole];
        let inner = self.push(x.kind, x.ty, x.span);
        self.body.exprs[whole].kind = ExprKind::Block { stmts, tail: inner };
        around.iter_mut().filter(|x| x.1 == whole).for_each(|x| x.1 = inner);
    }
    fn innermost_around(&self, e: ExprId) -> ClosureId {
        let around = self.closure_ranges.iter().enumerate().filter(|(_, r)| (r.0..r.1).contains(&e.0));
        around.min_by_key(|(_, r)| r.1 - r.0).map_or(ClosureId::NONE, |(c, _)| ClosureId(c as u32))
    }
    pub fn give_an_alloc_to_what_ends_inside(&mut self, used_up: &[ClosureId]) {
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        let mut kept = vec![];
        for x in self.body.exprs.iter() {
            if let ExprKind::Coerce(Coercion::Closure, y) = x.kind
                && self.runs_once_and_is_owned(x.ty)
                && let TyKind::Closure(d, c, _) = self.body.exprs[y].ty.kind()
                && d == self.owner
                && used_up.contains(&ClosureId(c))
            {
                kept.push(ClosureId(c));
            }
        }
        for c in kept {
            let c = &mut self.body.closures[c];
            if !c.needs.contains(&alloc) && !c.given.iter().any(|g| g.0 == alloc) {
                c.needs.push(alloc);
            }
        }
    }

    fn name_types_of_copies(&mut self) {
        for k in 0..self.body.copies.len() {
            let c = self.body.copies[k];
            let Some(uses) = self.uses_to_write(self.body.locals[c.local].ty, c.at) else { continue };
            let c = &mut self.body.copies[k];
            c.has_name = true;
            if let Some((at, _)) = uses.first() {
                c.uses_at = *at;
                c.uses = Symbol::intern(&uses.iter().map(|u| u.1.as_str()).collect::<String>());
            }
        }
    }

    fn uses_to_write(&self, t: Ty, at: Span) -> Option<Vec<(Span, String)>> {
        let mut uses = vec![];
        let is_unnamed = |t: Ty, uses: &mut Vec<(Span, String)>| match t.kind() {
            TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Infer(_) | TyKind::Error => true,
            TyKind::Adt(d, _) => {
                let name = self.cx.p.defs[d].name;
                let found = self.cx.lookup(self.scope, name, TY).ty;
                let home = self.cx.module_name_of(self.owner);
                let path = format!("{}.{name}", self.cx.sm.packages.called_from(home, &self.cx.p.path(self.cx.module_of(d))));
                if found.is_none() && self.cx.elsewhere(self.scope, name, TY).contains(&path) {
                    let new = self.cx.with_use(Diag::warning("W0528", at, ""), &path).fix;
                    uses.extend(new.into_iter().filter(|u| !uses.contains(u)).collect::<Vec<_>>());
                    return false;
                }
                found != d
            }
            _ => false,
        };
        (!t.any(&mut |t| is_unnamed(t, &mut uses))).then_some(uses)
    }

    fn keep_out_of_std(&mut self) {
        let is_raw = |t: Ty| t.has(flags::PTR);
        let mut exposed: Option<Span> = None;
        let (mut changed, mut lost): (Vec<ExprId>, Vec<(ExprId, ExprId)>) = (vec![], vec![]);
        for x in self.body.exprs.iter() {
            if is_raw(x.ty) && exposed.is_none() {
                exposed = Some(x.span);
            }
            match x.kind {
                ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => {
                    changed.push(place);
                    lost.extend(self.made_for_this_place(place));
                }
                ExprKind::Call { args, .. } => changed.extend(self.body.args[args].iter().filter(|a| a.mode == Mode::Mut).map(|a| a.value)),
                ExprKind::Adt { fields, .. } => changed.extend(self.body.field_inits[fields].iter().filter(|f| f.mode == Mode::Mut).map(|f| f.value)),
                ExprKind::For { iter, mode: Mode::Mut, .. } => changed.push(iter),
                ExprKind::Match { scrut, mode: Mode::Mut, .. } | ExprKind::Is(scrut, Mode::Mut, _) | ExprKind::Coerce(Coercion::ToMut, scrut) => changed.push(scrut),
                ExprKind::Is(place, _, p) if self.body.steps(p) && self.is_place(place) => changed.push(place),
                ExprKind::Block { stmts, .. } => changed.extend(self.body.stmts[stmts].iter().filter_map(|s| if let StmtKind::Let { init, mode: Mode::Mut, .. } = s.kind { Some(init) } else { None })),
                _ => {}
            }
        }
        if !self.cx.trusts(self.owner)
            && let Some(span) = exposed.or_else(|| self.body.locals.iter().find(|l| is_raw(l.ty)).map(|l| l.span))
        {
            self.diags.push(Diag::error("E0103", span, "raw pointers belong into a module that begins with `@trusted`").note("elsewhere use `view T`, a slice, a `Ref`, or an index into a collection"));
        }
        for e in changed {
            if self.is_lent_to_an_operator(e) {
                self.diags.push(self.stays_as_it_is(e));
                continue;
            }
            self.check_unsealed(e);
        }
        lost.retain(|(place, _)| !self.is_lent_to_an_operator(*place));
        for (place, made) in lost {
            let error = |text: &str| Diag::error("E0208", self.body.exprs[place].span, text);
            let d = match self.advice_on(made, Mode::Mut) {
                Some(said) => error("this cannot be changed here").note(said),
                None => error("this would change only a copy that nobody keeps").note("put the value into a `var`, change that and store it where it belongs"),
            };
            self.diags.push(d);
        }
    }
    fn made_for_this_place(&self, place: ExprId) -> Option<(ExprId, ExprId)> {
        let mut e = place;
        loop {
            let x = self.body.exprs[e];
            if e != place && matches!(x.ty.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Str | TyKind::Ptr(_) | TyKind::Error) {
                return None;
            }
            e = match x.kind {
                ExprKind::Field(b, _) | ExprKind::Index(b, _) => b,
                ExprKind::Call { .. } | ExprKind::Tuple(_) | ExprKind::Adt { .. } | ExprKind::If { .. } | ExprKind::Match { .. } | ExprKind::Block { .. } => return (e != place).then_some((place, e)),
                _ => return None,
            };
        }
    }
    pub fn advice_on(&self, e: ExprId, mode: Mode) -> Option<String> {
        let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = self.body.exprs[e].kind else { return None };
        let [first, ..] = self.body.args[args] else { return None };
        let t = self.s.infer.shallow(self.body.exprs[first.value].ty);
        let lends = self.lends(t)?;
        let at = self.span_of(first.value);
        let by_itself = lends.method == self.cx.name(def) && (mode == Mode::Mut && at == self.span_of(e) || lends.advice != sym::EMPTY);
        by_itself.then(|| self.why_only_read(first.value)).flatten()
    }
    fn check_unsealed(&mut self, mut e: ExprId) {
        loop {
            e = match self.body.exprs[e].kind {
                ExprKind::Intrinsic { op: Intrinsic::RefLoad, .. } => {
                    let d = Diag::error("E0208", self.body.exprs[e].span, "a field behind a `Ref` is read as a copy, so changing it here would change only the copy");
                    self.diags.push(d.note("read it into a `var`, change that and assign it back"));
                    return;
                }
                ExprKind::Field(b, _) => {
                    let mut t = self.body.exprs[b].ty;
                    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
                        t = x;
                    }
                    if let TyKind::Adt(d, _) = t.kind()
                        && !self.cx.unsealed_for(d, self.owner)
                    {
                        let d = Diag::error("E0103", self.body.exprs[e].span, format!("{} can change the fields of a `{}`", self.cx.who_may(d), self.cx.p.defs[d].name));
                        self.diags.push(d.note("use one of its methods"));
                        return;
                    }
                    b
                }
                ExprKind::Index(b, _) | ExprKind::Slice { base: b, .. } | ExprKind::Coerce(_, b) => b,
                _ => return,
            };
        }
    }

    fn literals_by_bounds(&mut self) -> bool {
        let mut found = false;
        const INTS: [Ty; 10] = [Ty::I64, Ty::I32, Ty::USIZE, Ty::U64, Ty::U32, Ty::U8, Ty::U16, Ty::I8, Ty::I16, Ty::ISIZE];
        const FLOATS: [Ty; 3] = [Ty::F64, Ty::F32, Ty::F16];
        let about = |s: &Self, o: &Obligation| {
            let t = s.s.infer.shallow(o.ty);
            if let TyKind::Assoc { of, .. } = t.kind() { s.s.infer.shallow(of) } else { t }
        };
        for at in 0..self.pending.len() {
            let v = about(self, &self.pending[at]);
            let options: &[Ty] = match self.s.infer.kind(v) {
                Some(Kind::Int) => &INTS,
                Some(Kind::Float) => &FLOATS,
                _ => continue,
            };
            let mut fits = options.iter().copied().filter(|t| {
                self.pending.iter().filter(|o| about(self, o) == v).all(|o| {
                    let args = o.trait_.args.iter().map(|a| self.s.infer.zonk(*a)).collect::<Vec<_>>();
                    if let TyKind::Assoc { trait_, args: of, name, .. } = self.s.infer.shallow(o.ty).kind() {
                        let is = Ty::new(TyKind::Assoc { of: *t, trait_, args: self.zonk_tys(of), name });
                        return args[0].has(flags::INFER) || is.has(flags::INFER) || crate::resolve::normalize_in(&self.cx.p, &self.generics.bounds, is) == args[0];
                    }
                    args.iter().any(|a| a.has(flags::INFER)) || crate::resolve::holds(&self.cx.p, &self.generics.bounds, *t, TraitRef { def: o.trait_.def, args: intern_tys(&args) })
                })
            });
            if let (Some(t), None) = (fits.next(), fits.next()) {
                found |= self.s.infer.unify(v, t);
            }
        }
        found
    }
    fn forget_dropped(&mut self) {
        for t in std::mem::take(&mut self.dropped) {
            let (mut open, mut numbers) = (vec![], vec![]);
            self.s.infer.zonk(t).any(&mut |x| {
                match x.kind() {
                    TyKind::Infer(_) => open.push(x),
                    TyKind::Array(_, n) | TyKind::Simd(_, n) => numbers.push(n),
                    TyKind::Adt(d, args) => numbers.extend(self.cx.p.adts.get(&d).into_iter().flat_map(|a| args.iter().zip(&a.generics.params)).filter(|(_, p)| p.kind.constant().is_some()).map(|(a, _)| *a)),
                    _ => {}
                }
                false
            });
            for x in open {
                if !numbers.contains(&x) {
                    let _ = self.s.infer.unify(x, Ty::UNIT);
                }
            }
        }
    }

    fn run_deferred(&mut self) {
        let ops = std::mem::take(&mut self.deferred);
        for d in ops {
            if self.s.infer.kind(self.shallow_ty(d.l)) == Some(Kind::Any) && self.s.infer.kind(self.shallow_ty(d.r)) == Some(Kind::Any) {
                self.deferred.push(d);
                continue;
            }
            let old = self.body.exprs[d.at];
            let new = self.operator(d.op, d.l, d.r, old.span);
            let x = self.body.exprs[new];
            if !self.s.infer.unify(old.ty, x.ty) {
                self.mismatch(old.span, old.ty, x.ty);
            }
            self.body.exprs[d.at] = x;
            self.body.exprs[new].kind = ExprKind::Error;
        }
    }

    fn mean_this_impl(&mut self) -> bool {
        if self.s.infer.open_vars().next().is_none() {
            return false;
        }
        let cx = self.cx;
        let p = &cx.p;
        let mut around = self.owner;
        while around.is_some() && !p.impls.contains_key(&around) {
            around = p.defs[around].parent;
        }
        let Some(Impl { of: ImplOf::Trait(own), ty: own_self, .. }) = p.impls.get(&around) else { return false };
        let mut found = false;
        for e in self.body.exprs.iter() {
            let (def, inst) = match e.kind {
                ExprKind::Const(d, inst) | ExprKind::FnItem(d, inst) => (d, inst),
                ExprKind::Call { callee: Callee::Fn { def, args } | Callee::Trait { method: def, args, .. }, .. } => (def, args),
                _ => continue,
            };
            if !inst.iter().any(|t| self.s.infer.zonk(*t).has(flags::INFER)) {
                continue;
            }
            let parent = p.defs[def].parent;
            let (of, of_self) = match p.impls.get(&parent) {
                Some(Impl { of: ImplOf::Trait(t), ty, .. }) => (TraitRef { def: t.def, args: intern_tys(&t.args.iter().map(|a| a.subst(inst)).collect::<Vec<_>>()) }, ty.subst(inst)),
                None if parent == own.def => (TraitRef { def: parent, args: intern_tys(&inst[1..=own.args.len()]) }, inst[0]),
                _ => continue,
            };
            if of.def != own.def || self.s.infer.zonk(of_self) != *own_self {
                continue;
            }
            let before = self.s.infer.snapshot();
            if of.args.iter().zip(own.args).all(|(a, b)| self.s.infer.unify(*a, *b)) {
                self.s.infer.commit(before);
                found = true;
            } else {
                self.s.infer.rollback(before);
            }
        }
        found
    }

    fn asks_its_types(&mut self, constant: DefId, args: Tys) -> bool {
        let known = |t: &Ty| {
            let t = self.s.infer.zonk(*t);
            if t.has(flags::INFER) { Ty::ERROR } else { t }
        };
        let args = intern_tys(&args.iter().map(known).collect::<Vec<_>>());
        let (mut open, mut next) = (vec![(constant, args)], 0);
        while let Some(&(d, args)) = open.get(next) {
            next += 1;
            if args.first() == Some(&Ty::ERROR) && self.cx.p.traits.contains_key(&self.cx.p.defs[d].parent) {
                return true;
            }
            let (d, args) = self.of_the_only_impl(d, args).or_else(|| self.final_target(d, args)).unwrap_or((d, args));
            let Some(body) = glance(self.cx, d) else { return true };
            let unknown = |t: Ty| t.subst(args).has(flags::ERROR);
            if body.locals.iter().any(|l| unknown(l.ty)) {
                return true;
            }
            for e in body.exprs.iter() {
                let (def, given) = match e.kind {
                    ExprKind::Const(d, given) | ExprKind::FnItem(d, given) => (d, given),
                    ExprKind::Call { callee: Callee::Fn { def, args } | Callee::Trait { method: def, args, .. }, .. } => (def, args),
                    ExprKind::Call { callee: Callee::Service { args, .. }, .. } | ExprKind::Intrinsic { targs: args, .. } if args.iter().any(|t| unknown(*t)) => return true,
                    _ => (DefId::NONE, &[][..]),
                };
                let given = subst_tys(given, args);
                let asks = given.iter().any(|t| t.has(flags::ERROR));
                if unknown(e.ty) && !matches!(e.kind, ExprKind::FnItem(..)) || asks && open.len() > MOST_ASKED {
                    return true;
                }
                if asks && !open.contains(&(def, given)) {
                    open.push((def, given));
                }
            }
        }
        false
    }

    fn of_the_only_impl(&self, member: DefId, args: Tys) -> Option<(DefId, Tys)> {
        let p = &self.cx.p;
        let trait_ = p.defs[member].parent;
        let of_trait = p.traits.get(&trait_)?.generics.params.len();
        let (asked, more) = args.split_at(of_trait);
        let mut fitting = p.impls.values().filter_map(|i| {
            let ImplOf::Trait(t) = i.of else { return None };
            let mut own = vec![UNBOUND; i.generics.params.len()];
            let fits = t.def == trait_ && std::iter::once(i.ty).chain(t.args.iter().copied()).zip(asked).all(|(has, wants)| *wants == Ty::ERROR || match_ty(has, *wants, &mut own));
            fits.then(|| (i, own.into_iter().map(|t| if t == UNBOUND { Ty::ERROR } else { t }).collect::<Vec<_>>()))
        });
        let (i, own) = fitting.next().filter(|_| fitting.next().is_none())?;
        Some(i.methods.get(&self.cx.name(member)).map_or((member, args), |m| (*m, intern_tys(&[&own, more].concat()))))
    }

    fn which_constant(&self, span: Span) -> Option<Diag> {
        let (d, args) = self.body.exprs.iter().find_map(|e| match e.kind {
            ExprKind::Const(d, args) if e.span == span => Some((d, args)),
            _ => None,
        })?;
        let of = self.s.infer.zonk(self.cx.p.impls.get(&self.cx.p.defs[d].parent).map_or(*args.first()?, |i| i.ty.subst(args)));
        let (name, shown) = (self.cx.name(d), self.show(of));
        let way = if of.has(flags::INFER) {
            format!("write the type out, with a type for each `_`: `{shown}.{name}`")
        } else {
            format!("read it in a function whose bound names the types of the trait: `fn read<T, A: Trait<T>>(of: A, t: T) -> .. {{ A.{name} }}`")
        };
        Some(Diag::error("E0201", span, format!("`{shown}` may have more than one `{name}`, and nothing here says which one is meant")).note(way))
    }

    fn report_open(&mut self) {
        let open: Vec<u32> = self.s.infer.open_vars().collect();
        let mut reported = self.diags.iter().any(|d| d.is_error());
        let mut sure: Vec<u32> = vec![];
        let mut same_for_all: Vec<(DefId, Tys)> = vec![];
        if !open.is_empty() && !reported {
            let constants = self.body.exprs.iter().filter_map(|e| if let ExprKind::Const(d, args) = e.kind { Some((d, args)) } else { None });
            let constants: Vec<_> = constants.filter(|c| !self.glances && c.1.iter().any(|t| self.s.infer.zonk(*t).has(flags::INFER))).collect();
            for (d, args) in constants {
                if !same_for_all.contains(&(d, args)) && !self.asks_its_types(d, args) {
                    same_for_all.push((d, args));
                }
            }
            let mut used = |t: Ty| {
                self.s.infer.zonk(t).any(&mut |x| {
                    if let TyKind::Infer(i) = x.kind()
                        && !sure.contains(&i)
                    {
                        sure.push(i);
                    }
                    false
                });
            };
            self.body.locals.iter().filter(|l| l.ty.has(flags::INFER)).for_each(|l| used(l.ty));
            self.body.exprs.iter().filter(|e| e.ty.has(flags::INFER)).for_each(|e| used(e.ty));
            self.body.exprs.iter().filter(|e| !is_one_of(&same_for_all, e.kind)).for_each(|e| self.chosen_args(e.kind).for_each(&mut used));
        }
        for i in open {
            if !reported && sure.contains(&i) {
                let local = self.body.locals.iter().find(|l| self.s.infer.zonk(l.ty).any(&mut |x| x.kind() == TyKind::Infer(i)));
                let span = match local {
                    Some(l) => l.span,
                    None => {
                        let at = self.body.exprs.iter().find(|e| self.s.infer.zonk(e.ty).any(&mut |x| x.kind() == TyKind::Infer(i)));
                        let called = || self.body.exprs.iter().find(|e| !is_one_of(&same_for_all, e.kind) && self.chosen_args(e.kind).any(|t| self.s.infer.zonk(t).any(&mut |x| x.kind() == TyKind::Infer(i))));
                        at.or_else(called).map_or(self.s.infer.span(i), |e| e.span)
                    }
                };
                let of_a_constant = if local.is_none() { self.which_constant(span) } else { None };
                let d = match local {
                    None if let Some(d) = of_a_constant => d,
                    Some(l) if l.name != sym::EMPTY => Diag::error("E0201", span, format!("the type of `{}` cannot be determined", l.name)).note(match self.s.infer.zonk(l.ty).kind() {
                        TyKind::Array(..) => format!("write it down, for example `{}: Vec<u32>`", l.name),
                        TyKind::Infer(_) => format!("write it down: `{}: Type`", l.name),
                        _ => format!("write it down, with a type for each `_`: `{}: {}`", l.name, self.show(l.ty)),
                    }),
                    _ => Diag::error("E0201", span, "the type of this expression cannot be determined").note("add a type annotation or type arguments"),
                };
                self.diags.push(d);
                reported = true;
            }
            self.s.infer.fail(i);
        }
        self.pending.clear();
    }

    fn check_repeated(&mut self) {
        for list in std::mem::take(&mut self.repeated) {
            let Expr { kind, span, .. } = self.body.exprs[list];
            let (ExprKind::VecRepeat(value, _) | ExprKind::Repeat(value, _)) = kind else { continue };
            let el = self.body.exprs[value].ty;
            if el.has(flags::ERROR) || self.is_copy(el) || self.cx.p.is_empty_variant(&self.body.exprs[value]) {
                continue;
            }
            let shown = self.show(el);
            let clone = self.cx.lang.clone;
            let d = match kind {
                ExprKind::Repeat(_, n) if n.as_const() == Some(1) => continue,
                ExprKind::Repeat(..) => Diag::error("E0242", span, format!("`[value; n]` copies its value, but `{shown}` is not copyable")),
                _ if crate::resolve::holds(&self.cx.p, &self.generics.bounds, el, TraitRef { def: clone, args: Tys::default() }) => continue,
                _ => {
                    let d = Diag::error("E0242", span, format!("`[value; n]` clones its value, but `{shown}` does not implement `Clone`"));
                    self.suggest_derive(d, el, clone)
                }
            };
            self.diags.push(d);
        }
    }

    fn chosen_args(&self, k: ExprKind) -> impl Iterator<Item = Ty> + use<'a> {
        let (d, args) = match k {
            ExprKind::Call { callee: Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } | Callee::Service { method: def, args, .. }, .. } | ExprKind::FnItem(def, args) => (def, args),
            _ => (DefId::NONE, &[][..]),
        };
        let params = self.cx.p.fns.get(&d).map_or(&[][..], |s| &s.generics.params);
        let whole = if let ExprKind::Intrinsic { targs, .. } | ExprKind::Const(_, targs) = k { targs } else { &[] };
        let open = whole.iter().filter(|a| a.has(flags::INFER)).copied();
        args.iter().zip(params).filter(|(a, p)| a.has(flags::INFER) && p.kind != GenericKind::Errors).map(|(a, _)| *a).chain(open)
    }
    fn check_given(&mut self) {
        for (v, span) in std::mem::take(&mut self.given) {
            let t = self.body.exprs[v].ty;
            if t.has(flags::ERROR) || self.is_copy(t) || self.is_a_part_of_an_unnamed_item(v) {
                continue;
            }
            let src = self.cx.sm.text(span);
            let short = if src.len() < 30 && !src.contains('\n') { src } else { ".." };
            let shown = self.show(t);
            let copies = self.has_copies(t);
            let d = if self.owns_place(v) {
                let d = Diag::error("E0205", span, format!("`{shown}` is not copyable: write `move {short}` to hand it over")).insert_before(span, "move ");
                if copies { d.note(format!("or `{short}.clone()` to keep the original")) } else if self.body.exprs.iter().any(|x| matches!(x.kind, ExprKind::Array(l) if self.body.expr_lists[l].contains(&v))) { d.note(format!("there is only one of it: a list that only shows it says so with its type, `let shown: Vec<view {shown}> = [..]`")) } else { d.note("there is only one of it: whoever only uses it takes it as a plain argument or as a `view`") }
            } else {
                let d = Diag::error("E0205", span, format!("`{shown}` is not copyable, and it is only borrowed here"));
                match self.body.exprs[v].kind {
                    ExprKind::Local(l) if self.body.locals[l].kind == LocalKind::Borrow => d.label(self.body.locals[l].span, format!("`{short}` borrows the value it is bound to; bind it with `move` to own it")),
                    ExprKind::Local(l) if self.body.locals[l].kind == LocalKind::Param(Mode::Read) => d.label(self.body.locals[l].span, format!("to take it over declare the parameter `move {short}: ..`; the caller writes `move` too")),
                    _ => d,
                }
                .note(if copies { format!("use it in place, or `{short}.clone()` it to get a value of your own") } else { "there is only one of it: use it in place, or keep a `view` of it".into() })
            };
            self.diags.push(d);
        }
    }
    fn owns_place(&self, v: ExprId) -> bool {
        match self.body.exprs[v].kind {
            ExprKind::Field(b, _) => self.owns_place(b),
            ExprKind::Local(l) => matches!(self.body.locals[l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)) && !matches!(self.body.locals[l].ty.kind(), TyKind::View(_)),
            _ => false,
        }
    }

    fn final_ty(&mut self, t: Ty) -> Ty {
        if is_final(t) {
            return t;
        }
        let t = self.zonk(t);
        if matches!(t.kind(), TyKind::ErrorSet(_)) { self.errors_in(t) } else { self.normalize(t) }
    }
    pub fn final_tys(&mut self, ts: Tys) -> Tys {
        if are_final(ts) { ts } else { intern_tys(&ts.iter().map(|t| self.final_ty(*t)).collect::<Vec<_>>()) }
    }
    fn final_target(&mut self, method: DefId, args: Tys) -> Option<(DefId, Tys)> {
        let tr = self.cx.p.defs[method].parent;
        let n = self.cx.p.traits.get(&tr)?.generics.params.len();
        match self.select(args[0], TraitRef { def: tr, args: intern_tys(&args[1..n]) }) {
            Sel::Impl(d, iargs) => {
                let im = &self.cx.p.impls[&d];
                Some(match im.methods.get(&self.cx.name(method)) {
                    Some(m) if self.takes_what_is_declared(*m, method) => {
                        let mut v = iargs;
                        v.extend_from_slice(&args[n..]);
                        (*m, intern_tys(&v))
                    }
                    _ => (method, args),
                })
            }
            Sel::Builtin if self.cx.p.fns.get(&method).is_some_and(|f| f.has_body) => Some((method, args)),
            _ => None,
        }
    }
    fn final_callee(&mut self, c: Callee) -> Callee {
        match c {
            Callee::Fn { def, args } => Callee::Fn { def, args: self.final_tys(args) },
            Callee::Trait { method, self_ty, args } => {
                let args = self.final_tys(args);
                match self.final_target(method, args) {
                    Some((def, args)) => Callee::Fn { def, args },
                    None => Callee::Trait { method, self_ty: self.final_ty(self_ty), args },
                }
            }
            Callee::Service { service, method, args } => Callee::Service { service: self.final_ty(service), method, args: self.final_tys(args) },
            Callee::Value(_) => c,
        }
    }

    fn close_those_without_an_end(&mut self) {
        for i in 0..self.body.closures.len() {
            let (ret, body) = (self.body.closures[ClosureId(i as u32)].ret, self.body.closures[ClosureId(i as u32)].body);
            if body.is_some() && self.shallow_ty(body) == Ty::NEVER && matches!(self.s.infer.shallow(ret).kind(), TyKind::Infer(_)) {
                self.s.infer.unify(ret, Ty::NEVER);
            }
        }
    }
    fn zonk_body(&mut self) {
        for i in 0..self.body.exprs.len() {
            let id = ExprId(i as u32);
            let x = &self.body.exprs[id];
            if is_final(x.ty) && !self.s.infer.is_outgrown() {
                match x.kind {
                    ExprKind::Int(n) if matches!(x.ty.kind(), TyKind::Int(t) if (int_min(t)..=int_max(t)).contains(&n)) => continue,
                    ExprKind::Call { callee: Callee::Fn { args, .. }, fails, .. } if is_final(fails) && are_final(args) => continue,
                    ExprKind::Unary(..) | ExprKind::Binary(..) | ExprKind::AssignOp { .. } => {
                        self.check_settled(x.kind, x.span);
                        continue;
                    }
                    ExprKind::Int(_) | ExprKind::Float(_) | ExprKind::Call { .. } | ExprKind::Intrinsic { .. } | ExprKind::Const(..) | ExprKind::FnItem(..) | ExprKind::Repeat(..) | ExprKind::Fail { .. } | ExprKind::For { .. } => {}
                    _ => continue,
                }
            }
            let x = *x;
            let mut ty = self.final_ty(x.ty);
            if self.s.infer.outgrown() {
                ty = self.too_large(x.span);
            }
            let kind = match x.kind {
                ExprKind::Int(n) => match ty.kind() {
                    TyKind::Float(f) => ExprKind::Float(if f == FloatTy::F32 { (n as f32) as f64 } else { f.nearest(n as f64) }.to_bits()),
                    TyKind::Int(t) => {
                        if !(int_min(t)..=int_max(t)).contains(&n) {
                            self.diags.push(Diag::error("E0222", x.span, format!("`{n}` does not fit in `{}`, which holds {} to {}", t.name(), int_min(t), int_max(t))));
                        }
                        x.kind
                    }
                    _ => x.kind,
                },
                ExprKind::Float(bits) if matches!(ty, Ty::F32 | Ty::F16) => {
                    let v = f64::from_bits(bits);
                    let noted = self.singles.get(&id).copied().unwrap_or((v.abs() as f32).to_bits());
                    ExprKind::Float(literal_as(ty, v.abs(), noted).copysign(v).to_bits())
                }
                ExprKind::Call { callee, args, fails, jumps } => ExprKind::Call { callee: self.final_callee(callee), args, fails: self.final_ty(fails), jumps },
                ExprKind::Intrinsic { op, targs, args } => ExprKind::Intrinsic { op, targs: self.final_tys(targs), args },
                ExprKind::Const(d, args) => {
                    let args = self.final_tys(args);
                    let (d, args) = self.final_target(d, args).unwrap_or((d, args));
                    ExprKind::Const(d, args)
                }
                ExprKind::FnItem(d, args) => ExprKind::FnItem(d, self.final_tys(args)),
                ExprKind::Repeat(e, n) => ExprKind::Repeat(e, self.final_ty(n)),
                ExprKind::Fail { value, set } => ExprKind::Fail { value, set: self.final_ty(set) },
                ExprKind::For { id, pat, iter, source: IterSource::Next { method, args }, mode, invariants, body } => {
                    let args = self.final_tys(args);
                    let (method, args) = if self.cx.p.defs[self.cx.p.defs[method].parent].kind == DefKind::Trait { self.final_target(method, args).unwrap_or((method, args)) } else { (method, args) };
                    ExprKind::For { id, pat, iter, source: IterSource::Next { method, args }, mode, invariants, body }
                }
                k => k,
            };
            self.body.exprs[id] = Expr { kind, ty, span: x.span };
            self.check_settled(kind, x.span);
        }
        for i in 0..self.body.locals.len() {
            let l = LocalId(i as u32);
            let t = self.final_ty(self.body.locals[l].ty);
            let copy = self.body.locals[l].kind == LocalKind::Borrow && (!self.looked_at.contains(&l) || matches!(t.kind(), TyKind::View(_))) && self.is_copy(t);
            let l = &mut self.body.locals[l];
            l.ty = t;
            if copy {
                l.kind = LocalKind::Var;
            }
        }
        for i in 0..self.body.pats.len() {
            let p = PatId(i as u32);
            let q = self.body.pats[p];
            let ty = self.final_ty(q.ty);
            let kind = match q.kind {
                PatKind::ErrorCase { ty, pat } => PatKind::ErrorCase { ty: self.final_ty(ty), pat },
                PatKind::IterSeq { items, next } => PatKind::IterSeq { items, next: self.final_callee(next) },
                k => k,
            };
            self.body.pats[p] = Pat { kind, ty, span: q.span };
        }
        self.check_kept_as_one_type();
        for i in 0..self.body.closures.len() {
            let c = ClosureId(i as u32);
            let (ret, needs, given, fails) = {
                let c = &self.body.closures[c];
                (c.ret, c.needs.clone(), c.given.clone(), c.fails.clone())
            };
            let ret = self.final_ty(ret);
            let needs = needs.into_iter().map(|t| self.final_ty(t)).collect();
            let given = given.into_iter().map(|(t, l)| (self.final_ty(t), l)).collect();
            let mut flat = vec![];
            for f in fails {
                match self.final_ty(f).kind() {
                    TyKind::ErrorSet(ts) => flat.extend_from_slice(ts),
                    _ => flat.push(self.final_ty(f)),
                }
            }
            let c = &mut self.body.closures[c];
            c.ret = ret;
            c.needs = needs;
            c.given = given;
            c.fails = if let TyKind::ErrorSet(all) = Ty::error_set(&flat).kind() { all.to_vec() } else { vec![] };
        }
        for i in 0..self.body.stmts.raw.len() {
            if let StmtKind::Provide { service, handler, value } = self.body.stmts.raw[i].kind {
                self.body.stmts.raw[i].kind = StmtKind::Provide { service: self.final_ty(service), handler, value };
            }
        }
        self.resolve_interps();
        if let Some(h) = self.hidden {
            self.hidden = Some(self.final_ty(h));
        }
    }

    fn resolve_interps(&mut self) {
        let method = |tr: DefId, name: Symbol| self.cx.p.traits.get(&tr).and_then(|t| t.methods.iter().find(|m| m.0 == name)).map_or(DefId::NONE, |m| m.1);
        let (display, debug) = (self.cx.lang.display, self.cx.lang.debug);
        let (plain, with, shown) = (method(display, sym::FMT), method(display, sym::FMT_WITH), method(debug, sym::DEBUG_FN));
        for e in std::mem::take(&mut self.interps) {
            let ExprKind::Interp { parts, .. } = self.body.exprs[e].kind else { continue };
            for i in parts.range() {
                let InterpPart::Expr { value, spec, .. } = self.body.interp.raw[i] else { continue };
                let x = self.body.exprs[value];
                if x.ty.has(flags::ERROR) || x.ty == Ty::NEVER {
                    continue;
                }
                let is_number = matches!(x.ty.kind(), TyKind::Int(_) | TyKind::Float(_));
                let is_debug = format_spec(spec.as_str()).is_some_and(spec_is_debug) && !(is_number && spec.as_str() != "?");
                let (tr, m) = if is_debug { (debug, shown) } else { (display, if spec == sym::EMPTY { plain } else { with }) };
                if m.is_none() {
                    self.diags.push(Diag::error("E0199", x.span, "the standard library does not define `Display` and `Debug`"));
                    continue;
                }
                let args = intern_tys(&[x.ty]);
                let shown_as = match x.ty.kind() {
                    TyKind::ErrorSet(ts) if spec == sym::EMPTY || spec.as_str() == "?" => ts,
                    _ => args,
                };
                if let Some(&ty) = shown_as.iter().find(|t| matches!(self.select(**t, TraitRef { def: tr, args: &[] }), Sel::None)) {
                    let d = Diag::error("E0240", x.span, format!("`{}` cannot be shown as text: it does not implement `{}`", self.show(ty), self.cx.name(tr)));
                    let d = match ty.kind() {
                        TyKind::Param(_, p) => d.note(format!("add the bound `{p}: {}`", self.cx.name(tr))),
                        TyKind::Any(_) => d.note(format!("write `{} + {}` where the type is named", self.show(ty), self.cx.name(tr))),
                        _ if is_debug => self.suggest_derive(d, ty, tr),
                        _ if matches!(self.select(ty, TraitRef { def: debug, args: &[] }), Sel::None) && self.lacking(ty, tr).is_none() => d,
                        k => match self.lacking(ty, tr) {
                            Some(a) if matches!(k, TyKind::Adt(d2, _) if d2 == a) => d.note(format!("write `{}`, or use the format `{{..:?}}`", crate::print::head_of_impl(&self.cx.p, "Display", a))),
                            _ if spec == sym::EMPTY => d.note("use the format `{..:?}`").insert_after(x.span, ":?"),
                            _ => d.note("use the format `{..:?}`"),
                        },
                    };
                    self.diags.push(d);
                    continue;
                }
                let method = self.final_callee(Callee::Trait { method: m, self_ty: x.ty, args });
                self.body.interp.raw[i] = InterpPart::Expr { value, spec, method };
            }
        }
    }

    fn know_constants_in_patterns(&mut self) {
        let mut named: Vec<ExprId> = vec![];
        for p in self.body.pats.iter() {
            match p.kind {
                PatKind::Lit(e) => named.push(e),
                PatKind::Range { lo, hi, .. } => named.extend([lo, hi].into_iter().filter(|e| e.is_some())),
                _ => {}
            }
        }
        for e in named {
            let x = self.body.exprs[e];
            let ExprKind::Const(d, []) = x.kind else { continue };
            let Some(n) = self.cx.constant_in_a_pattern(d, x.span, x.ty) else { continue };
            self.body.exprs[e].kind = match x.ty.kind() {
                TyKind::Bool => ExprKind::Bool(n != 0),
                TyKind::Char => ExprKind::Char(n as u32),
                _ => ExprKind::Int(n),
            };
        }
    }

    fn cover(&mut self) {
        let work = std::mem::take(&mut self.coverage);
        let mut out = vec![];
        for c in work {
            let ty = self.final_ty(c.ty);
            if ty.has(flags::ERROR) {
                continue;
            }
            let mut v = Coverer::new(&self.cx.p, &self.body);
            match c.kind {
                CoverKind::Arms(arms) => {
                    let arms = &self.body.arms[arms];
                    if arms.iter().any(|a| self.has_error(a.pat)) {
                        continue;
                    }
                    let (gap, dead) = v.arms(arms, ty);
                    match gap {
                        Gap::None => {}
                        Gap::Witness(w) => {
                            let shown = w.iter().take(MOST_NAMED).map(|w| format!("`{w}`")).collect::<Vec<_>>().join(", ");
                            let (more, verb, them) = match w.len() {
                                1 => (String::new(), "is", "it"),
                                n if n > MOST_NAMED => (format!(" and {} more", n - MOST_NAMED), "are", "them"),
                                _ => (String::new(), "are", "them"),
                            };
                            out.push(Diag::error("E0250", c.span, format!("not every case is handled: {shown}{more} {verb} missing")).note(format!("add an arm for {them}, or `_ => ..` for everything else")))
                        }
                        Gap::TooComplex => out.push(Diag::error("E0251", c.span, "these patterns are too complex to check; add a final `_` arm")),
                    }
                    for i in dead.into_iter().filter(|i| !self.body.pats[arms[*i].pat].span.is_made()) {
                        out.push(Diag::warning("W0250", self.body.pats[arms[i].pat].span, "this arm can never match: the arms before it handle every such value"));
                    }
                }
                CoverKind::Irrefutable(p, place) => {
                    if self.has_error(p) {
                        continue;
                    }
                    match v.refutation(p) {
                        Gap::None => {}
                        Gap::Witness(w) => out.push(Diag::error("E0252", c.span, format!("{place} needs a pattern which always matches, but `{}` is not covered", w[0]))),
                        Gap::TooComplex => out.push(Diag::error("E0251", c.span, format!("this pattern is too complex to check, and {place} needs one which always matches; use `match` with a final `_` arm"))),
                    }
                }
            }
        }
        self.diags.extend(out);
    }
    fn has_error(&self, p: PatId) -> bool {
        if p.is_none() {
            return false;
        }
        let b = &self.body;
        match b.pats[p].kind {
            PatKind::Error => true,
            PatKind::Bind { sub, .. } => self.has_error(sub),
            PatKind::Lit(e) => matches!(b.exprs[e].kind, ExprKind::Error),
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().any(|f| self.has_error(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) => b.pat_lists[l].iter().any(|p| self.has_error(*p)),
            PatKind::ErrorCase { pat, .. } => self.has_error(pat),
            PatKind::Seq { before, after, rest, .. } => self.has_error(rest) || b.pat_lists[before].iter().chain(&b.pat_lists[after]).any(|p| self.has_error(*p)),
            _ => false,
        }
    }

    pub fn references(&self) -> Vec<DefId> {
        let mut out = vec![];
        let mut callee = |c: Callee| match c {
            Callee::Fn { def, .. } => out.push(def),
            Callee::Trait { method, .. } => out.push(method),
            Callee::Service { method, .. } => out.push(method),
            Callee::Value(_) => {}
        };
        for x in self.body.exprs.iter() {
            match x.kind {
                ExprKind::Call { callee: c, .. } => callee(c),
                ExprKind::Const(d, _) | ExprKind::FnItem(d, _) => callee(Callee::Fn { def: d, args: &[] }),
                ExprKind::Propagate { map: ErrorMap::From { def, args }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, args }, .. } => callee(Callee::Fn { def, args }),
                ExprKind::For { source: IterSource::Next { method, args }, .. } => callee(Callee::Fn { def: method, args }),
                _ => {}
            }
        }
        for p in &self.body.interp.raw {
            if let InterpPart::Expr { method, .. } = p
                && !matches!(method, Callee::Trait { method: DefId::NONE, .. })
            {
                callee(*method);
            }
        }
        for p in self.body.pats.iter() {
            if let PatKind::IterSeq { next, .. } = p.kind {
                callee(next);
            }
        }
        for h in &self.handlers {
            out.extend(self.cx.p.impls[h].methods.values());
        }
        out.sort();
        out.dedup();
        out
    }
}
