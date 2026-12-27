use super::exhaust::{Coverer, Gap};
use super::expr::MEASURE;
use super::select::Sel;
use super::*;
use dream_ast::{ExprKind as E, StmtKind as S};
use dream_base::List;

impl<'a> Fcx<'a> {
    pub fn to_unit(&mut self, v: ExprId) -> ExprId {
        let t = self.shallow_ty(v);
        if t == Ty::UNIT || t == Ty::NEVER || t == Ty::ERROR {
            return v;
        }
        if t.has(flags::INFER) && !matches!(t.kind(), TyKind::Fn(_)) {
            self.dropped.push(t);
        }
        let span = self.span_of(v);
        let stmts = self.body.stmts.extend([Stmt { kind: StmtKind::Expr(v), span }]);
        self.push(ExprKind::Block { stmts, tail: ExprId::NONE }, Ty::UNIT, span)
    }
    pub fn discard(&mut self, e: ast::ExprId) -> ExprId {
        let v = self.expr(e, Ty::UNIT);
        self.to_unit(v)
    }
    fn is_statement_like(&self, e: ast::ExprId) -> bool {
        matches!(self.ast.exprs[e].kind, E::If { .. } | E::Match { .. } | E::Block { .. } | E::Catch { .. } | E::Else { .. } | E::Loop { .. })
    }

    pub fn block(&mut self, e: ast::ExprId, stmts: List<ast::Stmt>, tail: ast::ExprId, want: Ty, exact: bool, span: Span) -> ExprId {
        let scope = self.scope;
        if let Some(s) = self.block_scopes.get(&e) {
            self.scope = *s;
        }
        let r = self.steps(&self.ast.stmts[stmts], tail, want, exact, span);
        self.scope = scope;
        r
    }
    fn steps(&mut self, stmts: &[ast::Stmt], tail: ast::ExprId, want: Ty, exact: bool, span: Span) -> ExprId {
        let mark = self.undo.len();
        let services = self.services.len();
        let lends = std::mem::take(&mut self.lends);
        let mut out = vec![];
        let mut diverges = false;
        for s in stmts {
            let (from, text) = (out.len(), (self.open_text.len(), self.yields));
            self.stmt(s, &mut out);
            self.end_text(text);
            diverges |= out[from..].iter().any(|s| self.stmt_diverges(s));
        }
        let mut t = NO;
        let mut end = ExprId::NONE;
        if tail.is_some() {
            let text = (self.open_text.len(), self.yields);
            if want != NO && self.s.infer.shallow(want) == Ty::UNIT {
                end = self.discard(tail);
            } else if exact {
                end = self.expr_to(tail, want);
            } else {
                self.lends = lends && self.chooses(tail);
                end = self.expr(tail, want);
            }
            t = self.shallow_ty(end);
            if t == Ty::UNIT {
                self.end_text(text);
            }
        }
        self.unbind(mark);
        self.leave_services(services);
        let ty = if diverges {
            Ty::NEVER
        } else if end.is_some() {
            t
        } else {
            Ty::UNIT
        };
        let stmts = self.body.stmts.extend(out);
        self.push(ExprKind::Block { stmts, tail: end }, ty, span)
    }
    fn place_to_name(&mut self, init: ast::ExprId, want: Ty) -> ExprId {
        let v = self.expr(init, want);
        self.settle();
        let v = self.to_change(v);
        let v = if want == NO { self.cell_behind(v).unwrap_or(v) } else { v };
        let v = match want {
            NO => v,
            _ if matches!(want.kind(), TyKind::MutRef(_)) => self.coerce(v, want),
            _ => {
                let v = self.lent_place(v);
                self.lend_mut(v, want, false)
            }
        };
        let v = self.lent_place(v);
        if self.shallow_ty(v) == Ty::ERROR || self.names_a_place(v) {
            return v;
        }
        self.diags.push(Diag::error("E0208", self.span_of(v), "after `mut` stands a place: a variable, a field, an element, or a call that gives a place back (`-> mut T`)").note("a value that is made here is named by `let name = ..`, or `var name = ..` when it changes"));
        self.error(self.span_of(v))
    }
    fn lent_place(&mut self, v: ExprId) -> ExprId {
        match self.shallow_ty(v).kind() {
            TyKind::MutRef(x) if !self.names_a_place(v) || matches!(self.body.exprs[v].kind, ExprKind::Intrinsic { .. }) => self.push(ExprKind::Coerce(Coercion::Through, v), x, self.span_of(v)),
            _ => v,
        }
    }
    fn copied_from_a_given_place(&mut self, pat: ast::PatId, init: ExprId, before: Span) -> ExprId {
        let ast::PatKind::Bind { name, sub: ast::PatId::NONE, .. } = self.ast.pats[pat].kind else { return init };
        let lent = self.lent_by_call(init);
        let TyKind::MutRef(what) = self.shallow_ty(lent).kind() else { return init };
        if self.is_place(lent) || matches!(self.s.infer.shallow(what).kind(), TyKind::Slice(_) | TyKind::Str) || what.is_lent_behind() {
            return init;
        }
        let from = self.body.exprs[init].span;
        let n = name.sym;
        self.diags.push(
            Diag::error("E0024", from, format!("this gives a place, of which `var {n}` would be a copy"))
                .note(format!("`let {n} = mut ..` changes what lies there; for a copy that changes on its own write its type: `var {n}: ..`"))
                .replace(before, format!("let {n} = mut ")),
        );
        self.error(from)
    }
    fn is_given_by_a_call(&self, init: ExprId) -> bool {
        let lent = self.lent_by_call(init);
        lent != init && !self.is_place(lent)
    }
    fn stmt_diverges(&self, s: &Stmt) -> bool {
        match s.kind {
            StmtKind::Expr(e) => self.body.exprs[e].ty == Ty::NEVER,
            StmtKind::Let { init, .. } => init.is_some() && self.diverging_init(init),
            _ => false,
        }
    }
    fn diverging_init(&self, e: ExprId) -> bool {
        let x = self.body.exprs[e];
        x.ty == Ty::NEVER || matches!(x.kind, ExprKind::Coerce(Coercion::NeverToAny, _))
    }

    pub fn stmt(&mut self, s: &ast::Stmt, out: &mut Vec<Stmt>) {
        let span = s.span;
        let kind = match s.kind {
            S::Item(_) => return,
            S::Expr(e) => {
                let v = if self.is_statement_like(e) { self.discard(e) } else { self.expr(e, NO) };
                StmtKind::Expr(v)
            }
            S::Ghost(e) => self.ghost_statement(e, span),
            S::Let { pat, mutable, ty, init, els, ghost: true, .. } => {
                let want = if ty.is_some() { self.lower_ty(ty) } else { NO };
                let named = init.is_some() && els.is_none() && matches!(self.ast.pats[pat].kind, ast::PatKind::Bind { sub: ast::PatId::NONE, .. });
                if !named {
                    self.diags.push(Diag::error("E0305", span, "a ghost variable has a name of its own and a value: `ghost let name = ..`"));
                }
                let v = if init.is_none() { self.error(span) } else { self.in_ghost(|f| if want == NO { f.expr(init, NO) } else { f.expr_to(init, want) }) };
                let init = if named { self.as_ghost(v) } else { self.error(span) };
                let t = self.body.exprs[init].ty;
                let p = self.let_pattern(pat, t, pat::By::Value, mutable);
                StmtKind::Let { pat: p, init, els: ExprId::NONE, mode: Mode::Move }
            }
            S::Let { pat, mutable, ty, init, els, ghost: false, place } => {
                let silent = crate::from::ends_of_silent_callback(self.ast, ty);
                if silent != [Span::NONE; 2] {
                    self.silent.push((self.ast.pats[pat].span, silent));
                }
                let want = if ty.is_some() { self.lower_ty(ty) } else { NO };
                if init.is_none() {
                    let t = if want == NO { self.s.infer.fresh(Kind::Any, self.ast.pats[pat].span) } else { want };
                    let p = self.let_pattern(pat, t, pat::By::Value, mutable);
                    out.push(Stmt { kind: StmtKind::Let { pat: p, init: ExprId::NONE, els: ExprId::NONE, mode: Mode::Move }, span });
                    return;
                }
                let init = if els.is_some() { self.without_conditions(pat, init) } else { init };
                let at = init;
                let mut els = els;
                let init = if place {
                    self.place_to_name(init, want)
                } else if els.is_some() && want == NO && matches!(self.ast.pats[pat].kind, ast::PatKind::Tuple(_)) {
                    let v = self.fallible(init, NO);
                    self.settle();
                    let t = self.shallow_ty(v);
                    if self.fails_of(v).is_some() || self.is_lang(t, self.cx.lang.option) || self.is_lang(t, self.cx.lang.result) {
                        self.else_on(v, std::mem::replace(&mut els, ast::ExprId::NONE), NO, span)
                    } else {
                        v
                    }
                } else if want == NO {
                    self.expr(init, NO)
                } else {
                    self.expr_to(init, want)
                };
                let init = if mutable && (want == NO || matches!(want.kind(), TyKind::MutRef(_))) { self.copied_from_a_given_place(pat, init, Span::new(span.lo, self.ast.exprs[at].span.lo)) } else { init };
                let borrows = !mutable && self.is_place(init) && !matches!(self.ast.exprs[at].kind, E::Move(_));
                let by = if place { pat::By::Mut } else if borrows { pat::By::Borrow } else { pat::By::Value };
                if !borrows {
                    self.hand_over(at, init);
                }
                let t = if want == NO || place { self.shallow_ty(init) } else { want };
                let els = if els.is_some() {
                    let b = self.expr(els, NO);
                    let tb = self.shallow_ty(b);
                    if tb != Ty::NEVER && tb != Ty::ERROR {
                        self.diags.push(Diag::error("E0243", self.ast.exprs[els].span, "the `else` block of a `let` must leave the function or the loop").note("end it with `return`, `fail`, `break` or `continue`"));
                    }
                    b
                } else {
                    ExprId::NONE
                };
                let mut p = self.let_pattern(pat, t, by, mutable);
                if matches!((self.body.pats[p].kind, self.body.exprs[init].kind), (PatKind::Wild, ExprKind::Closure(_))) {
                    let local = self.unnamed_local(t, self.ast.pats[pat].span);
                    p = self.mkp(PatKind::Bind { local, sub: PatId::NONE }, t, self.ast.pats[pat].span);
                }
                if els.is_none() {
                    self.coverage.push(Coverage { kind: CoverKind::Irrefutable(p, "`let` without `else`"), span: self.ast.pats[pat].span, ty: t });
                }
                if borrows
                    && want != NO
                    && matches!(want.kind(), TyKind::View(_))
                    && let PatKind::Bind { local, .. } = self.body.pats[p].kind
                {
                    self.looked_at.push(local);
                }
                if borrows && !place && want == NO && els.is_none()
                    && let PatKind::Bind { local, sub: PatId::NONE } = self.body.pats[p].kind
                    && self.is_given_by_a_call(init)
                {
                    self.body.copies.push(CopyAt { local, from: init, at: Span::new(span.lo, self.ast.exprs[at].span.lo), has_name: false, uses_at: Span::NONE, uses: sym::EMPTY });
                }
                let mode = if place || borrows && (self.body.lends(p) || els.is_some() && self.body.steps(p)) {
                    Mode::Mut
                } else if borrows {
                    Mode::Read
                } else {
                    Mode::Move
                };
                StmtKind::Let { pat: p, init, els, mode }
            }
            S::Provide { service, value } => {
                let Some(k) = self.provide(service, value) else { return };
                k
            }
            S::Defer(e) => {
                let within = Some(self.loops.len());
                let outer = std::mem::replace(&mut self.frames.last_mut().unwrap().defer, within);
                let v = self.discard(e);
                self.frames.last_mut().unwrap().defer = outer;
                StmtKind::Defer(v)
            }
            S::Assert { cond, by } | S::Step { goal: cond, by } => {
                self.asserting = !self.spec;
                let c = self.claim(cond);
                self.asserting = false;
                let by = if by.is_some() {
                    let mark = self.undo.len();
                    for l in self.body.stated_of(c) {
                        let name = self.body.locals[l].name;
                        if name != sym::EMPTY {
                            self.bind(name, l);
                        }
                    }
                    let by = self.lemma(by);
                    self.unbind(mark);
                    by
                } else {
                    ExprId::NONE
                };
                StmtKind::Assert { cond: c, by }
            }
            S::Assume(c) => StmtKind::Assume(self.claim(c)),
            S::Expect(c) => {
                if self.cx.p.defs[self.owner].kind != DefKind::Test && !self.frames.is_empty() && self.cx.p.fns.get(&self.owner).is_some_and(|f| f.flavor == FnFlavor::Ghost) {
                    self.diags.push(Diag::error("E0305", span, "`expect` cannot be used in a ghost function"));
                }
                StmtKind::Expect(self.cond(c))
            }
        };
        out.push(Stmt { kind, span });
    }
    fn without_conditions(&mut self, pat: ast::PatId, init: ast::ExprId) -> ast::ExprId {
        if !matches!(self.ast.pats[pat].kind, ast::PatKind::Path(_) | ast::PatKind::TupleVariant { .. } | ast::PatKind::Record { .. } | ast::PatKind::Tuple(_)) {
            return init;
        }
        let mut value = init;
        while let E::Binary(ast::BinOp::And, x, _) = self.ast.exprs[value].kind {
            value = x;
        }
        if value == init {
            return init;
        }
        let (left, whole) = (self.ast.exprs[value].span, self.ast.exprs[init].span);
        let rest = Span { lo: left.hi, ..whole };
        let text = |s: Span| self.cx.sm.text(s).trim();
        let (shape, first, more) = (text(self.ast.pats[pat].span), text(left), text(rest).trim_start_matches("&&").trim_start());
        let one_name = match self.ast.pats[pat].kind {
            ast::PatKind::TupleVariant { pats, .. } => match self.ast.pat_lists[pats] {
                [p] => match self.ast.pats[p].kind {
                    ast::PatKind::Bind { name, .. } => Some(name.sym),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        let d = Diag::error("E0200", rest, "a `let` with a pattern takes one value, and no further condition");
        let d = match one_name {
            _ if [shape, first, more].iter().any(|t| t.len() > 60 || t.contains('\n')) => d.note("test the condition in an `if` of its own after the `let`, or as the guard of a `match`"),
            Some(name) => d.note(format!("write `let {name} = match {first} {{ {shape} if {more} => {name}, _ => return .. }}`, or test `{more}` in an `if` of its own after the `let`")),
            None => d.note(format!("write `let {shape} = {first} else {{ .. }}` and test `{more}` in an `if` of its own after it")),
        };
        self.diags.push(d);
        value
    }
    fn claim(&mut self, e: ast::ExprId) -> ExprId {
        let old = std::mem::replace(&mut self.old_ok, true);
        let r = self.contract(e);
        self.old_ok = old;
        r
    }
    pub fn lemma(&mut self, by: ast::ExprId) -> ExprId {
        let old = std::mem::replace(&mut self.old_ok, true);
        let b = self.in_spec(false, |f| f.expr(by, NO));
        self.old_ok = old;
        self.check_lemma(b);
        b
    }
    fn let_pattern(&mut self, pat: ast::PatId, t: Ty, by: pat::By, mutable: bool) -> PatId {
        let from = self.body.locals.len();
        let p = self.pattern(pat, t, by);
        if mutable {
            self.body.locals.raw[from..].iter_mut().for_each(|l| l.mutable = true);
        }
        p
    }

    fn provide(&mut self, service: ast::TyId, value: ast::ExprId) -> Option<StmtKind> {
        let env = self.env();
        let s = self.cx.lower_service(self.ast, env, service, &mut Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) });
        self.handler_value = value;
        let v = self.expr(value, NO);
        self.settle();
        self.provided(s, v)
    }
    pub fn within_its_call(&mut self, body: ExprId) -> ExprId {
        let service = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        let def = self.cx.lang.c_region;
        let (t, span) = (self.cx.p.fns[&def].ret, item_span(self.cx, self.owner));
        let arena = self.push(ExprKind::Call { callee: Callee::Fn { def, args: &[] }, args: List::EMPTY, fails: self.no_fails, jumps: false }, t, span);
        let Some(kind) = self.provided(service, arena) else { return body };
        let stmts = self.body.stmts.extend([Stmt { kind, span }]);
        let e = self.body.exprs[body];
        self.push(ExprKind::Block { stmts, tail: body }, e.ty, e.span)
    }
    fn provided(&mut self, s: Ty, v: ExprId) -> Option<StmtKind> {
        let t = self.shallow_ty(v);
        let vspan = self.span_of(v);
        let handler = self.local(sym::EMPTY, t, true, LocalKind::Var, vspan);
        let TyKind::Service(d, args) = s.kind() else { return None };
        let mut stands_alone = false;
        if t != Ty::ERROR {
            match self.select(t, TraitRef { def: d, args }) {
                Sel::Impl(im, iargs) => {
                    self.handlers.push(im);
                    let mut releases = vec![];
                    let release = self.cx.lang.release;
                    if release.is_some()
                        && let Sel::Impl(r, rargs) = self.select(t, TraitRef { def: release, args: &[] })
                    {
                        self.handlers.push(r);
                        for m in self.cx.p.impls[&r].methods.values().copied() {
                            releases.extend(self.cx.p.fns.get(&m).into_iter().flat_map(|f| &f.needs).map(|n| (m, n.subst(&rargs))));
                        }
                    }
                    let mut methods: Vec<DefId> = self.cx.p.impls[&im].methods.values().copied().collect();
                    methods.sort();
                    stands_alone = releases.is_empty();
                    for m in methods {
                        let Some(sig) = self.cx.p.fns.get(&m) else { continue };
                        let declared = self.cx.p.services[&d].methods.iter().find(|x| x.0 == self.cx.p.defs[m].name);
                        let by_caller: Vec<Ty> = declared.map_or(vec![], |x| self.cx.p.fns[&x.1].needs.iter().map(|n| n.subst(args)).collect());
                        for n in &sig.needs {
                            let n = n.subst(&iargs);
                            if !by_caller.contains(&n) {
                                stands_alone = false;
                                self.use_service(n, vspan, Some(m));
                            }
                        }
                    }
                    for (m, n) in releases {
                        self.use_service(n, vspan, Some(m));
                    }
                }
                Sel::Unknown => self.diags.push(Diag::error("E0201", vspan, "the type of this handler must be known here")),
                _ => {
                    let name = self.show(s);
                    self.diags.push(Diag::error("E0306", vspan, format!("`{}` does not handle the service `{name}`", self.show(t))).note(format!("write `impl {name} for {} {{ .. }}`", self.show(t))));
                }
            }
        }
        self.provides.push((self.services.len(), Some(t).filter(|_| stands_alone)));
        self.services.push(s);
        Some(StmtKind::Provide { service: s, handler, value: v })
    }

    pub fn if_expr(&mut self, cond: ast::ExprId, then: ast::ExprId, els: ast::ExprId, want: Ty, span: Span) -> ExprId {
        let mark = self.undo.len();
        let lends = std::mem::take(&mut self.lends);
        let c = self.cond(cond);
        if els.is_none() {
            let t = self.discard(then);
            self.unbind(mark);
            return self.push(ExprKind::If { cond: c, then: t, els: ExprId::NONE }, Ty::UNIT, span);
        }
        let mut j = Join::new(self, want, lends);
        let a = j.add(self, then);
        self.unbind(mark);
        let b = j.add(self, els);
        let mut ids = [a, b];
        let ty = j.finish(self, &mut ids);
        self.push(ExprKind::If { cond: c, then: ids[0], els: ids[1] }, ty, span)
    }

    pub fn match_expr(&mut self, scrut: ast::ExprId, mode: ast::Mode, arms: List<ast::Arm>, want: Ty, span: Span) -> ExprId {
        let lends = std::mem::take(&mut self.lends);
        let mode = if self.is_handed_over(scrut) { Mode::Move } else { crate::types::mode(mode) };
        let v = if mode == Mode::Read { self.matched(scrut) } else { self.expr(scrut, NO) };
        let v = if mode == Mode::Mut { self.to_change(v) } else { v };
        self.settle();
        let v = self.opened(v, mode);
        let t = self.shallow_ty(v);
        let by = self.scrutinee(v, mode);
        let changes = mode == Mode::Read && self.is_lent_to_an_operator(v) && self.ast.arms[arms].iter().any(|a| self.binds_to_change(a.pat));
        let (arms, mut ty) = self.arms(arms, t, by, want, None, lends);
        if t == Ty::NEVER {
            ty = Ty::NEVER;
        }
        self.coverage.push(Coverage { kind: CoverKind::Arms(arms), span: self.span_of(v), ty: t });
        if changes {
            self.diags.push(self.stays_as_it_is(v));
        }
        let steps = mode == Mode::Read && self.is_place(v) && self.body.arms[arms].iter().any(|a| self.body.steps(a.pat) || self.body.lends(a.pat));
        self.push(ExprKind::Match { scrut: v, mode: if steps { Mode::Mut } else { mode }, arms }, ty, span)
    }
    pub fn arms(&mut self, arms: List<ast::Arm>, t: Ty, by: pat::By, want: Ty, first: Option<ExprId>, lends: bool) -> (List<Arm>, Ty) {
        let mut j = Join::new(self, want, lends);
        if let Some(v) = first {
            let t = self.shallow_ty(v);
            if want == NO || self.s.infer.shallow(want) != Ty::UNIT {
                j.start(self, t);
            }
        }
        let mut out: Vec<Arm> = Vec::with_capacity(arms.len());
        let mut ids = self.take_ids();
        for a in &self.ast.arms[arms] {
            let mark = self.undo.len();
            let pat = match self.only_error_left(a.pat, t, &out) {
                Some(one) => {
                    let pat = self.pattern(a.pat, one, by);
                    self.body.pats.push(Pat { kind: PatKind::ErrorCase { ty: one, pat }, ty: t, span: self.ast.pats[a.pat].span })
                }
                None => self.pattern(a.pat, t, by),
            };
            let guard = if a.guard.is_some() { self.cond(a.guard) } else { ExprId::NONE };
            ids.push(j.add(self, a.body));
            self.unbind(mark);
            out.push(Arm { pat, guard, body: ExprId::NONE });
        }
        let mut ty = j.finish(self, &mut ids);
        if let Some(v) = first
            && ty == Ty::NEVER
        {
            ty = if want != NO && self.s.infer.shallow(want) == Ty::UNIT { Ty::UNIT } else { self.shallow_ty(v) };
        }
        out.iter_mut().zip(&ids).for_each(|(a, b)| a.body = *b);
        self.give_ids(ids);
        (self.body.arms.extend(out), ty)
    }

    fn only_error_left(&self, p: ast::PatId, t: Ty, before: &[Arm]) -> Option<Ty> {
        let ast::PatKind::Bind { sub, .. } = self.ast.pats[p].kind else { return None };
        let TyKind::ErrorSet(set) = self.s.infer.shallow(t).kind() else { return None };
        let is_handled = |one: &Ty| {
            let arms: Vec<Arm> = before.iter().filter_map(|a| match self.body.pats[a.pat].kind {
                PatKind::ErrorCase { ty, pat } if ty == *one => Some(Arm { pat, ..*a }),
                _ => None,
            }).collect();
            !arms.is_empty() && matches!(Coverer::new(&self.cx.p, &self.body).arms(&arms, *one).0, Gap::None)
        };
        let mut left = set.iter().filter(|one| !is_handled(one));
        match (left.next(), left.next()) {
            (Some(one), None) if set.len() > 1 && sub.is_none() => Some(*one),
            _ => None,
        }
    }

    pub fn begin_loop(&mut self, label: ast::Ident, want: Ty, takes_value: bool) -> LoopId {
        let id = LoopId(self.next_loop);
        self.next_loop += 1;
        let value = if takes_value && want != NO && self.s.infer.shallow(want) != Ty::UNIT && self.s.infer.kind(self.s.infer.shallow(want)).is_none() { want } else { NO };
        self.loops.push(LoopCx { id, label: label.sym, value, breaks: false, takes_value });
        id
    }
    pub fn in_defer(&self) -> bool {
        self.frames.last().is_some_and(|f| f.defer.is_some())
    }
    pub fn find_loop(&mut self, label: ast::Ident, span: Span, what: &str) -> Option<usize> {
        let base = self.frames.last().map_or(0, |f| f.loops_base);
        let i = self.loops.iter().rposition(|l| label.is_none() || l.label == label.sym);
        match i {
            Some(i) if self.frames.last().and_then(|f| f.defer).is_some_and(|inside| i >= base && i < inside) => {
                self.diags.push(Diag::error("E0302", span, format!("`{what}` cannot leave a `defer`")));
                None
            }
            Some(i) if i >= base => Some(i),
            Some(_) => {
                self.diags.push(Diag::error("E0244", span, format!("`{what}` cannot leave a callback")).note("return a value from the callback and act on it after the call"));
                None
            }
            None => {
                let d = if label.is_none() { Diag::error("E0244", span, format!("`{what}` outside of a loop")) } else { Diag::error("E0244", label.span, format!("there is no loop labelled `{}`", dream_base::written::base_name(label.sym))) };
                self.diags.push(d);
                None
            }
        }
    }
    pub fn break_expr(&mut self, label: ast::Ident, value: ast::ExprId, span: Span) -> ExprId {
        let Some(i) = self.find_loop(label, span, "break") else {
            return self.push(ExprKind::Error, Ty::NEVER, span);
        };
        let id = self.loops[i].id;
        let mut v = ExprId::NONE;
        if value.is_some() {
            if !self.loops[i].takes_value {
                self.diags.push(Diag::error("E0244", span, "only `loop` can give a value with `break`"));
            }
            let want = self.loops[i].value;
            v = if want == NO { self.expr(value, NO) } else { self.expr_to(value, want) };
            if want == NO {
                let t = self.shallow_ty(v);
                let (known, breaks) = (self.loops[i].value, self.loops[i].breaks);
                if known != NO {
                    v = self.coerce(v, known);
                } else {
                    if breaks && self.loops[i].takes_value {
                        self.mismatch(span, Ty::UNIT, t);
                    }
                    self.loops[i].value = t;
                }
            }
        } else if self.loops[i].breaks && self.loops[i].value != NO {
            let t = self.loops[i].value;
            self.mismatch(span, t, Ty::UNIT);
        } else {
            self.loops[i].value = NO;
        }
        self.loops[i].breaks = true;
        self.push(ExprKind::Break { id, value: v }, Ty::NEVER, span)
    }
    pub fn return_expr(&mut self, x: ast::ExprId, span: Span) -> ExprId {
        if self.in_defer() {
            self.diags.push(Diag::error("E0302", span, "`return` cannot leave a `defer`"));
        }
        let ret = self.frames.last().unwrap().ret;
        if ret == NO {
            self.diags.push(Diag::error("E0305", span, "`return` cannot leave a constant or a `comptime` expression"));
            if x.is_some() {
                self.expr(x, NO);
            }
            return self.push(ExprKind::Error, Ty::NEVER, span);
        }
        let in_closure = self.frames.last().unwrap().closure.is_some();
        let r = self.s.infer.shallow(ret);
        let v = if x.is_none() {
            if r != Ty::UNIT && !self.s.infer.unify(r, Ty::UNIT) {
                self.diags.push(Diag::error("E0200", span, format!("this function returns `{}`: `return` needs a value", self.show(r))));
            }
            ExprId::NONE
        } else if !in_closure && matches!(r.kind(), TyKind::Opaque(f, _) if f == self.owner) {
            let v = self.expr(x, NO);
            self.reveal(v)
        } else {
            self.expr_to(x, ret)
        };
        self.push(ExprKind::Return(v), Ty::NEVER, span)
    }

    pub fn loop_specs(&mut self, specs: List<ast::LoopSpec>) -> (List<ExprId>, List<ExprId>) {
        if specs.is_empty() {
            return (List::EMPTY, List::EMPTY);
        }
        let old = std::mem::replace(&mut self.old_ok, true);
        let (mut inv, mut dec) = (vec![], vec![]);
        for s in &self.ast.loop_specs[specs] {
            let mark = self.undo.len();
            match *s {
                ast::LoopSpec::Invariant(e) => inv.push(self.contract(e)),
                ast::LoopSpec::Decreases(e) => {
                    let measure = self.in_spec(false, |f| f.expr(e, NO));
                    self.settle();
                    let t = self.shallow_ty(measure);
                    let span = self.body.exprs[measure].span;
                    match self.s.infer.kind(t) {
                        Some(_) => self.counted.push((t, span, MEASURE)),
                        None => self.counts(t, span, MEASURE),
                    }
                    dec.push(measure);
                }
            }
            self.unbind(mark);
        }
        self.old_ok = old;
        (self.body.expr_lists.extend(inv), self.body.expr_lists.extend(dec))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn for_loop(&mut self, label: ast::Ident, pat: ast::PatId, iter: ast::ExprId, mode: ast::Mode, specs: List<ast::LoopSpec>, body: ast::ExprId, span: Span) -> ExprId {
        let mut v = self.expr(iter, NO);
        self.settle();
        let mut t = self.shallow_ty(v);
        let mut mode = if matches!(self.ast.exprs[iter].kind, E::Move(_)) { Mode::Move } else { crate::types::mode(mode) };
        let listed = match t.kind() {
            TyKind::Adt(d, [x]) if d == self.cx.lang.vec => Some(*x),
            TyKind::Array(x, _) => Some(x),
            _ => None,
        };
        if mode != Mode::Move && listed.is_some_and(|x| matches!(self.s.infer.shallow(x).kind(), TyKind::MutRef(_))) && !self.is_place(v) {
            mode = Mode::Move;
        }
        if let ast::PatKind::Bind { mode: ast::Mode::Mut, .. } = self.ast.pats[pat].kind
            && mode == Mode::Read
            && !matches!(self.ast.exprs[iter].kind, E::Range { .. })
            && !self.iterated(t).is_some_and(|x| matches!(self.s.infer.shallow(x).kind(), TyKind::MutRef(_)))
        {
            self.diags.push(Diag::error("E0205", self.ast.exprs[iter].span, "changing the elements needs exclusive access: write `mut` before the collection"));
            mode = Mode::Mut;
        }
        if mode == Mode::Mut {
            v = self.to_change(v);
            t = self.shallow_ty(v);
            let of = self.see_through(t);
            if matches!(of.kind(), TyKind::Adt(d, _) if d != self.cx.lang.vec)
                && self.iterated(of).is_none()
                && let Some(target) = self.inherent(of, Symbol::intern("iter_mut"))
                && self.cx.p.fns.get(&target.def).is_some_and(|f| f.has_self && f.params.len() == 1 && f.params[0].mode == Mode::Mut)
            {
                let at = self.ast.exprs[iter].span;
                self.check_visible(target.def, ast::Ident { sym: Symbol::intern("iter_mut"), span: at });
                v = self.call(target, Some(v), List::EMPTY, List::EMPTY, NO, at, at);
                self.settle();
                t = self.shallow_ty(v);
                mode = Mode::Read;
            }
        }
        let mut through = self.see_through(t);
        self.cause = self.ast.exprs[iter].span;
        if mode == Mode::Read
            && matches!(through.kind(), TyKind::Adt(d, _) if d != self.cx.lang.vec)
            && self.iterated(t).is_none()
            && let Some(target) = self.inherent(through, Symbol::intern("iter"))
            && self.cx.p.fns.get(&target.def).is_some_and(|f| f.has_self && f.params.len() == 1 && f.params[0].mode == Mode::Read)
        {
            let at = self.ast.exprs[iter].span;
            self.check_visible(target.def, ast::Ident { sym: Symbol::intern("iter"), span: at });
            v = self.call(target, Some(v), List::EMPTY, List::EMPTY, NO, at, at);
            self.settle();
            t = self.shallow_ty(v);
            through = self.see_through(t);
        }
        if mode == Mode::Move
            && matches!(t.kind(), TyKind::Adt(d, _) if d != self.cx.lang.vec)
            && self.iterated(t).is_none()
            && let Some(target) = self.inherent(t, Symbol::intern("into_iter"))
            && self.cx.p.fns.get(&target.def).is_some_and(|f| f.has_self && f.params.len() == 1 && f.params[0].mode == Mode::Move)
        {
            let at = self.ast.exprs[iter].span;
            self.check_visible(target.def, ast::Ident { sym: Symbol::intern("into_iter"), span: at });
            let sig = &self.cx.p.fns[&target.def];
            v = self.finish_call(target.def, target.trait_, sig, target.inst, &[v], vec![], at, at);
            self.settle();
            t = self.shallow_ty(v);
            through = self.see_through(t);
        }
        if self.is_lang(through, self.cx.lang.vec)
            && let Some(x) = self.as_view(v, t)
            && mode != Mode::Move
        {
            v = x;
            t = self.body.exprs[v].ty;
        } else if matches!(t.kind(), TyKind::MutRef(_)) || matches!(through.kind(), TyKind::Array(..)) {
            t = through;
        }
        let ispan = self.ast.exprs[iter].span;
        let by = match mode {
            Mode::Mut => pat::By::Mut,
            Mode::Move => pat::By::Value,
            Mode::Read => pat::By::Borrow,
        };
        let (source, item, by) = match t.kind() {
            TyKind::Error => (IterSource::Range, Ty::ERROR, by),
            TyKind::Slice(x) => (IterSource::Slice, x, by),
            TyKind::Array(x, _) => (IterSource::Array, x, by),
            TyKind::Adt(d, args) if d == self.cx.lang.range || d == self.cx.lang.range_inclusive || d == self.cx.lang.range_from => (IterSource::Range, args.first().copied().unwrap_or(Ty::USIZE), pat::By::Value),
            TyKind::Adt(d, args) if d == self.cx.lang.vec => (IterSource::Slice, args[0], by),
            _ => match self.iterated(t) {
                Some(x) if self.iter_item_direct(t).is_some() => (IterSource::Generator, x, pat::By::Value),
                Some(x) => {
                    let tr = self.cx.lang.iter;
                    let m = self.cx.p.traits[&tr].methods.iter().find(|m| m.0 == sym::NEXT).map_or(DefId::NONE, |m| m.1);
                    let target = self.trait_target(tr, m, t, Some(vec![x]), ispan);
                    (IterSource::Next { method: target.def, args: intern_tys(&target.inst) }, x, pat::By::Value)
                }
                None => {
                    let d = Diag::error("E0245", ispan, format!("{} cannot be iterated over", self.quoted(t)));
                    self.diags.push(match t.kind() {
                        TyKind::Str => d.note("use `.chars()`, `.bytes()` or `.lines()`"),
                        _ if t.is_int() || self.s.infer.kind(t) == Some(Kind::Int) => d.note("write a range: `0..n`"),
                        TyKind::Infer(_) => d.note("its type must be known here; add an annotation"),
                        _ if self.is_part_of_a_json_tree(t) && by == pat::By::Mut => d.note(older::TREES_ARE_READ),
                        _ => d.note("implement `Iter` for it, or call a method that returns one"),
                    });
                    (IterSource::Range, Ty::ERROR, by)
                }
            },
        };
        if self.is_lang(t, self.cx.lang.range_from) && self.s.infer.kind(item) != Some(Kind::Int) {
            self.require(item, TraitRef { def: self.cx.lang.int, args: &[] }, ispan);
        }
        let mark = self.undo.len();
        let known = self.diags.len();
        let p = self.pattern(pat, item, by);
        if let ast::PatKind::Tuple(ps) = self.ast.pats[pat].kind
            && ps.len() == 2
            && !matches!(self.see_through(item).kind(), TyKind::Tuple(_))
            && let Some(d) = self.diags[known..].iter_mut().find(|d| d.code == "E0200" && d.span == self.ast.pats[pat].span)
        {
            d.notes.push("the items with their places come from `.iter().enumerate()`: `for (i, x) in xs.iter().enumerate()`".into());
        }
        if by == pat::By::Borrow && known == self.diags.len() && self.body.lends(p) {
            self.diags.push(Diag::error("E0205", ispan, "changing the elements needs exclusive access: write `mut` before the collection").insert_before(ispan, "mut "));
        }
        self.coverage.push(Coverage { kind: CoverKind::Irrefutable(p, "a `for` loop"), span: self.ast.pats[pat].span, ty: item });
        let id = self.begin_loop(label, Ty::UNIT, false);
        let (invariants, _) = self.loop_specs(specs);
        let b = self.discard(body);
        self.loops.pop();
        self.unbind(mark);
        self.push(ExprKind::For { id, pat: p, iter: v, source, mode, invariants, body: b }, Ty::UNIT, span)
    }
}

pub struct Join {
    ty: Ty,
    fixed: bool,
    lends: bool,
}
impl Join {
    pub fn new(f: &Fcx, want: Ty, lends: bool) -> Join {
        let fixed = want != NO && !f.s.infer.is_open(want);
        Join { ty: if fixed { want } else { NO }, fixed, lends: lends && fixed && !f.is_copy(want) }
    }
    pub fn start(&mut self, f: &mut Fcx, t: Ty) {
        if t == Ty::NEVER || t == Ty::ERROR || self.fixed && f.s.infer.unify(t, self.ty) {
            return;
        }
        *self = Join { ty: f.s.infer.shallow(t), fixed: false, lends: false };
    }
    pub fn add(&mut self, f: &mut Fcx, e: ast::ExprId) -> ExprId {
        if self.ty != NO && f.s.infer.shallow(self.ty) == Ty::UNIT {
            return f.discard(e);
        }
        let v = if self.lends { f.lent_to(e, self.ty) } else if self.ty == NO { f.expr(e, NO) } else { f.arm_to(e, self.ty) };
        let t = f.shallow_ty(v);
        if self.ty == NO && t != Ty::NEVER {
            self.ty = t;
        }
        v
    }
    pub fn finish(&mut self, f: &mut Fcx, ids: &mut [ExprId]) -> Ty {
        if ids.iter().all(|i| f.shallow_ty(*i) == Ty::NEVER) {
            return Ty::NEVER;
        }
        for i in ids.iter_mut() {
            *i = if self.lends { f.read_as(*i, self.ty) } else { f.coerce(*i, self.ty) };
        }
        self.ty
    }
}
