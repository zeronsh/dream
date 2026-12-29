use super::*;
use dream_ast::token::TokenKind;

impl<'a> Fcx<'a> {
    pub fn provide_roots(&mut self) {
        for (d, s) in self.cx.p.services.iter() {
            if s.generics.params.is_empty() && (s.root_handler.is_some() || *d == self.cx.lang.alloc) {
                self.services.push(Ty::new(TyKind::Service(*d, &[])));
            }
        }
    }

    pub fn run_early(&mut self) {
        self.early = Some(0);
        let alloc = Ty::new(TyKind::Service(self.cx.lang.alloc, &[]));
        if self.cx.lang.alloc.is_some() && !self.services.contains(&alloc) {
            self.services.push(alloc);
        }
    }
    pub fn leave_services(&mut self, count: usize) {
        self.services.truncate(count);
        self.provides.retain(|p| p.0 < count);
    }
    pub fn with_its_handlers(&mut self, def: DefId, sig: &FnSig, inst: &[Ty], ret: Ty) -> Ty {
        let TyKind::Opaque(d, args) = ret.kind() else { return ret };
        if d != def || self.cx.p.services.contains_key(&self.cx.p.defs[def].parent) {
            return ret;
        }
        let mut told = args.to_vec();
        let mut names_one = false;
        for s in &sig.needs {
            let s = self.zonk(s.subst(inst));
            let TyKind::Service(service, of) = s.kind() else { return ret };
            let by = self.services.iter().rposition(|have| *have == s).and_then(|at| self.provides.iter().find(|p| p.0 == at));
            told.push(match by {
                None => s,
                Some((_, None)) => return ret,
                Some((_, Some(handler))) => {
                    names_one = true;
                    Ty::new(TyKind::Service(service, intern_tys(&[of, &[*handler]].concat())))
                }
            });
        }
        self.named_handlers |= names_one;
        if names_one { Ty::new(TyKind::Opaque(d, intern_tys(&told))) } else { ret }
    }
    pub fn use_service(&mut self, s: Ty, span: Span, by: Option<DefId>) {
        let want = self.zonk(s);
        if self.ghostly && matches!(want.kind(), TyKind::Service(d, _) if d == self.cx.lang.alloc) {
            return;
        }
        let mut found = None;
        for i in (0..self.services.len()).rev() {
            let have = self.services[i];
            if have == want || (have.has(flags::INFER) || want.has(flags::INFER)) && self.s.infer.unify(have, want) {
                found = Some(i);
                break;
            }
        }
        let Some(i) = found.filter(|_| !self.spec || self.asserting) else {
            if want.has(flags::ERROR) || self.missing.contains(&want) {
                return;
            }
            self.missing.push(want);
            let name = self.show(want);
            let who = by.map_or("this".to_string(), |d| format!("`{}`", self.cx.name(d)));
            let d = Diag::error("E0300", span, format!("{who} needs the service `{name}`, which is not available here"));
            if let Some(d) = self.without_a_service(d.clone(), &name) {
                self.diags.push(d);
                return;
            }
            let owner = &self.cx.p.defs[self.owner];
            let d = if self.spec {
                d.note("contracts and ghost functions cannot use services")
            } else if self.cx.p.fns.get(&self.owner).is_some_and(|f| matches!(f.flavor, FnFlavor::Macro)) {
                d.note(if name == "Alloc" { "a macro runs while the program is compiled: `provide Alloc = ..` before the call".to_owned() } else { format!("a macro runs while the program is compiled, where there is no `{name}`: put the call into the code that it makes") })
            } else if owner.kind == DefKind::Fn {
                let d = d.label(owner.span, format!("add `needs {name}` to this function, or `provide {name} = ..` before the call"));
                let outermost = self.cx.p.is_main(self.owner);
                let unknown_to_the_system = matches!(want.kind(), TyKind::Service(s, _) if self.cx.p.services[&s].root_handler.is_none() && s != self.cx.lang.alloc);
                if outermost && unknown_to_the_system { d } else { self.with_clause(d, TokenKind::KwNeeds, &name) }
            } else {
                d.note(format!("`provide {name} = ..` before the call"))
            };
            self.diags.push(d);
            return;
        };
        let is_test = self.cx.p.defs[self.owner].kind == DefKind::Test;
        for f in &mut self.frames {
            let from_outside = if f.closure.is_some() { i < f.services_base } else { is_test && i < self.start_services };
            if from_outside && !f.used.contains(&want) {
                f.used.push(want);
            }
        }
    }

    fn with_clause(&self, d: Diag, clause: TokenKind, name: &str) -> Diag {
        let ast::ItemKind::Fn(f) = self.cx.item(self.owner).kind else { return d };
        let parent = self.cx.p.defs[self.owner].parent;
        let fixed_elsewhere = self.cx.p.impls.get(&parent).is_some_and(|i| matches!(i.of, ImplOf::Trait(_)) || clause == TokenKind::KwFails && i.of != ImplOf::Inherent);
        let given = &self.ast.ty_lists[if clause == TokenKind::KwNeeds { f.needs } else { f.fails }];
        let written = |s: Span, text: &str| self.cx.sm.text(s) == text;
        let Some(open) = self.ast.tokens.get(f.body_tokens.start as usize).filter(|t| written(t.span(), "{")) else { return d };
        if fixed_elsewhere || f.body_tokens.is_empty() {
            return d;
        }
        if let Some(last) = given.last() {
            return d.insert_after(self.ast.tys[*last].span, format!(", {name}"));
        }
        if clause == TokenKind::KwNeeds
            && f.fails.is_empty()
            && f.ret.is_some()
            && let ast::TyKind::Fn { needs, .. } = self.ast.tys[f.ret].kind
            && let Some(first) = self.ast.ty_lists[needs].first().map(|t| self.ast.tys[*t].span)
            && self.ast.ty_lists[needs].iter().any(|t| written(self.ast.tys[*t].span, name))
        {
            let ret = self.ast.tys[f.ret].span;
            let result = self.cx.sm.text(Span::new(ret.lo, first.lo));
            let end = result.trim_end().strip_suffix("needs").map(str::trim_end).filter(|r| !r.starts_with('('));
            if let Some(end) = end {
                return d.note(format!("the `needs {name}` that stands here belongs to the callback that is given back: parentheses around the type of the callback make it one of this function")).insert_before(ret, "(").insert_after(Span::new(ret.lo, ret.lo + end.len() as u32), ")");
            }
        }
        let Some(before) = f.body_tokens.start.checked_sub(1).map(|i| self.ast.tokens[i as usize]) else { return d };
        let indent = self.cx.sm.loc(self.cx.item(self.owner).span.lo).map_or(0, |l| l.col as usize - 1);
        let (margin, word) = (" ".repeat(indent), clause.text());
        let one_line = !self.cx.sm.text(Span::new(open.lo, self.cx.item(self.owner).span.hi)).contains('\n');
        if one_line && self.ends_with_a_callback(f.ret, before.hi) {
            return d.insert_before(self.ast.tys[f.ret].span, "(").insert_after(before.span(), format!(") {word} {name}"));
        }
        if one_line {
            return d.insert_after(before.span(), format!(" {word} {name}"));
        }
        let has_clauses = f.needs.len() + f.fails.len() + f.requires.len() + f.ensures.len() > 0;
        if has_clauses {
            return d.insert_after(before.span(), format!("\n{margin}    {word} {name}"));
        }
        d.replace(Span::new(before.hi, open.hi), format!("\n{margin}    {word} {name}\n{margin}{{"))
    }

    fn ends_with_a_callback(&self, ty: ast::TyId, end: u32) -> bool {
        let whole = |s: Span| s.hi == end && s.lo >= self.ast.tys[ty].span.lo;
        ty.is_some() && self.ast.tys.iter().any(|t| matches!(t.kind, ast::TyKind::Fn { .. }) && whole(t.span))
    }

    pub fn listed_errors(&self) -> Vec<Ty> {
        let mut out = vec![];
        for f in self.frames.iter().rev() {
            for t in f.fails {
                match self.zonk(*t).kind() {
                    TyKind::ErrorSet(ts) => out.extend_from_slice(ts),
                    TyKind::Infer(_) => {}
                    _ => out.push(*t),
                }
            }
        }
        out.dedup();
        out
    }

    pub fn error_types(&mut self, set: Ty) -> Tys {
        match self.errors_in(set).kind() {
            TyKind::ErrorSet(ts) => ts,
            _ => &[],
        }
    }
    pub fn errors_in(&mut self, set: Ty) -> Ty {
        let set = self.zonk(set);
        if !set.has(flags::ASSOC) {
            return set;
        }
        let TyKind::ErrorSet(ts) = set.kind() else { return self.normalize(set) };
        let mut flat = vec![];
        for t in ts {
            match self.normalize(*t).kind() {
                TyKind::ErrorSet(inside) => flat.extend_from_slice(inside),
                k => flat.push(Ty::new(k)),
            }
        }
        Ty::error_set(&flat)
    }
    pub fn fails_of(&self, e: ExprId) -> Option<Ty> {
        match self.body.exprs[e].kind {
            ExprKind::Call { fails, .. } if fails != self.no_fails => Some(fails),
            _ => None,
        }
    }

    pub fn raise(&mut self, t: Ty, span: Span) -> Option<ErrorMap> {
        let f = self.frames.last_mut().unwrap();
        if f.fails.contains(&t) {
            return Some(ErrorMap::Same);
        }
        if f.closure.is_some() {
            if !f.raised.contains(&t) {
                f.raised.push(t);
            }
            return Some(ErrorMap::Same);
        }
        let from = self.cx.lang.from;
        if from.is_some() {
            let targets: Vec<Ty> = f.fails.to_vec();
            for to in targets {
                if let select::Sel::Impl(d, args) = self.select(to, TraitRef { def: from, args: intern_tys(&[t]) }) {
                    let im = &self.cx.p.impls[&d];
                    if let Some(m) = self.cx.p.traits[&from].methods.first().and_then(|m| im.methods.get(&m.0)) {
                        return Some(ErrorMap::From { def: *m, args: intern_tys(&args) });
                    }
                }
            }
        }
        let resolved = self.cx.p.fns.get(&self.owner).map_or(0, |s| s.fails.len());
        let is_unclear = matches!(self.cx.item(self.owner).kind, ast::ItemKind::Fn(f) if self.ast.ty_lists[f.fails].len() > resolved);
        if t.has(flags::ERROR) || is_unclear {
            return None;
        }
        let name = self.show(t);
        let owner = &self.cx.p.defs[self.owner];
        let d = Diag::error("E0301", span, format!("this can fail with `{name}`, which the function does not declare"));
        let d = if owner.kind == DefKind::Fn {
            self.with_clause(d.label(owner.span, format!("add `fails {name}` to this function")), TokenKind::KwFails, &name)
        } else {
            d.note("handle it here with `catch` or `else`")
        };
        self.diags.push(d);
        None
    }

    pub fn propagate(&mut self, call: ExprId, set: Ty, span: Span) -> ExprId {
        let ty = self.body.exprs[call].ty;
        if self.in_defer() {
            self.diags.push(Diag::error("E0302", span, "an error cannot leave a `defer`; handle it with `catch` or `else`"));
        }
        if self.leaves_test() {
            let block = self.fail_test(ty, span);
            return self.push(ExprKind::ElseFail { value: call, block }, ty, span);
        }
        let errors = self.error_types(set);
        let mut maps: Vec<ErrorMap> = vec![];
        for t in errors {
            match self.raise(*t, span) {
                Some(m) => maps.push(m),
                None => return self.push(ExprKind::Error, ty, span),
            }
        }
        let map = match maps[..] {
            [m @ ErrorMap::From { .. }] => m,
            _ if maps.iter().all(|m| *m == ErrorMap::Same) => {
                let whole = self.frames.last().is_some_and(|f| f.closure.is_none() && f.fails.len() == errors.len());
                if whole { ErrorMap::Same } else { ErrorMap::Widen }
            }
            _ => return self.convert_errors(call, set, errors, &maps, ty, span),
        };
        self.push(ExprKind::Propagate { call, map }, ty, span)
    }
    pub fn leaves_test(&self) -> bool {
        self.frames.last().is_some_and(|f| f.is_test) && !self.in_defer()
    }
    pub fn fail_test(&mut self, ty: Ty, span: Span) -> ExprId {
        let no = self.push(ExprKind::Bool(false), Ty::BOOL, span);
        let stmts = self.body.stmts.extend([Stmt { kind: StmtKind::Expect(no), span }]);
        let leave = self.push(ExprKind::Return(ExprId::NONE), Ty::NEVER, span);
        self.body.stops_a_test.push(leave);
        let block = self.push(ExprKind::Block { stmts, tail: leave }, Ty::NEVER, span);
        self.push(ExprKind::Coerce(Coercion::NeverToAny, block), ty, span)
    }
    fn convert_errors(&mut self, call: ExprId, set: Ty, errors: Tys, maps: &[ErrorMap], ty: Ty, span: Span) -> ExprId {
        let arms = self.conversions(set, errors, maps, ty, span);
        self.push(ExprKind::Catch { value: call, arms }, ty, span)
    }
    pub fn convert_result(&mut self, value: ExprId, set: Ty, errors: Tys, maps: &[ErrorMap], ty: Ty, span: Span) -> ExprId {
        let arms = self.conversions(set, errors, maps, ty, span);
        self.push(ExprKind::CatchResult { value, arms }, ty, span)
    }
    fn conversions(&mut self, set: Ty, errors: Tys, maps: &[ErrorMap], ty: Ty, span: Span) -> dream_base::List<Arm> {
        let mut arms = vec![];
        for (t, m) in errors.iter().zip(maps) {
            let local = self.local(sym::EMPTY, *t, false, LocalKind::Var, span);
            let inner = self.body.pats.push(Pat { kind: PatKind::Bind { local, sub: PatId::NONE }, ty: *t, span });
            let pat = self.body.pats.push(Pat { kind: PatKind::ErrorCase { ty: *t, pat: inner }, ty: set, span });
            let value = self.push(ExprKind::Local(local), *t, span);
            let fail = self.fail_as(value, *t, *m, span);
            let body = if ty == Ty::NEVER { fail } else { self.push(ExprKind::Coerce(Coercion::NeverToAny, fail), ty, span) };
            arms.push(Arm { pat, guard: ExprId::NONE, body });
        }
        self.body.arms.extend(arms)
    }
    fn fail_as(&mut self, mut value: ExprId, mut single: Ty, map: ErrorMap, span: Span) -> ExprId {
        if let ErrorMap::From { def, args } = map {
            let sig = &self.cx.p.fns[&def];
            single = sig.ret.subst(args);
            let Some(mode) = sig.params.first().map(|p| p.mode) else { return self.error(span) };
            let list = self.body.args.extend([Arg { mode, value }]);
            value = self.push(ExprKind::Call { callee: Callee::Fn { def, args }, args: list, fails: self.no_fails, jumps: false }, single, span);
        }
        self.push(ExprKind::Fail { value, set: Ty::error_set(&[single]) }, Ty::NEVER, span)
    }

    pub fn unhandled(&mut self, e: ExprId, fails: Ty) -> bool {
        let span = self.span_of(e);
        let names: Vec<String> = self.error_types(fails).iter().map(|t| format!("`{}`", self.show(*t))).collect();
        if names.is_empty() {
            return false;
        }
        let d = Diag::error("E0303", span, format!("this call can fail with {}, which is not handled", names.join(" or ")));
        let file = self.cx.sm.file(self.ast.file.0);
        let after = if span.is_made() { "" } else { file.text.get((self.cx.sm.settled_span(span).hi - file.base) as usize..).unwrap_or("") };
        let of_a_result = [".unwrap()", ".expect(", ".unwrap_or", ".is_ok", ".is_err", ".map_err(", ".ok()"].iter().find(|m| after.starts_with(**m));
        let looked_at = after.trim_start().trim_start_matches(['{', ' ', '\n']);
        let as_result = ["Ok(", "Err(", "is Ok", "is Err"].iter().any(|m| looked_at.starts_with(m));
        let d = match of_a_result {
            Some(&".unwrap()") => d.note("the call gives its value directly: `?` passes the error on, `else { .. }` or `catch { .. }` handles it").replace(Span::new(span.hi, span.hi + 9), "?"),
            Some(_) => d.note("the call gives its value directly, not a `Result`: `f()?` passes the error on, `f() else { default }` ignores it, `f() catch { e => .. }` looks at it"),
            None if as_result => d.note("`f() catch { Pattern => value }` handles the error and gives the value; `try f()` makes a `Result` of it").insert_before(span, "try "),
            None if self.in_defer() => d.note("an error cannot leave a `defer`: handle it with `catch { .. }` or `else { .. }`"),
            None => d.note("add `?` to pass the error on, or handle it with `catch { .. }` or `else { .. }`").insert_after(span, "?"),
        };
        self.diags.push(d);
        of_a_result.is_some() || as_result
    }

    pub fn fail(&mut self, e: ast::ExprId, span: Span) -> ExprId {
        if self.in_defer() {
            self.diags.push(Diag::error("E0302", span, "`fail` cannot leave a `defer`"));
        }
        let listed = self.listed_errors();
        let hint = match self.bare_variant(e) {
            Some(n) => {
                self.is_shared_name(&listed, n);
                listed.iter().copied().find(|t| self.variant_named(*t, n.sym).is_some()).unwrap_or(NO)
            }
            None => match listed[..] {
                [t] => t,
                _ => NO,
            },
        };
        let v = self.expr(e, hint);
        self.settle();
        self.s.infer.raises_no_more(self.body.exprs[v].ty);
        let t = self.zonk(self.body.exprs[v].ty);
        if t.has(flags::ERROR) {
            return self.push(ExprKind::Error, Ty::NEVER, span);
        }
        let errors = match t.kind() {
            TyKind::ErrorSet(ts) => ts,
            _ => intern_tys(&[t]),
        };
        let mut maps = vec![];
        for x in errors {
            match self.raise(*x, span) {
                Some(m) => maps.push(m),
                None => return self.push(ExprKind::Error, Ty::NEVER, span),
            }
        }
        match maps[..] {
            [m] => self.fail_as(v, t, m, span),
            _ if maps.iter().any(|m| matches!(m, ErrorMap::From { .. })) => {
                let arms = self.conversions(t, errors, &maps, Ty::NEVER, span);
                self.push(ExprKind::Match { scrut: v, mode: Mode::Move, arms }, Ty::NEVER, span)
            }
            _ => self.push(ExprKind::Fail { value: v, set: Ty::error_set(&[t]) }, Ty::NEVER, span),
        }
    }
    fn bare_variant(&self, e: ast::ExprId) -> Option<ast::Ident> {
        let path = match self.ast.exprs[e].kind {
            ast::ExprKind::Path(p) | ast::ExprKind::Struct { path: p, .. } => p,
            ast::ExprKind::Paren(e) => return self.bare_variant(e),
            ast::ExprKind::Call { callee, .. } => match self.ast.exprs[callee].kind {
                ast::ExprKind::Path(p) => p,
                _ => return None,
            },
            _ => return None,
        };
        self.ast.single_ident(path)
    }
    pub fn variant_named(&self, t: Ty, name: Symbol) -> Option<u32> {
        let (d, _) = t.as_adt()?;
        let a = self.cx.p.adts.get(&d)?;
        if !a.is_enum {
            return None;
        }
        self.place_of(d, &a.variants, name, |v| v.name).or_else(|| {
            let plain = crate::mentions::plain(name);
            if plain == name { None } else { self.place_of(d, &a.variants, plain, |v| v.name) }
        })
    }
}
