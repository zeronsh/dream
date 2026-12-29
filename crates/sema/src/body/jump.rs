use super::path::Value;
use super::*;
use crate::types::TypeRes;

const SHAPE: &str = "a jump replaces this function by the one it names: write `become f(..)` or `become table[i](..)`";
const NO_CAPTURES: &str = "write a function and take its address: whatever it works on is a parameter";

impl<'a> Fcx<'a> {
    pub fn become_expr(&mut self, x: ast::ExprId, span: Span) -> ExprId {
        let frame = self.frames.last().unwrap();
        let (in_closure, ret, fails) = (frame.closure.is_some(), frame.ret, frame.fails);
        let is_test = self.cx.p.defs[self.owner].kind == dream_thir::DefKind::Test;
        let refused = if self.in_defer() {
            Some(("`become` cannot leave a `defer`", "the function that is being left goes on after its `defer`s"))
        } else if ret == NO {
            Some(("`become` needs a function to leave", "a constant or a `comptime` expression has a value and no caller to return to"))
        } else if in_closure {
            Some(("`become` cannot leave a closure", "a closure returns to the function that runs it, which waits for it: write `return f(..)`, or make the closure a function"))
        } else if frame.item != NO {
            Some(("an iterator cannot be left by `become`", "it goes on after each `yield`, and the loop that asks it for items waits for them"))
        } else if is_test {
            Some(("a test cannot be left by `become`", "what runs the tests waits for this one: call the function"))
        } else {
            None
        };
        if let Some((what, why)) = refused {
            self.diags.push(Diag::error("E0307", span, what).note(why));
            self.expr(x, NO);
            return self.push(ExprKind::Error, Ty::NEVER, span);
        }
        let call = match self.ast.exprs[x].kind {
            ast::ExprKind::Paren(y) => y,
            _ => x,
        };
        let v = self.fallible(call, ret);
        let v = self.jumping(v, ret, fails, span);
        self.push(v, Ty::NEVER, span)
    }

    fn jumping(&mut self, v: ExprId, ret: Ty, own: Tys, span: Span) -> ExprKind {
        let ty = self.shallow_ty(v);
        if ty == Ty::ERROR || matches!(self.body.exprs[v].kind, ExprKind::Error) {
            return ExprKind::Error;
        }
        let ExprKind::Call { callee, args, fails, .. } = self.body.exprs[v].kind else {
            self.diags.push(Diag::error("E0307", self.span_of(v), "`become` needs the call of a function").note(SHAPE));
            return ExprKind::Error;
        };
        let why = match callee {
            Callee::Value(f) => {
                let t = self.shallow_ty(f);
                (!t.is_address()).then_some(("a closure cannot be jumped to", "it may hold views of this function's variables, which end with the jump: name a function, or take a `static fn(..)`, the address of one"))
            }
            Callee::Service { .. } => Some(("a method of a service cannot be jumped to", "its handler belongs to a function that waits: call it, and jump afterwards")),
            _ => None,
        };
        if let Some((what, note)) = why {
            self.diags.push(Diag::error("E0307", self.span_of(v), what).note(note));
            return ExprKind::Error;
        }
        if !(ty == Ty::NEVER || self.s.infer.unify(ret, ty)) {
            let (own, other) = (self.show(ret), self.show(ty));
            self.diags.push(Diag::error("E0307", span, format!("this function returns `{own}`, the one it becomes returns `{other}`")).note("after a jump the other function answers the caller of this one, so both must return the same type"));
            return ExprKind::Error;
        }
        self.body.exprs[v].kind = ExprKind::Call { callee, args, fails, jumps: true };
        let set = self.fails_of(v);
        let theirs = set.map_or(&[][..], |s| self.error_types(s));
        if theirs.len() != own.len() || !theirs.iter().all(|t| own.contains(t)) {
            let list = |f: &Self, ts: &[Ty]| if ts.is_empty() { "cannot fail".to_string() } else { format!("fails with {}", ts.iter().map(|t| format!("`{}`", f.show(*t))).collect::<Vec<_>>().join(", ")) };
            let (mine, other) = (list(self, own), list(self, theirs));
            self.diags.push(Diag::error("E0307", span, format!("this function {mine}, the one it becomes {other}")).note("after a jump the other function answers the caller of this one, who asks for the errors in `fails` of this one: both must list the same"));
            return ExprKind::Error;
        }
        let v = match set {
            Some(s) => self.propagate(v, s, span),
            None => v,
        };
        ExprKind::Return(v)
    }

    fn function_with_args(&mut self, p: ast::Path) -> Option<Value> {
        let segs = &self.ast.segs[p.segs];
        let value = match segs {
            [seg] => self.value_name(seg.name, NO)?,
            _ => {
                let env = self.env();
                let head = ast::Path { segs: p.segs.sub(0, segs.len() - 1), span: p.span };
                if let Some(TypeRes::Def(_) | TypeRes::Ty(_)) = self.cx.type_if_known(self.ast, env, head) {
                    return None;
                }
                let (n, _) = self.cx.module_path(self.scope, segs, &mut vec![])?;
                self.names_value(n)?
            }
        };
        matches!(value, Value::Fn(_)).then_some(value)
    }

    pub fn fits_its_model(&mut self, f: &FnTy, span: Span) -> bool {
        if f.like.is_none() {
            return true;
        }
        let Some(sig) = self.cx.p.fns.get(&f.like) else { return true };
        let same = sig.generics.params.is_empty()
            && sig.needs.is_empty()
            && sig.generator.is_none()
            && sig.flavor == FnFlavor::Normal
            && sig.ret == f.ret
            && sig.params.len() == f.params.len()
            && sig.params.iter().zip(f.params).all(|(p, q)| p.mode == q.0 && p.ty == q.1)
            && sig.fails.len() == f.fails.len()
            && sig.fails.iter().all(|t| f.fails.contains(t));
        if !same {
            let name = self.cx.name(f.like);
            self.diags.push(Diag::error("E0308", span, format!("`{name}` is not called the way this type says")).note(format!("a type that ends in `like {name}` has the parameters, the result and the errors of `{name}`, which has no type parameters and no `needs`")).label(def_span(self.cx, f.like), "defined here"));
        }
        same
    }

    pub fn address_of(&mut self, e: ast::ExprId, want: Ty) -> Option<ExprId> {
        let span = self.ast.exprs[e].span;
        let TyKind::Fn(wanted) = want.kind() else { return None };
        if let ast::ExprKind::Closure { .. } = self.ast.exprs[e].kind {
            self.diags.push(Diag::error("E0308", span, "a closure has no address of its own").note(NO_CAPTURES));
            return Some(self.error(span));
        }
        let named = match self.ast.exprs[e].kind {
            ast::ExprKind::Path(p) if self.ast.single_ident(p).is_none() => self.function_with_args(p).map(|v| (v, None)),
            _ => self.function_value(e),
        };
        let (d, given) = match named? {
            (Value::Fn(d), given) => (d, given),
            _ => {
                self.diags.push(Diag::error("E0308", span, "a variant is no function with an address").note("write a function that builds it"));
                return Some(self.error(span));
            }
        };
        if self.runs_too_late(d, span) {
            return Some(self.error(span));
        }
        let sig = &self.cx.p.fns[&d];
        let name = self.cx.name(d);
        let why = if let Some(s) = sig.needs.first() {
            Some((format!("`{name}` needs `{}`, so it has no single address", self.show(*s)), "its code is made for the handler of each caller: `move fn(..)` with the same `needs` holds it".to_string()))
        } else if sig.generics.params.iter().any(|g| matches!(g.kind, GenericKind::Implicit(_)) && !g.is_named) {
            Some((format!("`{name}` takes a callback, so it has no single address"), "its code is made for each callback: take a `static fn(..)` instead".to_string()))
        } else if sig.generator.is_some() || matches!(sig.ret.kind(), TyKind::Opaque(..)) {
            Some((format!("`{name}` returns an iterator, so it has no address"), "its code is made for the loop that runs it".to_string()))
        } else if sig.intrinsic.is_some() {
            Some((format!("`{name}` is an instruction and no function with an address"), "write a function that calls it".to_string()))
        } else if sig.c.is_some() {
            Some((format!("`{name}` is called the way C calls"), "`static fn(..)` is the address of a function of Dream; the type of this one is `foreign fn(..)`".to_string()))
        } else if self.cx.p.defs[self.cx.p.defs[d].parent].kind == DefKind::Service {
            Some((format!("`{name}` is a method of a service, so it has no address"), "the handler in scope decides what runs".to_string()))
        } else {
            None
        };
        if let Some((what, note)) = why {
            self.diags.push(Diag::error("E0308", span, what).note(note).label(def_span(self.cx, d), "defined here"));
            return Some(self.error(span));
        }
        self.check_ghost(d, sig, span);
        let mut inst = given.unwrap_or_else(|| self.fresh_args(&sig.generics));
        if let ast::ExprKind::Path(p) = self.ast.exprs[e].kind
            && let Some(last) = self.ast.segs[p.segs].last()
        {
            self.explicit_args(d, sig, &mut inst, last.args, span);
        }
        self.require_of_a_value(sig, &inst, span);
        let ps: Vec<(Mode, Ty)> = sig.params.iter().map(|p| (p.mode, p.ty.subst(&inst))).collect();
        let fails: Vec<Ty> = sig.fails.iter().map(|t| t.subst(&inst)).collect();
        if !self.fits_its_model(wanted, span) {
            return Some(self.error(span));
        }
        let mut stated = Origin::in_types(&sig.from);
        if Origin::of(wanted.from, Origin::ERROR).is_some() {
            stated.extend(self.origins_of_a_value(sig).into_iter().filter(|o| o.into == Origin::ERROR));
        }
        let told = if wanted.from.is_empty() || Origin::covers(wanted.from, &stated, ps.len()) { wanted.from } else { &stated[..] };
        let made = Ty::func_like(FnKind::Address, &ps, sig.ret.subst(&inst), &[], &fails, told, wanted.like);
        if !self.s.infer.unify(want, made) {
            let known = self.diags.len();
            self.mismatch(span, want, made);
            self.lead_to_its_silent_signature(d, wanted, &stated, known);
            self.lead_to_the_one_that_fits(e, d, wanted, known);
            return Some(self.error(span));
        }
        if wanted.from.is_empty() && sig.from.iter().any(|o| !o.is_given_back()) {
            let stores = sig.from.iter().any(|o| o.is_filled());
            let whole = Ty::func_like(FnKind::Address, &ps, sig.ret.subst(&inst), &[], &fails, &stated, wanted.like);
            let whole = self.cx.p.ty_str(self.zonk(whole));
            let d = Diag::error("E0308", span, format!("the `from` of `{name}` is missing in the type of the address")).note(format!("{}, and callers only know what the type says: write it as `{whole}`", if stores { "it stores views in what it is given" } else { "it asks for texts and lists that are written in the program" })).label(def_span(self.cx, d), "defined here");
            let d = self.say_from_in_the_written_type(d, e, want, &stated);
            self.diags.push(d);
        }
        Some(self.push(ExprKind::FnItem(d, intern_tys(&inst)), want, span))
    }
    fn say_from_in_the_written_type(&mut self, d: Diag, e: ast::ExprId, want: Ty, stated: &[Origin]) -> Diag {
        let Some((a, t)) = self.written_type_for(e, want) else { return d };
        let ast::TyKind::Fn { params, ret, .. } = a.tys[t].kind else { return d };
        let params = &a.fn_ty_params[params];
        let has_place = |o: &Origin| o.from & Origin::ALLOC == 0 && (o.into == Origin::RESULT && ret.is_some() || (o.into as usize) < params.len());
        if params.len() > Origin::MOST.min(26) || !stated.iter().all(has_place) {
            return d;
        }
        let name = |i: usize| if params[i].name.sym == sym::EMPTY { ((b'a' + i as u8) as char).to_string() } else { params[i].name.sym.to_string() };
        let mut d = d;
        for (i, p) in params.iter().enumerate().filter(|(_, p)| p.name.sym == sym::EMPTY) {
            d = d.insert_before(a.tys[p.ty].span, format!("{}: ", name(i)));
        }
        for o in stated {
            let sources: Vec<String> = (0..params.len()).filter(|i| o.from >> i & 1 != 0).map(name).collect();
            let at = if o.into == Origin::RESULT { ret } else { params[o.into as usize].ty };
            let from = if let [one] = &sources[..] { one.clone() } else { format!("({})", sources.join(", ")) };
            d = d.insert_after(a.tys[at].span, format!(" from {from}"));
        }
        d
    }
    fn written_type_for(&mut self, e: ast::ExprId, want: Ty) -> Option<(&'a ast::Ast, ast::TyId)> {
        let is_silent = |a: &ast::Ast, t: ast::TyId| matches!(a.tys[t].kind, ast::TyKind::Fn { kind: ast::FnTyKind::Address, params, from, .. } if from.is_empty() && a.fn_ty_params[params].iter().all(|p| p.from.is_empty()));
        let by_let = self.ast.stmts.raw.iter().find_map(|s| if let ast::StmtKind::Let { ty, init, .. } = s.kind { Some(ty).filter(|t| init == e && t.is_some()) } else { None });
        if let Some(t) = by_let {
            return Some((self.ast, t)).filter(|_| is_silent(self.ast, t));
        }
        let holder = self.ast.exprs.iter().find_map(|x| match x.kind {
            ast::ExprKind::Call { callee, args } if self.ast.args[args].iter().any(|a| a.value == e) => match self.ast.exprs[callee].kind {
                ast::ExprKind::Path(p) => self.ast.segs[p.segs].last().map(|s| s.name.sym),
                ast::ExprKind::Field(_, name) => Some(name.sym),
                _ => None,
            },
            ast::ExprKind::Struct { path, fields, .. } if self.ast.field_inits[fields].iter().any(|f| f.value == e) => self.ast.segs[path.segs].last().map(|s| s.name.sym),
            _ => None,
        })?;
        let p = &self.cx.p;
        let file = self.cx.sm.file_of(self.ast.exprs[e].span.lo);
        let is_named = |d: &DefId| p.defs[*d].name == holder && self.cx.sm.file_of(p.defs[*d].span.lo) == file;
        let mut named = p.fns.keys().chain(p.adts.keys()).copied().filter(is_named);
        let d = named.next().filter(|_| named.next().is_none())?;
        let source = self.cx.src[d];
        let a: &'a ast::Ast = &self.cx.asts[source.ast as usize];
        let all: Vec<ast::TyId> = match a.items[source.item].kind {
            ast::ItemKind::Fn(f) => a.params[f.params].iter().map(|p| p.ty).collect(),
            ast::ItemKind::Struct { fields, .. } => a.fields[fields].iter().map(|f| f.ty).collect(),
            _ => vec![],
        };
        let (want, env) = (self.zonk(want), self.env());
        let mut is_wanted = |t: ast::TyId| {
            let written = self.cx.lower_ty(a, env, t, &mut Sink { diags: &mut vec![], infer: Some(&mut self.s.infer) });
            self.normalize(written) == want
        };
        let same: Vec<ast::TyId> = all.into_iter().filter(|t| t.is_some() && is_silent(a, *t) && is_wanted(*t)).collect();
        if let [one] = same[..] { Some((a, one)) } else { None }
    }
    pub fn lead_to_the_one_that_fits(&mut self, e: ast::ExprId, d: DefId, wanted: &FnTy, known: usize) {
        let ast::ExprKind::Field(b, _) = self.ast.exprs[e].kind else { return };
        if self.diags.len() == known || self.diags[known..].iter().any(|d| d.code != "E0200") {
            return;
        }
        let (whole, of) = (self.ast.exprs[e].span, self.ast.exprs[b].span);
        let (text, called) = (self.cx.sm.text(whole), self.cx.sm.text(of));
        let Some(at) = called.find('<').filter(|_| called.ends_with('>')) else { return };
        let sig = &self.cx.p.fns[&d];
        let before = self.s.infer.snapshot();
        let inst = self.fresh_args(&sig.generics);
        let mut alike = |a: Ty, b: Ty| {
            let [a, b] = [a, b].map(|t| if let TyKind::View(x) = self.s.infer.shallow(t).kind() { x } else { t });
            self.s.infer.unify(a, b)
        };
        let fits = sig.params.len() == wanted.params.len() && sig.params.iter().zip(wanted.params).all(|(p, q)| alike(q.1, p.ty.subst(&inst))) && (wanted.ret.is_unit() || alike(wanted.ret, sig.ret.subst(&inst)));
        self.s.infer.rollback(before);
        if fits {
            let (short, rest) = (&called[..at], &text[called.len()..]);
            let note = format!("`{text}` is that of `{called}` only: `{short}{rest}`, without the arguments, is the one that is wanted here");
            self.diags.truncate(known + 1);
            let d = self.diags.pop().unwrap();
            self.diags.push(d.note(note).replace(Span::new(of.lo + at as u32, of.hi), ""));
        }
    }
    fn lead_to_its_silent_signature(&mut self, d: DefId, wanted: &FnTy, stated: &[Origin], known: usize) {
        let (ast::ItemKind::Fn(f), [_], true) = (self.cx.item(d).kind, &self.diags[known..], self.cx.package_of(d) == self.cx.package_of(self.owner)) else { return };
        let a = self.cx.ast(d);
        let ends = [(Origin::RESULT, "result", Some(f.ret).filter(|r| r.is_some() && f.from.is_empty())), (Origin::ERROR, "error", a.ty_lists[f.fails].last().copied().filter(|_| f.fails_from.is_empty()))];
        for (into, what, end) in ends {
            if let (Some(0), Some(end)) = (Origin::of(wanted.from, into), end)
                && Origin::of(stated, into) != Some(0)
            {
                let e = self.diags.pop().unwrap();
                let e = e.note(format!("the signature of `{}` does not say where its {what} comes from, so it counts as a view of what `{0}` is handed; if it never is one, it can say so: `from ()` after its type", self.cx.name(d)));
                self.diags.push(e.insert_after(a.tys[end].span, " from ()"));
            }
        }
    }
}
