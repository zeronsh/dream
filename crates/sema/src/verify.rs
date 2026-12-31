use crate::resolve;
use dream_base::{List, Span, sym};
use dream_thir::*;
use std::fmt::Write;

pub fn verify(p: &Program) -> Vec<(Span, String)> {
    let mut out = vec![];
    for d in p.with_bodies() {
        let Some(b) = p.contract(d) else { continue };
        let empty = Generics::default();
        let mut owner = d;
        let generics = loop {
            if let Some(f) = p.fns.get(&owner) {
                break &f.generics;
            }
            if let Some(i) = p.impls.get(&owner) {
                break &i.generics;
            }
            owner = p.defs[owner].parent;
            if owner.is_none() {
                break &empty;
            }
        };
        let mut v = Verifier { p, b, generics, out: &mut out, seen: vec![false; b.exprs.len()] };
        v.locals();
        for &e in b.requires.iter().chain(&b.ensures).chain(&b.raw_requires).chain(&b.raw_ensures).chain([&b.value.0]) {
            if e.is_some() {
                v.expr(e);
            }
        }
        if let Some(f) = p.fns.get(&d)
            && b.value.0.is_some()
            && f.opaque().is_none()
            && f.generator.is_none()
            && f.ret != Ty::UNIT
        {
            v.same(b.value.0, f.ret, "the function's result");
        }
    }
    out
}

trait MaybeOpaque {
    fn opaque(&self) -> Option<DefId>;
}
impl MaybeOpaque for FnSig {
    fn opaque(&self) -> Option<DefId> {
        if let TyKind::Opaque(d, _) = self.ret.kind() { Some(d) } else { None }
    }
}

struct Verifier<'a> {
    p: &'a Program,
    b: &'a Body,
    generics: &'a Generics,
    out: &'a mut Vec<(Span, String)>,
    seen: Vec<bool>,
}

impl Verifier<'_> {
    fn bad(&mut self, span: Span, msg: impl Into<String>) {
        self.out.push((span, msg.into()));
    }
    fn show(&self, t: Ty) -> String {
        if t == Ty(u32::MAX) { "<none>".into() } else { self.p.ty_str(t) }
    }
    fn ty(&mut self, t: Ty, span: Span, what: &str) {
        if t == Ty(u32::MAX) {
            return self.bad(span, format!("{what} has no type"));
        }
        if t.has(flags::INFER | flags::ERROR) {
            let s = self.show(t);
            return self.bad(span, format!("{what} has the unfinished type `{s}`"));
        }
        if t.has(flags::ASSOC) && !t.has(flags::PARAM) || self.norm(t) != t {
            let s = self.show(t);
            self.bad(span, format!("{what} has the type `{s}`, which is not normal"));
        }
        let n = self.generics.params.len() as u32;
        if t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i >= n)) {
            let s = self.show(t);
            self.bad(span, format!("{what} has the type `{s}`, which names a foreign parameter"));
        }
    }
    fn tys(&mut self, ts: Tys, span: Span, what: &str) {
        ts.iter().for_each(|t| self.ty(*t, span, what));
    }
    fn norm(&self, t: Ty) -> Ty {
        resolve::normalize_in(self.p, &self.generics.bounds, t)
    }
    fn locals(&mut self) {
        for l in &self.b.locals.raw {
            self.ty(l.ty, l.span, &format!("local `{}`", l.name));
        }
        for c in &self.b.closures.raw {
            let span = self.b.exprs[c.body].span;
            self.ty(c.ret, span, "a closure's result");
            c.fails.iter().chain(&c.needs).chain(c.given.iter().map(|g| &g.0)).for_each(|t| self.ty(*t, span, "a closure's effects"));
        }
    }
    fn peel(&self, t: Ty) -> Ty {
        match self.norm(t).kind() {
            TyKind::View(x) | TyKind::MutRef(x) => x,
            _ => self.norm(t),
        }
    }
    fn fits(&self, have: Ty, want: Ty) -> bool {
        let (have, want) = (self.norm(have), self.norm(want));
        have == want || have == Ty::NEVER || self.peel(have) == self.peel(want)
    }
    fn position(&mut self, e: ExprId, what: &str) {
        let x = self.b.exprs[e];
        if !self.fits(x.ty, Ty::USIZE) && !matches!(self.norm(x.ty).kind(), TyKind::Int(i) if !i.signed()) {
            let t = self.show(x.ty);
            self.bad(x.span, format!("{what} should be an unsigned integer, but is `{t}`"));
        }
    }
    fn same(&mut self, e: ExprId, want: Ty, what: &str) {
        let x = self.b.exprs[e];
        if !self.fits(x.ty, want) {
            let (a, b) = (self.show(self.norm(want)), self.show(x.ty));
            self.bad(x.span, format!("{what} should be `{a}`, but is `{b}`"));
        }
    }
    fn exact(&mut self, a: Ty, b: Ty, span: Span, what: &str) {
        if !self.fits(a, b) {
            let (a, b) = (self.show(self.norm(a)), self.show(self.norm(b)));
            self.bad(span, format!("{what}: `{a}` is not `{b}`"));
        }
    }
    fn opt(&mut self, e: ExprId) {
        if e.is_some() {
            self.expr(e);
        }
    }
    fn list(&mut self, l: List<ExprId>) {
        for i in 0..self.b.expr_lists[l].len() {
            self.expr(self.b.expr_lists[l][i]);
        }
    }
    fn fields(&mut self, ty: Ty, variant: u32, span: Span) -> Vec<Ty> {
        let TyKind::Adt(d, args) = ty.kind() else {
            let s = self.show(ty);
            self.bad(span, format!("`{s}` has no variants"));
            return vec![];
        };
        self.p.adts[&d].variants[variant as usize].fields.iter().map(|f| f.ty.subst(args)).collect()
    }
    fn is_lang(&self, d: DefId, name: dream_base::Symbol) -> bool {
        self.p.lang.items.get(&name) == Some(&d)
    }

    fn iterates(&self, t: Ty, trait_: DefId) -> bool {
        self.is_lang(trait_, sym::ITER) && match t.kind() {
                TyKind::Opaque(..) => true,
                TyKind::Param(i, _) => matches!(self.generics.params[i as usize].kind, GenericKind::Implicit(b) if b.as_adt().is_some()),
                _ => false,
            }
    }

    fn call(&mut self, callee: Callee, args: List<Arg>, x: Expr, fails: Ty) {
        let given = &self.b.args[args];
        given.iter().for_each(|a| self.expr(a.value));
        self.ty(fails, x.span, "the errors of a call");
        let (def, targs) = match callee {
            Callee::Fn { def, args } => (def, args),
            Callee::Trait { method, self_ty, args } => {
                if args[0] != self_ty {
                    self.bad(x.span, "a trait call disagrees about `Self`");
                }
                let parent = self.p.defs[method].parent;
                let n = self.p.traits[&parent].generics.params.len();
                let t = TraitRef { def: parent, args: intern_tys(&args[1..n]) };
                if !self.iterates(self_ty, parent) && !crate::any::dispatches(self.p, method, args) && !resolve::in_env(self.p, &self.generics.bounds, self_ty, t) {
                    let s = self.show(self_ty);
                    self.bad(x.span, format!("a trait call on `{s}` was not resolved"));
                }
                (method, args)
            }
            Callee::Service { method, args, .. } => (method, args),
            Callee::Value(f) => {
                self.expr(f);
                let t = self.peel(self.b.exprs[f].ty);
                let ft = match t.kind() {
                    TyKind::Fn(ft) => Some(ft),
                    TyKind::Param(i, _) => match self.generics.params[i as usize].kind {
                        GenericKind::Implicit(b) => match b.kind() {
                            TyKind::Fn(ft) => Some(ft),
                            _ => None,
                        },
                        _ => None,
                    },
                    TyKind::Closure(..) => return,
                    _ => None,
                };
                let Some(ft) = ft else { return self.bad(x.span, "a call of something that is no function") };
                if ft.params.len() != given.len() {
                    return self.bad(x.span, "a call through a value has the wrong number of arguments");
                }
                for (a, (_, t)) in given.iter().zip(ft.params) {
                    self.same(a.value, *t, "an argument");
                }
                return self.exact(x.ty, ft.ret, x.span, "the result of a call through a value");
            }
        };
        self.tys(targs, x.span, "a generic argument");
        let sig = &self.p.fns[&def];
        if targs.len() != sig.generics.params.len() || given.len() != sig.params.len() {
            return self.bad(x.span, format!("a call of `{}` has {} generic and {} plain arguments", self.p.path(def), targs.len(), given.len()));
        }
        for (a, p) in given.iter().zip(&sig.params) {
            if a.mode != p.mode {
                self.bad(x.span, format!("argument `{}` has the wrong mode", p.name));
            }
            self.same(a.value, p.ty.subst(targs), &format!("argument `{}` of `{}`", p.name, self.p.path(def)));
        }
        for b in &sig.generics.bounds {
            let t = TraitRef { def: b.trait_.def, args: intern_tys(&b.trait_.args.iter().map(|a| self.norm(a.subst(targs))).collect::<Vec<_>>()) };
            let me = self.norm(b.ty.subst(targs));
            if !self.iterates(me, t.def) && !resolve::holds(self.p, &self.generics.bounds, me, t) {
                let s = self.show(me);
                self.bad(x.span, format!("a call of `{}` breaks the bound `{s}: {}`", self.p.path(def), self.p.defs[t.def].name));
            }
        }
        for (g, t) in sig.generics.params.iter().zip(targs) {
            if let GenericKind::Implicit(b) = g.kind
                && let TyKind::Fn(want) = b.kind()
                && !self.takes_what(*t, want, targs)
            {
                let s = self.show(*t);
                self.bad(x.span, format!("a call of `{}` gives `{s}` for its callback `{}`", self.p.path(def), g.name));
            }
        }
        let gives = sig.ret.subst(targs);
        let made = if let (TyKind::Opaque(d, told), TyKind::Opaque(_, plain)) = (x.ty.kind(), gives.kind()) { Ty::new(TyKind::Opaque(d, &told[..plain.len().min(told.len())])) } else { x.ty };
        self.exact(made, gives, x.span, &format!("the result of `{}`", self.p.path(def)));
    }

    fn takes_what(&self, t: Ty, want: &FnTy, targs: Tys) -> bool {
        let params: Vec<Ty> = match t.kind() {
            TyKind::Closure(d, i, args) => {
                let Some(b) = self.p.contract(d) else { return false };
                b.closures[ClosureId(i)].params.iter().map(|p| b.locals[p.local].ty.subst(args)).collect()
            }
            TyKind::Fn(f) => f.params.iter().map(|p| p.1).collect(),
            TyKind::Param(i, _) => match self.generics.params[i as usize].kind {
                GenericKind::Implicit(b) if let TyKind::Fn(f) = b.kind() => f.params.iter().map(|p| p.1).collect(),
                _ => return false,
            },
            _ => return t.has(flags::ERROR),
        };
        params.len() == want.params.len() && params.iter().zip(want.params).all(|(a, b)| self.norm(*a) == self.norm(b.1.subst(targs)))
    }

    fn arms(&mut self, arms: List<Arm>, scrut: Ty, ty: Ty) {
        for a in &self.b.arms[arms] {
            self.pat(a.pat, scrut);
            self.opt(a.guard);
            self.expr(a.body);
            if ty != Ty::UNIT {
                self.same(a.body, ty, "an arm");
            }
        }
    }

    fn expr(&mut self, e: ExprId) {
        if std::mem::replace(&mut self.seen[e.0 as usize], true) {
            return self.bad(self.b.exprs[e].span, "an expression is used twice");
        }
        let x = self.b.exprs[e];
        let t = x.ty;
        let ty = |e: ExprId| self.b.exprs[e].ty;
        self.ty(t, x.span, &format!("an expression ({:?})", x.kind));
        match x.kind {
            ExprKind::Error => self.bad(x.span, "an error expression"),
            ExprKind::Int(_) => {
                if !matches!(t.kind(), TyKind::Int(_) | TyKind::Param(..)) {
                    let s = self.show(t);
                    self.bad(x.span, format!("an integer of type `{s}`"));
                }
            }
            ExprKind::Float(_) => {
                if !matches!(t.kind(), TyKind::Float(_)) {
                    self.bad(x.span, "a float of another type");
                }
            }
            ExprKind::Bool(_) | ExprKind::Is(..) | ExprKind::Quant { .. } | ExprKind::Logic(..) if t != Ty::BOOL => self.bad(x.span, "a condition that is no `bool`"),
            ExprKind::Bool(_) | ExprKind::Char(_) | ExprKind::Str(_) | ExprKind::Bytes(_) | ExprKind::Wide(_) => {}
            ExprKind::Local(l) => self.exact(t, self.b.locals[l].ty, x.span, "a use of a local"),
            ExprKind::Const(d, args) => match self.p.consts.get(&d) {
                Some(c) => self.exact(t, c.subst(args), x.span, "a use of a constant"),
                None => self.bad(x.span, "a constant without a type"),
            },
            ExprKind::ConstParam(_) => {}
            ExprKind::FnItem(d, args) => {
                if args.len() != self.p.fns[&d].generics.params.len() {
                    self.bad(x.span, "a function item with the wrong number of generic arguments");
                }
                self.tys(args, x.span, "a generic argument");
            }
            ExprKind::Interp { parts, .. } => {
                for q in &self.b.interp[parts] {
                    if let InterpPart::Expr { value, method, .. } = *q {
                        self.expr(value);
                        match method {
                            Callee::Fn { args, .. } | Callee::Trait { args, .. } => self.tys(args, x.span, "a formatting argument"),
                            _ => self.bad(x.span, "an interpolation without a formatting method"),
                        }
                    }
                }
            }
            ExprKind::Unary(_, _, a) => {
                self.expr(a);
                self.same(a, t, "the operand");
            }
            ExprKind::Binary(op, _, a, b) => {
                self.expr(a);
                self.expr(b);
                match op {
                    BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                        self.exact(ty(a), ty(b), x.span, "the sides of a comparison");
                        if t != Ty::BOOL {
                            self.bad(x.span, "a comparison that is no `bool`");
                        }
                        let k = self.peel(ty(a));
                        let k = if let TyKind::Slice(s) = k.kind() { s } else { k };
                        if !matches!(k.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Str | TyKind::Ptr(_)) {
                            let s = self.show(k);
                            self.bad(x.span, format!("a built-in comparison of `{s}`"));
                        }
                    }
                    BinOp::Shl | BinOp::Shr => self.same(a, t, "the shifted value"),
                    _ => {
                        self.same(a, t, "the left operand");
                        self.same(b, t, "the right operand");
                    }
                }
            }
            ExprKind::Logic(_, a, b) => {
                self.expr(a);
                self.expr(b);
                self.same(a, Ty::BOOL, "a condition");
                self.same(b, Ty::BOOL, "a condition");
            }
            ExprKind::Cast(a) => self.expr(a),
            ExprKind::Coerce(c, a) => {
                self.expr(a);
                self.coercion(c, if c == Coercion::Through { ty(a) } else { self.peel(ty(a)) }, t, x.span);
            }
            ExprKind::Is(a, _, q) => {
                self.expr(a);
                self.pat(q, ty(a));
            }
            ExprKind::Field(b, i) => {
                self.expr(b);
                let base = self.peel(ty(b));
                let f = match base.kind() {
                    TyKind::Tuple(ts) => ts[i as usize],
                    _ => self.fields(base, 0, x.span).get(i as usize).copied().unwrap_or(Ty::ERROR),
                };
                let f = if let TyKind::MutRef(x) = f.kind() { x } else { f };
                self.exact(t, f, x.span, "a field");
            }
            ExprKind::Len(b) => self.expr(b),
            ExprKind::Index(b, i) => {
                self.expr(b);
                self.expr(i);
                self.position(i, "an index");
                match self.peel(ty(b)).kind() {
                    TyKind::Slice(s) | TyKind::Array(s, _) => self.exact(t, s, x.span, "an element"),
                    TyKind::Str => self.exact(t, Ty::U8, x.span, "a byte"),
                    _ => self.bad(x.span, "an index into something without elements"),
                }
            }
            ExprKind::Slice { base, lo, hi, .. } => {
                self.expr(base);
                for end in [lo, hi].into_iter().filter(|e| e.is_some()) {
                    self.expr(end);
                    self.position(end, "the end of a slice");
                }
                match self.peel(ty(base)).kind() {
                    TyKind::Slice(s) | TyKind::Array(s, _) => self.exact(t, Ty::slice(s), x.span, "a slice"),
                    TyKind::Str => self.exact(t, Ty::STR, x.span, "a slice of a `str`"),
                    _ => self.bad(x.span, "a slice of something without elements"),
                }
            }
            ExprKind::Adt { variant, fields, base } => {
                let want = self.fields(t, variant, x.span);
                let mut set = vec![false; want.len()];
                for f in &self.b.field_inits[fields] {
                    self.expr(f.value);
                    if std::mem::replace(&mut set[f.field as usize], true) {
                        self.bad(x.span, "a field is set twice");
                    }
                    self.same(f.value, want[f.field as usize], "a field's value");
                }
                self.opt(base);
                set.iter_mut().zip(&want).for_each(|(s, t)| *s |= self.ghost(*t).is_some());
                if base.is_none() && set.iter().any(|s| !s) {
                    self.bad(x.span, "a field is not set");
                }
            }
            ExprKind::Tuple(l) => {
                self.list(l);
                match t.kind() {
                    TyKind::Tuple(ts) if ts.len() == l.len() => self.b.expr_lists[l].iter().zip(ts).for_each(|(e, t)| self.same(*e, *t, "a tuple element")),
                    _ => self.bad(x.span, "a tuple of the wrong shape"),
                }
            }
            ExprKind::Array(l) | ExprKind::VecLit(l) => {
                self.list(l);
                let el = match self.peel(t).kind() {
                    TyKind::Array(s, n) if n.kind() == TyKind::ConstInt(l.len() as i128) => s,
                    TyKind::Adt(d, a) if self.is_lang(d, sym::VEC) => a[0],
                    _ => return self.bad(x.span, "a list of the wrong type"),
                };
                self.b.expr_lists[l].iter().for_each(|e| self.same(*e, el, "a list element"));
            }
            ExprKind::Repeat(v, _) => self.expr(v),
            ExprKind::VecRepeat(v, n) => {
                self.expr(v);
                self.expr(n);
                self.same(n, Ty::USIZE, "a length");
            }
            ExprKind::Range { lo, hi, .. } => {
                self.opt(lo);
                self.opt(hi);
            }
            ExprKind::Call { callee, args, fails, .. } => self.call(callee, args, x, fails),
            ExprKind::Intrinsic { targs, args, .. } => {
                self.tys(targs, x.span, "an intrinsic's argument");
                self.list(args);
            }
            ExprKind::Block { stmts, tail } => {
                for s in &self.b.stmts[stmts] {
                    self.stmt(*s);
                }
                self.opt(tail);
                let never_ends = t == Ty::NEVER && self.b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Expr(e) if self.b.exprs[e].ty == Ty::NEVER));
                if tail.is_some() && t != Ty::UNIT && !never_ends {
                    self.same(tail, t, "the value of a block");
                }
                if tail.is_none() && t != Ty::UNIT && t != Ty::NEVER {
                    self.bad(x.span, "a block without a value");
                }
            }
            ExprKind::If { cond, then, els } => {
                self.expr(cond);
                self.same(cond, Ty::BOOL, "a condition");
                self.expr(then);
                self.opt(els);
                if t != Ty::UNIT {
                    self.same(then, t, "a branch");
                    self.same(els, t, "a branch");
                }
            }
            ExprKind::Match { scrut, arms, .. } => {
                self.expr(scrut);
                self.arms(arms, ty(scrut), t);
            }
            ExprKind::Loop { invariants, decreases, body, .. } => {
                self.list(invariants);
                self.list(decreases);
                self.expr(body);
            }
            ExprKind::While { cond, invariants, decreases, body, .. } => {
                self.expr(cond);
                self.list(invariants);
                self.list(decreases);
                self.expr(body);
            }
            ExprKind::For { pat, iter, source, invariants, body, mode, .. } => {
                self.expr(iter);
                self.list(invariants);
                let it = self.peel(ty(iter));
                let item = match (source, it.kind()) {
                    (IterSource::Range, _) => None,
                    (IterSource::Slice, TyKind::Slice(s)) | (IterSource::Array, TyKind::Array(s, _)) => Some(s),
                    (IterSource::Slice, TyKind::Adt(d, args)) if self.is_lang(d, sym::VEC) && mode == Mode::Move => Some(args[0]),
                    (IterSource::Slice | IterSource::Array, _) => return self.bad(x.span, "a loop over something without elements"),
                    (IterSource::Generator, _) => resolve::iter_item(self.p, &self.generics.bounds, it),
                    (IterSource::Next { args, .. }, _) => {
                        self.tys(args, x.span, "an iterator's argument");
                        None
                    }
                };
                let item = item.unwrap_or(self.b.pats[pat].ty);
                self.pat(pat, item);
                self.expr(body);
            }
            ExprKind::Break { value, .. } => self.opt(value),
            ExprKind::Continue { .. } => {}
            ExprKind::Return(v) => self.opt(v),
            ExprKind::Fail { value, set } => {
                self.expr(value);
                self.ty(set, x.span, "an error set");
            }
            ExprKind::Yield(v) | ExprKind::Comptime(v) | ExprKind::Old(v) => self.expr(v),
            ExprKind::Propagate { call, .. } => {
                self.expr(call);
                self.same(call, t, "the value of a call");
                self.failing(call);
            }
            ExprKind::PropagateOption(v) => {
                self.expr(v);
                self.inside(v, sym::OPTION, 0, t);
            }
            ExprKind::PropagateResult { value, .. } => {
                self.expr(value);
                self.inside(value, sym::RESULT_TYPE, 0, t);
            }
            ExprKind::ToResult(v) => {
                self.expr(v);
                self.failing(v);
            }
            ExprKind::Catch { value, arms } => {
                self.expr(value);
                self.failing(value);
                let set = if let ExprKind::Call { fails, .. } = self.b.exprs[value].kind { fails } else { return };
                if t != Ty::UNIT {
                    self.same(value, t, "a handled call");
                }
                self.arms(arms, set, t);
            }
            ExprKind::CatchResult { value, arms } => {
                self.expr(value);
                let TyKind::Adt(_, a) = self.peel(ty(value)).kind() else { return self.bad(x.span, "a caught value that is no `Result`") };
                self.arms(arms, a[1], t);
            }
            ExprKind::ElseFail { value, block } => {
                self.expr(value);
                self.failing(value);
                self.expr(block);
                if t != Ty::UNIT {
                    self.same(value, t, "a handled call");
                    self.same(block, t, "an `else` block");
                }
            }
            ExprKind::ElseOption { value, block } | ExprKind::ElseResult { value, block } => {
                self.expr(value);
                self.expr(block);
                if t != Ty::UNIT {
                    let name = if matches!(x.kind, ExprKind::ElseOption { .. }) { sym::OPTION } else { sym::RESULT_TYPE };
                    self.inside(value, name, 0, t);
                    self.same(block, t, "an `else` block");
                }
            }
            ExprKind::Closure(c) => {
                let c = &self.b.closures[c];
                for (pat, init) in &c.copies {
                    self.expr(*init);
                    self.pat(*pat, self.b.exprs[*init].ty);
                }
                for q in &c.params {
                    if q.pat.is_some() {
                        self.pat(q.pat, self.b.locals[q.local].ty);
                    }
                }
                self.expr(c.body);
                if c.ret != Ty::UNIT {
                    self.same(c.body, c.ret, "a closure's result");
                }
            }
            ExprKind::Assign { place, value } => {
                self.expr(place);
                self.expr(value);
                self.same(value, ty(place), "an assigned value");
            }
            ExprKind::AssignOp { op, place, value, .. } => {
                self.expr(place);
                self.expr(value);
                if !matches!(op, BinOp::Shl | BinOp::Shr) {
                    self.same(value, ty(place), "an assigned value");
                }
            }
            ExprKind::Quant { lo, hi, body, .. } => {
                self.opt(lo);
                self.opt(hi);
                self.expr(body);
            }
        }
    }
    fn failing(&mut self, e: ExprId) {
        let x = self.b.exprs[e];
        match x.kind {
            ExprKind::Call { fails, .. } if matches!(fails.kind(), TyKind::ErrorSet(ts) if !ts.is_empty()) || fails.has(flags::PARAM) => {}
            _ => self.bad(x.span, "a handler on a call that cannot fail"),
        }
    }
    fn inside(&mut self, e: ExprId, name: dream_base::Symbol, i: usize, want: Ty) {
        let x = self.b.exprs[e];
        match self.peel(x.ty).kind() {
            TyKind::Adt(d, a) if self.is_lang(d, name) => self.exact(a[i], want, x.span, "the unwrapped value"),
            _ => self.bad(x.span, format!("a value that is no `{name}`")),
        }
    }
    fn ghost(&self, t: Ty) -> Option<Ty> {
        if let TyKind::Adt(d, a) = t.kind() { self.is_lang(d, sym::GHOST).then(|| a[0]) } else { None }
    }
    fn coercion(&mut self, c: Coercion, from: Ty, to: Ty, span: Span) {
        let vec = |t: Ty| if let TyKind::Adt(d, a) = t.kind() { self.is_lang(d, sym::VEC).then(|| a[0]) } else { None };
        let string = |t: Ty| matches!(t.kind(), TyKind::Adt(d, _) if self.is_lang(d, sym::STRING));
        let to_ = self.peel(to);
        let ok = match (c, from.kind(), to_.kind()) {
            (Coercion::ArrayToSlice, TyKind::Array(a, _), TyKind::Slice(b)) => self.fits(a, b),
            (Coercion::VecToSlice, _, TyKind::Slice(b)) => vec(from).is_some_and(|a| self.fits(a, b)),
            (Coercion::SliceToVec, TyKind::Slice(a), _) => vec(to_).is_some_and(|b| self.fits(a, b)),
            (Coercion::StringToStr, _, TyKind::Str) => string(from),
            (Coercion::StrToString, TyKind::Str, _) => string(to_),
            (Coercion::ToView, ..) => matches!(to.kind(), TyKind::View(x) if self.fits(from, x)),
            (Coercion::ToMut, ..) => matches!(to.kind(), TyKind::MutRef(x) if self.fits(from, x)),
            (Coercion::Through, TyKind::MutRef(x), _) => self.fits(x, to),
            (Coercion::NeverToAny, TyKind::Never, _) => true,
            (Coercion::Subset, _, TyKind::ErrorSet(b)) => match from.kind() {
                TyKind::ErrorSet(a) => a.iter().all(|x| b.contains(x)),
                _ => b.contains(&from),
            },
            (Coercion::Closure, TyKind::Closure(..), TyKind::Fn(f)) => f.kind.is_owned(),
            (Coercion::Reveal, _, TyKind::Opaque(..)) => true,
            (Coercion::Reveal, TyKind::Fn(f), TyKind::Fn(g)) => f.kind == FnKind::Owned && g.kind == FnKind::Single && self.fits(f.runs_once(), to_),
            (Coercion::Behind | Coercion::Boxed, _, TyKind::Any(any)) => {
                crate::any::widens(self.peel(from), to_) || crate::any::meets(self.p, any).all(|(t, _)| from.has(flags::PARAM | flags::ASSOC) || resolve::holds(self.p, &[], self.peel(from), t))
            }
            (Coercion::ToGhost, ..) => self.ghost(to).is_some_and(|x| self.fits(from, x)),
            (Coercion::FromGhost, ..) => self.ghost(self.peel(from)).is_some_and(|x| self.fits(x, to_)),
            _ => false,
        };
        if !ok {
            let mut s = String::new();
            let _ = write!(s, "{c:?} from `{}` to `{}`", self.show(from), self.show(to));
            self.bad(span, s);
        }
    }
    fn stmt(&mut self, s: Stmt) {
        match s.kind {
            StmtKind::Let { pat, init, els, .. } => {
                self.opt(init);
                self.opt(els);
                self.pat(pat, if init.is_some() { self.b.exprs[init].ty } else { self.b.pats[pat].ty });
            }
            StmtKind::Expr(e) | StmtKind::Ghost(e) | StmtKind::Defer(e) => self.expr(e),
            StmtKind::Provide { service, handler, value } => {
                self.expr(value);
                let t = self.b.locals[handler].ty;
                self.same(value, t, "a handler");
                if !matches!(service.kind(), TyKind::Service(..)) || resolve::find_handler(self.p, &self.generics.bounds, service, t).is_none() {
                    self.bad(s.span, "a `provide` without a handler");
                }
            }
            StmtKind::Assert { cond, by } => {
                self.expr(cond);
                self.same(cond, Ty::BOOL, "a claim");
                self.opt(by);
            }
            StmtKind::Assume(c) | StmtKind::Expect(c) => {
                self.expr(c);
                self.same(c, Ty::BOOL, "a claim");
            }
        }
    }

    fn pat(&mut self, q: PatId, want: Ty) {
        let x = self.b.pats[q];
        self.ty(x.ty, x.span, "a pattern");
        if want != Ty::NEVER {
            self.exact(x.ty, want, x.span, "a pattern's type");
        }
        let t = self.peel(x.ty);
        match x.kind {
            PatKind::Error => self.bad(x.span, "an error pattern"),
            PatKind::Wild => {}
            PatKind::Bind { local, sub } => {
                let held = match self.norm(x.ty).kind() {
                    TyKind::MutRef(of) if !matches!(self.b.locals[local].kind, LocalKind::Var) => of,
                    _ => x.ty,
                };
                self.exact(self.b.locals[local].ty, held, x.span, "a binding");
                if sub.is_some() {
                    self.pat(sub, x.ty);
                }
            }
            PatKind::Lit(e) => self.expr(e),
            PatKind::Range { lo, hi, .. } => {
                self.opt(lo);
                self.opt(hi);
            }
            PatKind::Variant { variant, fields } => self.field_pats(t, variant, fields, x.span),
            PatKind::Struct { fields } => self.field_pats(t, 0, fields, x.span),
            PatKind::Tuple(l) => match t.kind() {
                TyKind::Tuple(ts) if ts.len() == l.len() => self.b.pat_lists[l].iter().zip(ts).for_each(|(q, t)| self.pat(*q, *t)),
                _ => self.bad(x.span, "a tuple pattern of the wrong shape"),
            },
            PatKind::ErrorCase { ty, pat } => {
                self.ty(ty, x.span, "an error case");
                self.pat(pat, ty);
            }
            PatKind::Seq { before, rest, after, .. } => {
                let (el, whole) = match t.kind() {
                    TyKind::Slice(s) => (s, t),
                    TyKind::Array(s, n) => match n.as_const() {
                        Some(n) => (s, Ty::array(s, (n - (before.len() + after.len()) as i128).max(0) as u64)),
                        None => (s, Ty::slice(s)),
                    },
                    TyKind::Str => (Ty::U8, t),
                    TyKind::Adt(_, a) if !a.is_empty() => (a[0], Ty::slice(a[0])),
                    _ => return self.bad(x.span, "a sequence pattern on something without elements"),
                };
                self.b.pat_lists[before].iter().chain(&self.b.pat_lists[after]).for_each(|q| self.pat(*q, el));
                if rest.is_some() {
                    let counted = matches!(t.kind(), TyKind::Array(..)) && matches!(self.b.pats[rest].ty.kind(), TyKind::Array(s, _) if s == el);
                    self.pat(rest, if counted { self.b.pats[rest].ty } else { whole });
                }
            }
            PatKind::IterSeq { items, .. } => self.b.pat_lists[items].iter().for_each(|q| self.pat(*q, self.b.pats[*q].ty)),
            PatKind::Or(l) => self.b.pat_lists[l].iter().for_each(|q| self.pat(*q, x.ty)),
        }
    }
    fn field_pats(&mut self, t: Ty, variant: u32, fields: List<(u32, PatId)>, span: Span) {
        let want = self.fields(t, variant, span);
        for (i, q) in &self.b.field_pats[fields] {
            match want.get(*i as usize) {
                Some(t) => self.pat(*q, *t),
                None => self.bad(span, "a pattern for a field that does not exist"),
            }
        }
    }
}
