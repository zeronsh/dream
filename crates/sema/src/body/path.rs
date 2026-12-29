use super::call::Target;
use super::*;
use crate::types::{TypeRes, primitive};
use crate::uses::Meaning;
use dream_ast::GenericArg;
use dream_base::List;

#[derive(Clone, Copy)]
pub enum Base {
    Module(DefId),
    Ty(Ty),
    Service(Ty),
    Trait(DefId),
    Bad,
}
pub enum Value {
    Local(LocalId),
    Fn(DefId),
    Const(DefId),
    ConstParam(Ty),
    Struct(DefId),
    Variant(DefId, u32),
    Result(LocalId),
    Bad,
}

impl<'a> Fcx<'a> {
    pub fn static_base(&mut self, e: ast::ExprId) -> Option<Base> {
        match self.ast.exprs[e].kind {
            ast::ExprKind::Path(p) => {
                let segs = &self.ast.segs[p.segs];
                let first = segs[0].name;
                if segs.len() == 1 {
                    let c = first.sym.as_str().as_bytes()[0];
                    if self.find_local(first.sym).is_some() || first.sym == sym::SELF_VALUE {
                        return None;
                    }
                    if !c.is_ascii_uppercase() {
                        if let Some(t) = primitive(first.sym) {
                            return Some(Base::Ty(t));
                        }
                        let n = self.cx.lookup(self.scope, first.sym, MODULE | VAL | TY);
                        if n.val.is_some() && n.ty.is_some() && self.cx.p.defs[n.val].kind == DefKind::Fn && self.cx.p.defs[n.ty].kind == DefKind::Struct {
                            return Some(self.type_base(p));
                        }
                        if n.val.is_none() {
                            self.cx.note_def(first, n.module);
                        }
                        return (n.val.is_none() && n.module.is_some()).then_some(Base::Module(n.module)).or_else(|| (first.sym == sym::PTR && !segs[0].args.is_empty()).then(|| Base::Ty(self.path_type(p))));
                    }
                    if self.cx.param_index(self.env(), first.sym).is_none() && first.sym != sym::SELF_TYPE {
                        let n = self.cx.lookup(self.scope, first.sym, TY | VAL | VARIANT);
                        if n.ty.is_none() && (n.val.is_some() || n.variant.0.is_some()) {
                            return None;
                        }
                        if n.ty.is_some() && segs[0].args.is_empty() && self.cx.p.defs[n.ty].kind == DefKind::Service {
                            let env = self.env();
                            return Some(Base::Service(self.service_path(env, p)));
                        }
                    }
                }
                Some(self.type_base(p))
            }
            ast::ExprKind::Field(b, name) => match self.static_base(b)? {
                Base::Module(m) => {
                    let home = self.cx.scopes[self.scope].module;
                    let n = self.cx.member(home, self.writer(b), m, name, &mut vec![])?;
                    if n.module.is_some() && n.ty.is_none() && n.val.is_none() { Some(Base::Module(n.module)) } else if n.ty.is_some() { Some(self.def_base(n.ty, &[], self.ast.exprs[e].span)) } else { None }
                }
                Base::Ty(t) if name.sym.as_str().starts_with(|c: char| c.is_ascii_uppercase()) && self.variant_named(t, name.sym).is_none() => {
                    let env = self.env();
                    let mut told = vec![];
                    let of = self.cx.projection(env, t, name, &mut told);
                    if told.iter().any(|d| d.code == "E0241") {
                        self.diags.extend(told);
                        return Some(Base::Bad);
                    }
                    (of != Ty::ERROR).then(|| Base::Ty(of))
                }
                _ => None,
            },
            _ => None,
        }
    }
    fn writer(&self, mut e: ast::ExprId) -> DefId {
        let home = self.cx.scopes[self.scope].module;
        loop {
            match self.ast.exprs[e].kind {
                ast::ExprKind::Field(b, _) => e = b,
                ast::ExprKind::Path(p) => return self.ast.segs[p.segs].first().map_or(home, |s| self.cx.writer(home, s.name.sym)),
                _ => return home,
            }
        }
    }
    fn service_path(&mut self, env: TyEnv, p: ast::Path) -> Ty {
        let n = self.cx.type_path(self.ast, env, p, &mut self.diags);
        let TypeRes::Def(d) = n else { return Ty::ERROR };
        let args: Vec<Ty> = self.cx.p.services[&d].generics.params.iter().map(|_| self.s.infer.fresh(Kind::Any, p.span)).collect();
        Ty::new(TyKind::Service(d, intern_tys(&args)))
    }
    fn type_base(&mut self, p: ast::Path) -> Base {
        let env = self.env();
        let mut quiet = vec![];
        match self.cx.type_path(self.ast, env, p, &mut quiet) {
            TypeRes::Def(d) if self.cx.p.defs[d].kind == DefKind::Trait && d != self.cx.lang.iter => Base::Trait(d),
            TypeRes::Def(d) if self.cx.p.defs[d].kind == DefKind::Service => {
                let mut s = Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) };
                let args: Vec<Ty> = self.ast.generic_args[self.ast.segs[p.segs].last().unwrap().args].iter().map(|g| self.cx.generic_arg(self.ast, env, *g, None, &mut s, 0)).collect();
                Base::Service(Ty::new(TyKind::Service(d, intern_tys(&args))))
            }
            TypeRes::Error => {
                self.diags.extend(quiet);
                Base::Bad
            }
            _ => match self.path_type(p) {
                Ty::ERROR => Base::Bad,
                t => Base::Ty(t),
            },
        }
    }
    fn def_base(&mut self, d: DefId, args: &[Ty], span: Span) -> Base {
        match self.cx.p.defs[d].kind {
            DefKind::Struct | DefKind::Enum => {
                let args = if args.is_empty() { self.cx.p.adts[&d].generics.params.iter().map(|_| self.s.infer.fresh(Kind::Any, span)).collect() } else { args.to_vec() };
                Base::Ty(Ty::adt(d, &args))
            }
            DefKind::Alias => {
                let args: Vec<Ty> = (0..self.cx.count_of_params(d)).map(|_| self.s.infer.fresh(Kind::Any, span)).collect();
                Base::Ty(self.cx.expand_alias(d, &args, span, &mut self.diags, 0))
            }
            DefKind::Service => {
                let args: Vec<Ty> = self.cx.p.services[&d].generics.params.iter().map(|_| self.s.infer.fresh(Kind::Any, span)).collect();
                Base::Service(Ty::new(TyKind::Service(d, intern_tys(&args))))
            }
            DefKind::Trait => Base::Trait(d),
            _ => Base::Bad,
        }
    }
    pub fn path_type(&mut self, p: ast::Path) -> Ty {
        let env = self.env();
        self.cx.lower_path_ty(self.ast, env, p, &mut Sink { diags: &mut self.diags, infer: Some(&mut self.s.infer) })
    }

    pub fn value_name(&mut self, name: ast::Ident, want: Ty) -> Option<Value> {
        if self.cx.asks(name) {
            self.offer_values(want);
        }
        let v = self.find_value(name, want)?;
        if self.cx.uses.is_some() {
            self.note_value(name, &v);
        }
        Some(v)
    }
    fn note_value(&self, name: ast::Ident, v: &Value) {
        let meaning = match *v {
            Value::Local(l) => self.local_meaning(l),
            Value::Fn(d) | Value::Const(d) | Value::Struct(d) => Meaning::Def(d),
            Value::ConstParam(_) => Meaning::TypeParam,
            Value::Variant(d, i) => Meaning::Variant(d, i),
            Value::Result(_) | Value::Bad => return,
        };
        self.cx.note(name, meaning);
    }
    pub fn local_meaning(&self, l: LocalId) -> Meaning {
        let local = &self.body.locals[l];
        let changes = matches!(local.kind, LocalKind::MutBorrow | LocalKind::Param(Mode::Mut));
        Meaning::Local { declared: local.span.lo, mutable: local.mutable || changes, param: matches!(local.kind, LocalKind::Param(_)) }
    }
    pub fn find_value(&mut self, name: ast::Ident, want: Ty) -> Option<Value> {
        if let Some(l) = self.find_local(name.sym) {
            return Some(if name.sym == sym::RESULT { Value::Result(l) } else { Value::Local(l) });
        }
        let upper = name.sym.as_str().as_bytes()[0].is_ascii_uppercase();
        if upper {
            if want != NO
                && let w = self.see_through(self.s.infer.shallow(want))
                && let Some((d, _)) = w.as_adt()
                && let Some(v) = self.variant_named(w, name.sym)
            {
                return Some(Value::Variant(d, v));
            }
            if let Some(i) = self.cx.param_index(self.env(), name.sym)
                && let GenericKind::Const(_) = self.generics.params[i as usize].kind
            {
                return Some(Value::ConstParam(Ty::param(i, name.sym)));
            }
        }
        let n = self.cx.lookup(self.scope, name.sym, VAL | VARIANT | TY);
        self.names_value(n).or_else(|| if upper { self.own_variant(name.sym).map(|(d, v)| Value::Variant(d, v)).or_else(|| self.lang_variant(name.sym)) } else { None })
    }
    pub fn own_variant(&self, name: Symbol) -> Option<(DefId, u32)> {
        let home = self.cx.scopes[self.scope].module;
        self.cx.own_variants.get(&(home, name)).copied().filter(|v| v.0.is_some())
    }
    pub fn names_value(&self, n: Names) -> Option<Value> {
        if n.val.is_some() {
            return match self.cx.p.defs[n.val].kind {
                DefKind::Fn => Some(Value::Fn(n.val)),
                DefKind::Law if self.spec || self.cx.p.laws[&n.val].sampled => Some(Value::Fn(n.val)),
                DefKind::Const => Some(Value::Const(n.val)),
                _ => None,
            };
        }
        if n.variant.0.is_some() {
            return Some(Value::Variant(n.variant.0, n.variant.1));
        }
        (n.ty.is_some() && self.cx.p.defs[n.ty].kind == DefKind::Struct).then_some(Value::Struct(n.ty))
    }
    pub fn lang_variant(&self, name: Symbol) -> Option<Value> {
        for d in [self.cx.lang.option, self.cx.lang.result] {
            if let Some(a) = self.cx.p.adts.get(&d)
                && let Some(i) = a.variants.iter().position(|v| v.name == name)
            {
                return Some(Value::Variant(d, i as u32));
            }
        }
        None
    }
    pub fn module_value(&mut self, m: DefId, name: ast::Ident) -> Value {
        let home = self.cx.scopes[self.scope].module;
        match self.cx.member(home, home, m, name, &mut self.diags) {
            Some(n) => match self.names_value(n) {
                Some(v) => v,
                None => {
                    self.diags.push(Diag::error("E0111", name.span, format!("`{}` is not a value", name.sym)));
                    Value::Bad
                }
            },
            None => Value::Bad,
        }
    }

    fn no_self(&self, span: Span) -> Diag {
        let owner = &self.cx.p.defs[self.owner];
        if self.self_ty.is_some() && owner.kind == DefKind::Fn {
            return Diag::error("E0111", span, format!("`{}` has no `self`", owner.name)).label(owner.span, "to make this a method, add `self` as the first parameter");
        }
        Diag::error("E0111", span, "there is no `self` outside of a method").note("methods are declared in `impl Type { .. }`, with `self` as the first parameter")
    }
    pub fn unknown_value(&mut self, name: ast::Ident) {
        if name.sym == sym::SELF_VALUE {
            let d = self.no_self(name.span);
            return self.diags.push(d);
        }
        if let Some(word) = vocabulary::value(name.sym.as_str()) {
            if let Some(w) = word.1.filter(|w| ["Map", "Set", "Vec"].contains(w) && self.cx.sm.text(Span::new(name.span.lo, name.span.hi + 1)).ends_with('(')) {
                let d = Diag::error("E0111", name.span, format!("there is no `{}` in scope", name.sym));
                return self.diags.push(d.note(format!("`{w}.new()` makes an empty one")));
            }
            let d = foreign_word(Diag::error("E0111", name.span, format!("there is no `{}` in scope", name.sym)), word);
            self.diags.push(d);
            let service = word.1.and_then(|w| w.split_once('.')).map(|w| self.cx.lookup(self.scope, Symbol::intern(w.0), TY).ty);
            if let Some(s) = service.filter(|d| self.cx.p.services.contains_key(d)) {
                self.use_service(Ty::new(TyKind::Service(s, &[])), name.span, None);
            }
            return;
        }
        let mut best = Closest::new(name.sym.as_str());
        for (n, _) in &self.undo {
            if self.find_local(*n).is_some() {
                best.offer(*n);
            }
        }
        if let Some(s) = self.cx.suggest(self.scope, name.sym, VAL | VARIANT).filter(|s| !self.is_a_macro(*s)) {
            best.offer(s);
        }
        let d = Diag::error("E0111", name.span, format!("there is no `{}` in scope", name.sym));
        let d = match self.cx.import_missing(d, self.scope, name.sym, TY | VAL) {
            Ok(d) => return self.diags.push(d),
            Err(d) => d,
        };
        let mut owners: Vec<String> = self.cx.p.adts.iter().filter(|(_, a)| a.is_enum && a.variants.iter().any(|v| v.name == name.sym)).filter(|(d, _)| !self.cx.in_std(**d) || self.cx.lookup(self.scope, self.cx.p.defs[**d].name, TY).ty == **d).map(|(d, _)| format!("`{}.{}`", self.cx.name(*d), name.sym)).collect();
        owners.sort();
        owners.truncate(3);
        let d = if owners.is_empty() { did_you_mean(d, best.get()) } else { d.note(format!("write {}", owners.join(" or "))) };
        let d = self.counted(d, name.sym);
        let d = if self.self_ty.is_some() && self.has_member(name.sym) { d.note(format!("write `self.{}`", name.sym)) } else { d };
        self.diags.push(d);
    }
    fn is_a_macro(&self, name: Symbol) -> bool {
        let d = self.cx.lookup(self.scope, name, VAL).val;
        d.is_some() && self.cx.p.fns.get(&d).is_some_and(|f| matches!(f.flavor, dream_thir::FnFlavor::Macro))
    }
    fn has_member(&self, name: Symbol) -> bool {
        let Some(t) = self.self_ty else { return false };
        let Some(h) = head_key(t) else { return false };
        self.cx.inherent.contains_key(&(h, name)) || t.as_adt().is_some_and(|(d, _)| self.cx.p.adts.get(&d).is_some_and(|a| !a.is_enum && a.variants[0].fields.iter().any(|f| f.name == name)))
    }

    pub fn path(&mut self, p: ast::Path, want: Ty) -> ExprId {
        let segs = &self.ast.segs[p.segs];
        let [seg] = segs else {
            return self.long_path(p, want);
        };
        let v = match self.value_name(seg.name, want) {
            Some(v) => v,
            None => {
                if self.cx.lookup(self.scope, seg.name.sym, TY | MODULE).is_empty() && primitive(seg.name.sym).is_none() && self.cx.param_index(self.env(), seg.name.sym).is_none() {
                    self.unknown_value(seg.name);
                } else {
                    self.diags.push(Diag::error("E0111", p.span, format!("`{}` is not a value", seg.name.sym)));
                }
                return self.error(p.span);
            }
        };
        self.value(v, seg.args, want, p.span)
    }
    fn long_path(&mut self, p: ast::Path, want: Ty) -> ExprId {
        let segs = &self.ast.segs[p.segs];
        let last = segs[segs.len() - 1];
        let head = ast::Path { segs: p.segs.sub(0, segs.len() - 1), span: p.span };
        let env = self.env();
        if let Some(TypeRes::Def(_) | TypeRes::Ty(_)) = self.cx.type_if_known(self.ast, env, head) {
            let t = self.path_type(head);
            if self.cx.asks(last.name) {
                self.offer_statics(Base::Ty(t));
            }
            return self.type_member(t, last.name, want, p.span);
        }
        match self.cx.module_path(self.scope, segs, &mut self.diags) {
            Some((n, _)) => match self.names_value(n) {
                Some(v) => self.value(v, last.args, want, p.span),
                None => {
                    self.diags.push(Diag::error("E0111", p.span, format!("`{}` is not a value", self.ast.path_string(p))));
                    self.error(p.span)
                }
            },
            None => self.error(p.span),
        }
    }

    pub fn value(&mut self, v: Value, targs: List<GenericArg>, want: Ty, span: Span) -> ExprId {
        match v {
            Value::Local(l) | Value::Result(l) => {
                if self.early.is_some_and(|from| l.0 < from as u32) {
                    self.diags.push(Diag::error("E0305", span, format!("`{}` is only known when the program runs, not at compile time", self.body.locals[l].name)));
                    return self.error(span);
                }
                let ty = self.body.locals[l].ty;
                let v = self.push(ExprKind::Local(l), ty, span);
                if let TyKind::MutRef(t) = self.s.infer.shallow(ty).kind()
                    && (self.names_a_cell(v) || !matches!(self.s.infer.shallow(t).kind(), TyKind::Slice(_)))
                {
                    return self.push(ExprKind::Coerce(Coercion::Through, v), t, span);
                }
                self.unveiled(v, self.body.locals[l].name)
            }
            Value::Const(d) => {
                let ty = self.cx.p.consts[&d];
                self.push(ExprKind::Const(d, &[]), ty, span)
            }
            Value::ConstParam(t) => {
                let TyKind::Param(i, _) = t.kind() else { unreachable!() };
                let GenericKind::Const(ty) = self.generics.params[i as usize].kind else { unreachable!() };
                self.push(ExprKind::ConstParam(t), ty, span)
            }
            Value::Fn(d) => self.fn_item(d, targs, want, span),
            Value::Struct(d) => {
                if self.cx.p.adts[&d].variants[0].fields.is_empty() {
                    return self.construct_unit(d, 0, want, span);
                }
                self.diags.push(Diag::error("E0111", span, format!("`{0}` is a struct; build one with `{0} {{ .. }}`", self.cx.name(d))));
                self.error(span)
            }
            Value::Variant(d, i) => {
                let v = &self.cx.p.adts[&d].variants[i as usize];
                if v.fields.is_empty() {
                    return self.construct_unit(d, i, want, span);
                }
                let shape = if v.tuple { "(..)" } else { " { .. }" };
                self.diags.push(Diag::error("E0202", span, format!("variant `{0}` carries data: write `{0}{shape}`", v.name)));
                self.error(span)
            }
            Value::Bad => self.error(span),
        }
    }
    pub fn runs_too_late(&mut self, d: DefId, span: Span) -> bool {
        let name = self.cx.name(d);
        let problem = match self.cx.p.fns[&d].flavor {
            dream_thir::FnFlavor::Macro if self.cx.p.fns[&d].params.len() == 2 => Diag::error("E0305", span, format!("`{name}` is an attribute")).note(format!("write `@{name}` above the item it is for")),
            dream_thir::FnFlavor::Macro => Diag::error("E0305", span, format!("`{name}` is a macro")).note(format!("write `{name}! {{ .. }}`")),
            dream_thir::FnFlavor::Comptime if self.early.is_none() => Diag::error("E0305", span, format!("`{name}` only runs at compile time")).note("write `comptime` before the expression"),
            _ => return false,
        };
        self.diags.push(problem);
        true
    }
    fn fn_item(&mut self, d: DefId, targs: List<GenericArg>, want: Ty, span: Span) -> ExprId {
        if self.runs_too_late(d, span) {
            return self.error(span);
        }
        let sig = &self.cx.p.fns[&d];
        let borrows_callback = |t: Ty| {
            let bound = match t.kind() {
                TyKind::Param(i, _) => match sig.generics.params[i as usize].kind {
                    GenericKind::Implicit(b) => b,
                    _ => t,
                },
                _ => t,
            };
            matches!(bound.kind(), TyKind::Fn(f) if f.kind.is_borrowed())
        };
        if sig.params.iter().any(|q| borrows_callback(q.ty)) {
            let name = self.cx.name(d);
            self.diags.push(Diag::error("E0212", span, format!("`{name}` takes a borrowed callback, so it can be called but not used as a value")).note(format!("write a closure that calls it: `|..| {name}(..)`")));
            return self.error(span);
        }
        if want != NO
            && let TyKind::Fn(ft) = self.s.infer.shallow(want).kind()
            && ft.kind == FnKind::Owned
            && !sig.needs.is_empty()
            && targs.is_empty()
        {
            return self.eta(Value::Fn(d), None, ft, span);
        }
        let mut inst = self.fresh_args(&sig.generics);
        self.explicit_args(d, sig, &mut inst, targs, span);
        self.require_of_a_value(sig, &inst, span);
        self.check_ghost(d, sig, span);
        let ps: Vec<(Mode, Ty)> = sig.params.iter().map(|p| (p.mode, p.ty.subst(&inst))).collect();
        if !sig.needs.is_empty() || sig.intrinsic.is_some() {
            let ty = Ty::func_from(FnKind::Many, &ps, sig.ret.subst(&inst), &[], &sig.fails, &self.origins_of_a_value(sig));
            let TyKind::Fn(ft) = ty.kind() else { unreachable!() };
            return self.eta(Value::Fn(d), Some(inst), ft, span);
        }
        let ty = Ty::func_from(FnKind::Many, &ps, sig.ret.subst(&inst), &[], &sig.fails, &self.origins_of_a_value(sig));
        self.push(ExprKind::FnItem(d, intern_tys(&inst)), ty, span)
    }
    pub fn origins_of_a_value(&self, sig: &FnSig) -> Vec<Origin> {
        let all = sig.params.iter().enumerate().take(Origin::MOST).filter(|(_, q)| q.mode != Mode::Move).fold(0, |a, (i, _)| a | 1u32 << i);
        let may_borrow = |t: &Ty| !crate::owned::is_owned_in(&self.cx.p, &sig.generics.bounds, *t);
        let mut from = Origin::in_types(&sig.from);
        if all != 0 && Origin::of(&sig.from, Origin::RESULT).is_none() && may_borrow(&sig.ret) {
            from.push(Origin { into: Origin::RESULT, from: all });
        }
        if all != 0 && sig.fails.iter().any(may_borrow) {
            from.push(Origin { into: Origin::ERROR, from: Origin::of(&sig.from, Origin::ERROR).unwrap_or(all) & !Origin::ALLOC });
        }
        from
    }
    pub fn construct_unit(&mut self, d: DefId, variant: u32, want: Ty, span: Span) -> ExprId {
        let ty = self.adt_instance(d, want);
        self.well_formed(ty, span);
        self.push(ExprKind::Adt { variant, fields: List::EMPTY, base: ExprId::NONE }, ty, span)
    }
    pub fn adt_instance(&mut self, d: DefId, want: Ty) -> Ty {
        let g = &self.cx.p.adts[&d].generics;
        if g.params.is_empty() {
            return Ty::adt(d, &[]);
        }
        if want != NO {
            let w = self.s.infer.shallow(want);
            if let Some((x, _)) = w.as_adt()
                && x == d
            {
                return w;
            }
        }
        let args = self.fresh_args(g);
        Ty::adt(d, &args)
    }

    pub fn field_expr(&mut self, e: ast::ExprId, base: ast::ExprId, name: ast::Ident, want: Ty) -> ExprId {
        let span = self.ast.exprs[e].span;
        if let Some(b) = self.static_base(base) {
            if self.cx.asks(name) {
                self.offer_statics(b);
            }
            return match b {
                Base::Module(m) => {
                    let v = self.module_value(m, name);
                    self.value(v, List::EMPTY, want, span)
                }
                Base::Ty(t) => self.type_member(t, name, want, span),
                Base::Service(s) => self.service_call(s, name, List::EMPTY, List::EMPTY, want, span),
                Base::Trait(_) => {
                    self.diags.push(Diag::error("E0111", span, "a trait has no values; name the type instead"));
                    self.error(span)
                }
                Base::Bad => self.error(span),
            };
        }
        let b = self.expr(base, NO);
        self.member(b, name, want, span)
    }
    fn type_member(&mut self, t: Ty, name: ast::Ident, want: Ty, span: Span) -> ExprId {
        if let Some((d, _)) = t.as_adt()
            && let Some(v) = self.variant_named(t, name.sym)
        {
            self.cx.note(name, Meaning::Variant(d, v));
            if !self.cx.p.adts[&d].variants[v as usize].fields.is_empty() {
                return self.value(Value::Variant(d, v), List::EMPTY, want, span);
            }
            self.well_formed(t, span);
            return self.push(ExprKind::Adt { variant: v, fields: List::EMPTY, base: ExprId::NONE }, t, span);
        }
        let found = self.find_static(t, name.sym, name.span);
        if let Some(t) = &found {
            self.check_visible(t.def, name);
        }
        match found {
            Some(Target { def, inst, .. }) if self.cx.p.defs[def].kind == DefKind::Const => {
                self.cx.note_def(name, def);
                let ty = self.normalize(self.cx.p.consts[&def].subst(&inst));
                self.push(ExprKind::Const(def, intern_tys(&inst)), ty, span)
            }
            Some(t) => {
                let sig = &self.cx.p.fns[&t.def];
                if sig.params.is_empty() {
                    return self.call(t, None, List::EMPTY, List::EMPTY, want, span, name.span);
                }
                self.diags.push(Diag::error("E0111", span, format!("`{}` is a function; call it with `{}(..)`", name.sym, name.sym)));
                self.error(span)
            }
            None => {
                self.no_member(t, name, true, None);
                self.error(span)
            }
        }
    }
}
