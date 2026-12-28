use crate::choices::Place;
use crate::cx::*;
use crate::from::Stated;
use crate::uses::{Meaning, Reader, read_by};
use crate::vocabulary;
use crate::infer::{Fresh, Kind};
use crate::resolve::LARGEST;
use dream_ast as ast;
use dream_ast::{Ast, BinOp, ExprKind, GenericArg, ItemKind, TyKind as A, UnOp};
use dream_base::{Seldom, Diag, Span, Symbol, sym};
use dream_thir::{Bound, DefId, DefKind, FnKind, GenericKind, Generics, IntTy, Mode, TraitRef, Ty, TyKind, intern_tys};
use std::cell::RefCell;

#[derive(Clone, Copy)]
pub struct TyEnv<'e> {
    pub scope: ScopeId,
    pub generics: &'e Generics,
    pub self_ty: Option<Ty>,
    pub assoc: &'e [(Symbol, Ty)],
}
pub struct Sink<'e> {
    pub diags: &'e mut Vec<Diag>,
    pub infer: Option<&'e mut (dyn Fresh + 'e)>,
}

pub fn mode(m: ast::Mode) -> Mode {
    match m {
        ast::Mode::Read => Mode::Read,
        ast::Mode::Mut => Mode::Mut,
        ast::Mode::Move => Mode::Move,
    }
}
macro_rules! primitives {
    ($($name:ident)*) => {
        pub const PRIMITIVES: &[Symbol] = &[$(sym::$name),*];
        pub fn primitive(s: Symbol) -> Option<Ty> {
            Some(match s {
                $(sym::$name => Ty::$name,)*
                _ => return None,
            })
        }
    };
}
primitives! { I8 I16 I32 I64 ISIZE U8 U16 U32 U64 USIZE F32 F64 BOOL CHAR STR NEVER }
const ALIAS_DEPTH: u32 = 64;
const MAX_LINKS: usize = 1000;

#[derive(Default)]
struct Aliases {
    open: Vec<DefId>,
    broken: bool,
}
thread_local! {
    static ALIASES: RefCell<Aliases> = RefCell::default();
}

pub fn assigned(a: &Ast, bound: ast::TyId) -> impl Iterator<Item = (ast::Ident, ast::TyId)> {
    let args = match a.tys[bound].kind {
        A::Path(p) => a.segs[p.segs].last().map_or(&[][..], |s| &a.generic_args[s.args]),
        _ => &[],
    };
    args.iter().filter_map(|g| if let GenericArg::Is(name, t) = g { Some((*name, *t)) } else { None })
}

pub fn too_large(span: Span) -> Diag {
    Diag::error("E0249", span, format!("this type is too large: it is made of more than {LARGEST} parts")).note("a type that holds the one before it twice doubles at every step; declare a `struct` for the repeated part, or keep the values in a list")
}
thread_local!(static TYPE_WANTED: RefCell<Vec<DefId>> = const { RefCell::new(vec![]) });

const RUN_TIME_LENGTH: &str = "a length known only at run time needs a `Vec`: `let xs: Vec<u8> = [0; n]`";

impl Cx<'_> {
    pub fn lower_ty(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink) -> Ty {
        let r = self.ty_at(a, env, t, s, 0);
        if let TyKind::Adt(d, _) = r.kind()
            && d == self.lang.iter
        {
            s.diags.push(Diag::error("E0211", a.tys[t].span, "an `Iter` can only be a parameter or a return type").note("collect it into a `Vec`, or make the enclosing item generic over the iterator"));
            return Ty::ERROR;
        }
        r
    }
    pub fn lower_top_ty(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink) -> Ty {
        self.ty_at(a, env, t, s, 0)
    }

    fn ty_at(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink, depth: u32) -> Ty {
        let ast::Ty { kind, span } = a.tys[t];
        match kind {
            A::Error | A::MacroCall { .. } => Ty::ERROR,
            A::Any(traits) => self.lower_any(a, env, traits, span, s),
            A::View(x) => Ty::view(self.inner_ty(a, env, x, s, depth)),
            A::Shared(_) => {
                s.diags.push(Diag::error("E0213", span, "`shared` stands before a service that a function needs, not before a type").note("`needs shared Alloc` asks for a handler that several threads may use at once"));
                Ty::ERROR
            }
            A::Infer => match &mut s.infer {
                Some(i) => i.fresh(Kind::Any, span),
                None => {
                    s.diags.push(Diag::error("E0210", span, "`_` is not allowed here; write the type"));
                    Ty::ERROR
                }
            },
            A::Path(p) => self.path_ty(a, env, p, s, depth),
            A::Slice(e) => Ty::slice(self.inner_ty(a, env, e, s, depth)),
            A::Array(e, n) => {
                let el = self.inner_ty(a, env, e, s, depth);
                let n = self.array_length(a, env, n, s);
                Ty::new(TyKind::Array(el, n))
            }
            A::Tuple(ts) => {
                let v: Vec<Ty> = a.ty_lists[ts].iter().map(|t| self.inner_ty(a, env, *t, s, depth)).collect();
                Ty::tuple(&v)
            }
            A::Option(e) => {
                let e = self.inner_ty(a, env, e, s, depth);
                self.lang_adt(self.lang.option, "Option", &[e], span, s.diags)
            }
            A::Mut(e) => Ty::mut_ref(self.inner_ty(a, env, e, s, depth).lent_behind()),
            A::Fn { kind, params, ret, from, needs, fails, fails_from, like } => {
                let ps: Vec<(Mode, Ty)> = a.fn_ty_params[params].iter().map(|p| (mode(p.mode), self.handed_ty(a, env, p.ty, s, depth))).collect();
                let ret = if ret.is_some() { self.callback_result(a, env, ret, s, depth) } else { Ty::UNIT };
                let mut handed = vec![];
                if matches!(kind, ast::FnTyKind::Owned) {
                    let (needs, shared) = self.lower_needs(a, env, needs, s);
                    handed = needs;
                    if let Some(x) = shared.first() {
                        let x = self.show(*x);
                        s.diags.push(Diag::error("E0213", span, format!("the type of a callback cannot ask for a shared `{x}`")).note(format!("a callback that starts parallel work provides the `{x}` for it itself")));
                    }
                    handed.sort_by_key(|t| if let TyKind::Service(d, _) = t.kind() { d.0 } else { 0 });
                } else if let Some(n) = a.ty_lists[needs].first() {
                    let borrowed = "a callback uses the services of the function it is written in: leave `needs` out";
                    let d = Diag::error("E0300", a.tys[*n].span, "a callback type does not list services");
                    let whole = a.tys[t].span;
                    s.diags.push(match self.sm.text(whole).strip_prefix("static ") {
                        Some(rest) => d.note("the address of a function says nothing about who serves it; a `move fn` is served where it is called").replace(whole, format!("move {rest}")),
                        None => d.note(borrowed),
                    });
                }
                let fails = self.lower_fails(a, env, fails, s);
                let kind = match kind {
                    ast::FnTyKind::Many => FnKind::Many,
                    ast::FnTyKind::Once => FnKind::Once,
                    ast::FnTyKind::Owned => FnKind::Owned,
                    ast::FnTyKind::Address => FnKind::Address,
                };
                let stated: Vec<Stated> = a.fn_ty_params[params].iter().zip(&ps).zip(0..).map(|((p, q), into)| crate::from::stated(self, &env.generics.bounds, into, p.name.sym, *q, p.from)).collect();
                let known = s.diags.len();
                let from = crate::from::clauses(a, &stated, [from, fails_from], false, false, s.diags);
                s.diags[known..].iter_mut().for_each(|d| d.notes.push("in a type `fn(..)`, `from` speaks of the parameters of that type; brackets around it end that: `(fn() -> str) from text`".to_string()));
                let like = match like {
                    Some(p) => match self.function_named(a, env, p, "after `like` stands the function whose `requires` and `ensures` hold for every function with an address of this type", s.diags) {
                        Some(d) => d,
                        None => return Ty::ERROR,
                    },
                    None => DefId::NONE,
                };
                Ty::func_like(kind, &ps, ret, &handed, &fails, &from, like)
            }
        }
    }
    pub fn function_named(&self, a: &Ast, env: TyEnv, p: ast::Path, why: &str, diags: &mut Vec<Diag>) -> Option<DefId> {
        let segs = &a.segs[p.segs];
        let d = match segs {
            [one] => {
                let n = self.lookup(env.scope, one.name.sym, VAL);
                if n.val.is_some() {
                    self.note_def(one.name, n.val);
                }
                n.val
            }
            _ => self.module_path(env.scope, segs, diags)?.0.val,
        };
        if d.is_some() && self.p.defs[d].kind == DefKind::Fn && segs.iter().all(|s| s.args.is_empty()) {
            return Some(d);
        }
        diags.push(Diag::error("E0308", p.span, format!("`{}` is not a function", a.path_string(p))).note(why));
        None
    }
    fn callback_result(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink, depth: u32) -> Ty {
        let r = self.ty_at(a, env, t, s, depth);
        if matches!(r.kind(), TyKind::Adt(d, _) if d == self.lang.iter && d.is_some()) { r } else { self.storable(a, t, r, s) }
    }
    fn inner_ty(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink, depth: u32) -> Ty {
        let r = self.ty_at(a, env, t, s, depth);
        self.storable(a, t, r, s)
    }
    fn handed_ty(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink, depth: u32) -> Ty {
        let r = self.ty_at(a, env, t, s, depth);
        let TyKind::Fn(f) = r.kind() else { return self.storable(a, t, r, s) };
        if !f.kind.is_borrowed() {
            return r;
        }
        let span = a.tys[t].span;
        let d = Diag::error("E0212", span, "a callback cannot take a borrowed callback").note("one that was made before with `move` can be lent to it: `view (move fn(..))`");
        let text = self.sm.text(span);
        s.diags.push(if text.starts_with("fn") { d.replace(span, format!("view (move {text})")) } else { d });
        Ty::view(Ty::func(FnKind::Owned, f.params, f.ret, f.needs, f.fails))
    }
    fn storable(&self, a: &Ast, t: ast::TyId, r: Ty, s: &mut Sink) -> Ty {
        match r.kind() {
            TyKind::Adt(d, _) if d == self.lang.iter && d.is_some() => {
                s.diags.push(Diag::error("E0211", a.tys[t].span, "an `Iter` cannot be stored inside another type").note("collect it into a `Vec`, or make the enclosing item generic over the iterator"));
                Ty::ERROR
            }
            TyKind::Fn(f) if f.kind.is_borrowed() => {
                s.diags.push(Diag::error("E0212", a.tys[t].span, "a borrowed callback can only be a parameter").note("write `static fn(..)` for the address of a function, as in a table of functions, or `move fn(..)` for an owned callback; both can be stored"));
                Ty::ERROR
            }
            _ => r,
        }
    }

    pub fn lang_adt(&self, d: DefId, name: &str, args: &[Ty], span: Span, diags: &mut Vec<Diag>) -> Ty {
        if d.is_none() {
            diags.push(Diag::error("E0199", span, format!("the standard library does not define `{name}`")));
            return Ty::ERROR;
        }
        Ty::adt(d, args)
    }
    pub fn lower_needs(&self, a: &Ast, env: TyEnv, l: dream_base::List<ast::TyId>, s: &mut Sink) -> (Vec<Ty>, Vec<Ty>) {
        let (mut needs, mut shared) = (vec![], vec![]);
        for t in &a.ty_lists[l] {
            let (named, by_threads) = if let A::Shared(x) = a.tys[*t].kind { (x, true) } else { (*t, false) };
            let service = self.lower_service(a, env, named, s);
            for l in [Some(&mut needs), by_threads.then_some(&mut shared)].into_iter().flatten() {
                if service != Ty::ERROR && !l.contains(&service) {
                    l.push(service);
                }
            }
        }
        (needs, shared)
    }
    pub fn lower_service(&self, a: &Ast, env: TyEnv, t: ast::TyId, s: &mut Sink) -> Ty {
        let span = a.tys[t].span;
        if let A::Path(p) = a.tys[t].kind {
            let r = self.type_path(a, env, p, s.diags);
            return match r {
                TypeRes::Def(d) if self.p.defs[d].kind == DefKind::Service => {
                    let args = self.path_args(a, env, d, p, s, 0);
                    Ty::new(TyKind::Service(d, dream_thir::intern_tys(&args)))
                }
                TypeRes::Error => Ty::ERROR,
                _ => {
                    s.diags.push(Diag::error("E0213", span, format!("`{}` is not a service", a.path_string(p))));
                    Ty::ERROR
                }
            };
        }
        let d = Diag::error("E0213", span, "expected the name of a service");
        s.diags.push(if let A::Shared(_) = a.tys[t].kind { d.note("`shared` stands only in the `needs` of a function") } else { d });
        Ty::ERROR
    }
    pub fn lower_fails(&self, a: &Ast, env: TyEnv, l: dream_base::List<ast::TyId>, s: &mut Sink) -> Vec<Ty> {
        a.ty_lists[l].iter().map(|t| self.inner_ty(a, env, *t, s, 0)).filter(|t| *t != Ty::ERROR).collect()
    }

    pub fn param_index(&self, env: TyEnv, name: Symbol) -> Option<u32> {
        env.generics.params.iter().rposition(|g| g.name == name && g.is_named).map(|i| i as u32)
    }

    fn named_type(&self, env: TyEnv, name: ast::Ident) -> Option<TypeRes> {
        if self.asks(name) {
            self.offer_types(env);
        }
        if name.sym == sym::SELF_TYPE {
            return env.self_ty.map(TypeRes::Ty);
        }
        if let Some(i) = self.param_index(env, name.sym) {
            self.note(name, Meaning::TypeParam);
            return Some(TypeRes::Ty(Ty::param(i, name.sym)));
        }
        let n = self.lookup(env.scope, name.sym, TY);
        if n.ty.is_some() {
            self.note_def(name, n.ty);
            return Some(TypeRes::Def(n.ty));
        }
        let is_builtin = name.sym == sym::PTR || name.sym == sym::SIMD;
        primitive(name.sym).map(TypeRes::Ty).or_else(|| is_builtin.then_some(TypeRes::Builtin(name.sym)))
    }
    pub fn type_if_known(&self, a: &Ast, env: TyEnv, p: ast::Path) -> Option<TypeRes> {
        let known = match &a.segs[p.segs] {
            [only] => self.named_type(env, only.name)?,
            _ => self.type_path(a, env, p, &mut vec![]),
        };
        (!matches!(known, TypeRes::Error)).then_some(known)
    }
    pub fn type_path(&self, a: &Ast, env: TyEnv, p: ast::Path, diags: &mut Vec<Diag>) -> TypeRes {
        let segs = &a.segs[p.segs];
        let first = segs[0].name;
        if segs.len() == 1 {
            return self.named_type(env, first).unwrap_or_else(|| {
                let of_self = || Diag::error("E0214", first.span, "`Self` is only available inside a trait or an impl");
                diags.push(if first.sym == sym::SELF_TYPE { of_self() } else { self.unknown_type(env, first) });
                TypeRes::Error
            });
        }
        let head = if first.sym == sym::SELF_TYPE { env.self_ty } else { self.param_index(env, first.sym).map(|i| Ty::param(i, first.sym)) };
        if let Some(t) = head {
            let mut t = t;
            for s in &segs[1..] {
                t = self.projection(env, t, s.name, diags);
            }
            return if t == Ty::ERROR { TypeRes::Error } else { TypeRes::Ty(t) };
        }
        if self.lookup(env.scope, first.sym, MODULE).module.is_none() && (self.lookup(env.scope, first.sym, TY).ty.is_some() || primitive(first.sym).is_some()) {
            let head = ast::Path { segs: dream_base::List::new(p.segs.start, 1), ..p };
            let mut t = self.path_ty(a, env, head, &mut Sink { diags, infer: None }, 0);
            for s in &segs[1..] {
                if t == Ty::ERROR {
                    return TypeRes::Error;
                }
                t = self.projection(env, t, s.name, diags);
            }
            return if t == Ty::ERROR { TypeRes::Error } else { TypeRes::Ty(t) };
        }
        match self.module_path(env.scope, segs, diags) {
            Some((n, _)) if n.ty.is_some() => TypeRes::Def(n.ty),
            Some(_) => {
                diags.push(Diag::error("E0110", p.span, format!("`{}` is not a type", a.path_string(p))));
                TypeRes::Error
            }
            None => TypeRes::Error,
        }
    }
    pub fn unknown_type(&self, env: TyEnv, name: ast::Ident) -> Diag {
        let mut best = Closest::new(name.sym.as_str());
        env.generics.params.iter().for_each(|g| best.offer(g.name));
        self.suggest(env.scope, name.sym, TY).into_iter().for_each(|s| best.offer(s));
        ["i64", "u64", "u32", "i32", "usize", "bool", "str", "char", "f64", "u8"].iter().for_each(|s| best.offer(Symbol::intern(s)));
        let d = Diag::error("E0110", name.span, format!("there is no type `{}` in scope", name.sym));
        if let Some(word) = vocabulary::ty(name.sym.as_str()) {
            return foreign_word(d, word);
        }
        let with = Span::new(name.span.hi, name.span.hi + ".with(".len() as u32);
        let function = Symbol::intern(&dream_expand::snake(name.sym.as_str()));
        let known = self.lookup(env.scope, function, VAL).val;
        if known.is_some() && self.sm.text(with) == ".with(" {
            let attributes = &self.ast(known).attrs[self.item(known).attrs];
            let is_kernel = attributes.iter().any(|a| self.sm.text(a.span).starts_with("@shader.kernel"));
            return if is_kernel { d.note(format!("a function for the graphics card has its own name now, and `times` says how often it runs: `{function}.times(count, ..)`")).replace(name.span.to(Span::new(with.lo, with.hi - 1)), format!("{function}.times")) } else { did_you_mean(d, Some(function)) };
        }
        let d = match self.import_missing(d, env.scope, name.sym, TY) {
            Ok(d) => return d,
            Err(d) => d,
        };
        match name.sym.as_str() {
            s if s.len() <= 2 && s.bytes().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit()) => d.note(format!("a type parameter is declared first: `fn name<{s}>` or `impl<{s}>`")),
            _ => did_you_mean(d, best.get()),
        }
    }

    pub fn module_path(&self, scope: ScopeId, segs: &[ast::PathSeg], diags: &mut Vec<Diag>) -> Option<(Names, usize)> {
        let first = segs[0].name;
        let n = self.lookup(scope, first.sym, MODULE);
        if n.module.is_none() {
            let d = Diag::error("E0101", first.span, format!("there is no module `{}` in scope", first.sym));
            if let [_, _, .., last] = segs
                && first.sym.as_str() == "std"
            {
                let path = segs.iter().map(|s| s.name.sym.as_str()).collect::<Vec<_>>().join(".");
                let whole = Span::new(first.span.lo, last.name.span.hi);
                diags.push(self.with_use(d.note(format!("bring it into scope with `use {path}`")).replace(whole, last.name.sym.as_str()), &path));
                return None;
            }
            diags.push(did_you_mean(d, self.suggest(scope, first.sym, MODULE)));
            return None;
        }
        self.note_def(first, n.module);
        let home = self.scopes[scope].module;
        let writer = self.writer(home, first.sym);
        let mut cur = n.module;
        for (i, s) in segs.iter().enumerate().skip(1) {
            let n = self.member(home, writer, cur, s.name, diags)?;
            if i + 1 == segs.len() || n.module.is_none() {
                return Some((n, i));
            }
            cur = n.module;
        }
        None
    }
    pub fn member(&self, home: DefId, writer: DefId, module: DefId, name: ast::Ident, diags: &mut Vec<Diag>) -> Option<Names> {
        if self.asks(name) {
            self.offer(Place::Member, self.names_of(home, module, TY | VAL | MODULE | VARIANT));
        }
        let sc = &self.scopes[self.module_scope[&module]];
        let all = sc.names.get(&name.sym).copied().unwrap_or(Names::NONE).of_a_path();
        let mut n = if home == module { all } else { all.only_exported() };
        if n.module.is_some()
            && let Some(d) = self.hidden_module(writer, n.module, name)
        {
            n.module = DefId::NONE;
            if n.is_empty() {
                diags.push(d);
                return None;
            }
        }
        if let Some(d) = self.internal_name(n, home, name) {
            diags.push(d);
            return None;
        }
        if !n.is_empty() {
            self.note_names(name, n);
            return Some(n);
        }
        let path = self.p.path(module);
        if !all.is_empty() {
            let at = if all.ty.is_some() { all.ty } else { all.val };
            let d = Diag::error("E0103", name.span, format!("`{}` is private to module `{path}`", name.sym));
            diags.push(self.made_public(d, at, module));
            return None;
        }
        if path == "std"
            && let Some(d) = self.left_std_in_code(self.module_scope[&home], name)
        {
            diags.push(d);
            return None;
        }
        let mut c = Closest::new(name.sym.as_str());
        sc.names.iter().filter(|(_, n)| n.exported != 0).for_each(|(k, _)| c.offer(*k));
        let d = Diag::error("E0101", name.span, format!("module `{path}` has no `{}`", name.sym));
        diags.push(absent(d, &path, name.sym, c.get()));
        None
    }

    pub fn projection(&self, env: TyEnv, of: Ty, name: ast::Ident, diags: &mut Vec<Diag>) -> Ty {
        let mut givers = vec![];
        for b in env.generics.bounds.iter().filter(|b| b.ty == of) {
            self.traits_with_assoc(of, b.trait_, name.sym, &mut vec![], &mut givers);
        }
        for t in self.asked_of(of) {
            self.traits_with_assoc(of, t, name.sym, &mut vec![], &mut givers);
        }
        match givers[..] {
            [] => {}
            [t] => return Ty::new(TyKind::Assoc { of, trait_: t.def, args: t.args, name: name.sym }),
            _ => {
                let all: Vec<String> = givers.iter().map(|t| format!("`{}`", crate::print::trait_ref(&self.p, *t))).collect();
                let d = Diag::error("E0241", name.span, format!("`{}` is ambiguous: `{}` has one from each of {}", name.sym, self.show(of), all.join(" and ")));
                diags.push(d.note("keep one of these bounds, or let each trait give its type under a name of its own"));
                return Ty::ERROR;
            }
        }
        if env.self_ty == Some(of)
            && let Some(x) = env.assoc.iter().find(|x| x.0 == name.sym)
        {
            return x.1;
        }
        if !matches!(of.kind(), TyKind::Param(..) | TyKind::Assoc { .. }) {
            let asker = self.sm.file_of(name.span.lo).and_then(|f| self.sm.packages.number_of(&self.sm.file(f).module)).map(|n| n as u32);
            let is_met = |d: DefId| self.p.homes.is_empty() || self.p.worlds.meet(asker, self.p.home_of(d));
            let mut found: Vec<Ty> = self.p.impls.iter().filter(|(d, i)| i.ty == of && is_met(**d)).flat_map(|(_, i)| &i.assoc).filter(|x| x.0 == name.sym).map(|x| x.1).collect();
            found.dedup();
            match found[..] {
                [] => {}
                [t] => return t,
                _ => {
                    diags.push(Diag::error("E0241", name.span, format!("`{}` is ambiguous: several traits give `{}` such a type", name.sym, self.show(of))));
                    return Ty::ERROR;
                }
            }
            let mut asked = self.traits_that_ask(env.scope, name.sym);
            if self.knows_impls {
                asked.retain(|t| crate::resolve::assoc_type(&self.p, &env.generics.bounds, of, *t, &[], name.sym).is_some());
            }
            match asked[..] {
                [] => {}
                [trait_] => {
                    let given = Ty::new(TyKind::Assoc { of, trait_, args: &[], name: name.sym });
                    return if self.knows_impls { crate::resolve::normalize_in(&self.p, &env.generics.bounds, given) } else { given };
                }
                _ => {
                    let mut all: Vec<String> = asked.iter().map(|t| format!("`{}`", self.name(*t))).collect();
                    all.sort();
                    diags.push(Diag::error("E0241", name.span, format!("`{}` is ambiguous: `{}` may have one from each of {}", name.sym, self.show(of), all.join(" and "))));
                    return Ty::ERROR;
                }
            }
        }
        diags.push(self.no_projection(of, name));
        Ty::ERROR
    }
    pub fn no_projection(&self, of: Ty, name: ast::Ident) -> Diag {
        let d = Diag::error("E0215", name.span, format!("`{}` has no associated type `{}`", self.show(of), name.sym));
        match of.kind() {
            TyKind::Param(..) | TyKind::Assoc { .. } => d.note("add a trait bound which declares it"),
            _ => d.note("it needs an `impl` of a trait which declares it"),
        }
    }
    fn traits_that_ask(&self, mut s: ScopeId, name: Symbol) -> Vec<DefId> {
        let mut asked = vec![];
        while s.is_some() {
            let traits = self.scopes[s].names.values().map(|n| n.ty).filter(|d| d.is_some() && self.p.defs[*d].kind == DefKind::Trait && self.declared_generics(*d).is_empty());
            asked.extend(traits.filter(|d| {
                let ItemKind::Trait { items, .. } = self.item(*d).kind else { return false };
                let a = self.ast(*d);
                a.item_lists[items].iter().any(|i| matches!(a.items[*i].kind, ItemKind::TypeAlias { .. }) && a.items[*i].name.sym == name)
            }));
            s = self.scopes[s].parent;
        }
        asked.sort_unstable();
        asked.dedup();
        asked
    }
    fn asked_of(&self, t: Ty) -> Vec<TraitRef> {
        let TyKind::Assoc { of, trait_, args, name } = t.kind() else { return vec![] };
        let ItemKind::Trait { items, .. } = self.item(trait_).kind else { return vec![] };
        let a = self.ast(trait_);
        let Some(bounds) = a.item_lists[items].iter().find_map(|i| match a.items[*i].kind {
            ItemKind::TypeAlias { bounds, .. } if a.items[*i].name.sym == name => Some(bounds),
            _ => None,
        }) else {
            return vec![];
        };
        let me = Ty::param(0, sym::SELF_TYPE);
        let mut generics = self.plain_generics(trait_);
        generics.params.insert(0, dream_thir::GenericParam { name: sym::SELF_TYPE, kind: GenericKind::Type, at: dream_thir::Written::default(), is_named: true });
        let own: Vec<Ty> = generics.params.iter().enumerate().skip(1).map(|(i, p)| Ty::param(i as u32, p.name)).collect();
        generics.bounds.push(Bound { ty: me, trait_: TraitRef { def: trait_, args: intern_tys(&own) } });
        let env = TyEnv { scope: self.src[trait_].scope, generics: &generics, self_ty: Some(me), assoc: &[] };
        let full: Vec<Ty> = std::iter::once(of).chain(args.iter().copied()).collect();
        let mut out = vec![];
        self.lower_bounds(a, env, t, bounds, &mut Sink { diags: &mut vec![], infer: None }, &mut out);
        out.into_iter().map(|b| TraitRef { def: b.trait_.def, args: intern_tys(&b.trait_.args.iter().map(|x| x.subst(&full)).collect::<Vec<_>>()) }).collect()
    }
    fn traits_with_assoc(&self, of: Ty, t: TraitRef, name: Symbol, path: &mut Vec<DefId>, out: &mut Vec<TraitRef>) {
        let ItemKind::Trait { items, supers, .. } = self.item(t.def).kind else { return };
        let a = self.ast(t.def);
        if a.item_lists[items].iter().any(|i| matches!(a.items[*i].kind, ItemKind::TypeAlias { .. }) && a.items[*i].name.sym == name) {
            if !out.contains(&t) {
                out.push(t);
            }
            return;
        }
        if supers.is_empty() || path.contains(&t.def) {
            return;
        }
        path.push(t.def);
        let me = Ty::param(0, sym::SELF_TYPE);
        let generics = self.generics_with_self(t.def);
        let env = TyEnv { scope: self.src[t.def].scope, generics: &generics, self_ty: Some(me), assoc: &[] };
        let args: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
        for s in &a.ty_lists[supers] {
            if let Some(s) = self.lower_bound(a, env, me, *s, &mut Sink { diags: &mut vec![], infer: None }) {
                let s = TraitRef { def: s.def, args: intern_tys(&s.args.iter().map(|x| x.subst(&args)).collect::<Vec<_>>()) };
                self.traits_with_assoc(of, s, name, path, out);
            }
        }
        path.pop();
    }

    pub fn declares(&self, d: DefId) -> Option<Declared> {
        let kind = self.p.defs[d].kind;
        if !matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Alias | DefKind::Trait | DefKind::Service) {
            return None;
        }
        let constants: Vec<Option<Ty>> = (0..self.count_of_params(d)).map(|i| self.const_param_ty(d, i)).collect();
        let alias = if kind == DefKind::Alias { self.alias(d, Span::NONE, &mut vec![], 0) } else { Ty::ERROR };
        (kind == DefKind::Alias || !constants.is_empty()).then_some(Declared { constants, alias })
    }
    pub fn count_of_params(&self, d: DefId) -> usize {
        if self.in_library(d) { self.declared.get(&d).map_or(0, |x| x.constants.len()) } else { self.declared_generics(d).len() }
    }
    fn declared_generics(&self, d: DefId) -> &[ast::GenericParam] {
        let a = self.ast(d);
        match self.item(d).kind {
            ItemKind::Struct { generics, .. } | ItemKind::Enum { generics, .. } | ItemKind::TypeAlias { generics, .. } | ItemKind::Trait { generics, .. } | ItemKind::Service { generics, .. } => &a.generic_params[generics.params],
            _ => &[],
        }
    }

    fn path_args(&self, a: &Ast, env: TyEnv, d: DefId, p: ast::Path, s: &mut Sink, depth: u32) -> Vec<Ty> {
        let last = a.segs[p.segs].last().unwrap();
        self.generic_args(a, env, d, &a.generic_args[last.args], last.name.span, s, depth)
    }
    fn generic_args(&self, a: &Ast, env: TyEnv, d: DefId, given: &[GenericArg], span: Span, s: &mut Sink, depth: u32) -> Vec<Ty> {
        let count = self.count_of_params(d);
        let stated = given.iter().position(|g| matches!(g, GenericArg::Is(..)));
        if let Some(GenericArg::Is(name, _)) = stated.map(|i| given[i])
            && self.p.defs[d].kind != DefKind::Trait
        {
            s.diags.push(Diag::error("E0217", name.span, format!("`{} = ..` says what an associated type of a trait is, and `{}` is not a trait", name.sym, self.name(d))).note("it stands in a bound: `B: Bag<Item = usize>`"));
            return vec![Ty::ERROR; count];
        }
        let given = &given[..stated.unwrap_or(given.len())];
        if given.is_empty()
            && count > 0
            && let Some(i) = &mut s.infer
        {
            return (0..count).map(|_| i.fresh(Kind::Any, span)).collect();
        }
        if given.len() != count {
            let plural = if count == 1 { "" } else { "s" };
            let e = Diag::error("E0216", span, format!("`{}` takes {} type argument{plural}, found {}", self.name(d), count, given.len())).label(def_span(self, d), "defined here");
            let named = if given.is_empty() && !self.in_library(d) { self.declared_generics(d) } else { &[] };
            let plain = named.iter().all(|p| p.bounds.is_empty() && p.const_ty.is_none());
            let names = named.iter().map(|p| p.name.sym.as_str()).collect::<Vec<_>>().join(", ");
            s.diags.push(if named.is_empty() || !plain { e } else { e.note(format!("in an `impl` for all of them: `impl<{names}> {}<{names}>`", self.name(d))) });
            return vec![Ty::ERROR; count];
        }
        given.iter().enumerate().map(|(i, g)| self.generic_arg(a, env, *g, self.const_param_ty(d, i), s, depth)).collect()
    }
    fn const_param_ty(&self, d: DefId, i: usize) -> Option<Ty> {
        if self.in_library(d) {
            return self.declared[&d].constants[i];
        }
        let p = &self.declared_generics(d)[i];
        let env = TyEnv { scope: self.src[d].scope, generics: &crate::headers::EMPTY, self_ty: None, assoc: &[] };
        p.const_ty.is_some().then(|| self.lower_ty(self.ast(d), env, p.const_ty, &mut Sink { diags: &mut vec![], infer: None }))
    }
    pub fn generic_arg(&self, a: &Ast, env: TyEnv, g: GenericArg, constant: Option<Ty>, s: &mut Sink, depth: u32) -> Ty {
        match g {
            GenericArg::Ty(t) if let Some(want) = constant => match a.tys[t].kind {
                A::Path(p) => self.const_path(a, env, p, want, s).unwrap_or(Ty::ERROR),
                A::Infer => self.ty_at(a, env, t, s, depth),
                _ => {
                    s.diags.push(Diag::error("E0217", a.tys[t].span, "expected a constant here, found a type"));
                    Ty::ERROR
                }
            },
            GenericArg::Ty(t) => self.inner_ty(a, env, t, s, depth),
            GenericArg::Const(e) if let Some(want) = constant => self.const_arg(a, env, e, want, s),
            GenericArg::Is(name, _) => {
                s.diags.push(Diag::error("E0217", name.span, format!("`{} = ..` says what an associated type of a trait is", name.sym)).note("it stands in a bound, `B: Bag<Item = usize>`, or after `any`"));
                Ty::ERROR
            }
            GenericArg::Const(e) => {
                s.diags.push(Diag::error("E0217", a.exprs[e].span, "expected a type here, found a constant"));
                Ty::ERROR
            }
        }
    }

    pub fn lower_path_ty(&self, a: &Ast, env: TyEnv, p: ast::Path, s: &mut Sink) -> Ty {
        self.path_ty(a, env, p, s, 0)
    }
    fn path_ty(&self, a: &Ast, env: TyEnv, p: ast::Path, s: &mut Sink, depth: u32) -> Ty {
        let last = a.segs[p.segs].last().unwrap();
        match self.type_path(a, env, p, s.diags) {
            TypeRes::Error => Ty::ERROR,
            TypeRes::Ty(t) => {
                if !last.args.is_empty() {
                    s.diags.push(Diag::error("E0216", p.span, format!("`{}` takes no type arguments", last.name.sym)));
                }
                t
            }
            TypeRes::Builtin(name) => {
                if name == sym::PTR && !self.in_std(self.scopes[env.scope].module) && !self.trusts(self.scopes[env.scope].module) {
                    s.diags.push(Diag::error("E0103", p.span, "raw pointers belong into a module that begins with `@trusted`").note("elsewhere use `view T`, a slice, a `Ref`, or an index into a collection"));
                    return Ty::ERROR;
                }
                let args = &a.generic_args[last.args];
                if let ([], Some(infer)) = (args, &mut s.infer) {
                    let el = infer.fresh(Kind::Any, p.span);
                    return if name == sym::PTR { Ty::ptr(el) } else { Ty::new(TyKind::Simd(el, infer.fresh(Kind::Any, p.span))) };
                }
                match (name, args) {
                    (sym::PTR, []) if s.infer.is_some() => Ty::ptr(fresh_arg(s, p.span)),
                    (sym::SIMD, []) if s.infer.is_some() => {
                        let (el, n) = (fresh_arg(s, p.span), fresh_arg(s, p.span));
                        Ty::new(TyKind::Simd(el, n))
                    }
                    (sym::PTR, [t]) => Ty::ptr(self.generic_arg(a, env, *t, None, s, depth)),
                    (sym::SIMD, [t, n]) => {
                        let el = self.generic_arg(a, env, *t, None, s, depth);
                        let n = self.generic_arg(a, env, *n, Some(Ty::USIZE), s, depth);
                        Ty::new(TyKind::Simd(el, n))
                    }
                    _ => {
                        s.diags.push(Diag::error("E0216", p.span, if name == sym::PTR { "write `ptr<T>`" } else { "write `Simd<T, N>`" }));
                        Ty::ERROR
                    }
                }
            }
            TypeRes::Def(d) => match self.p.defs[d].kind {
                DefKind::Struct | DefKind::Enum => {
                    if self.count_of_params(d) == 0 && last.args.is_empty() {
                        return Ty::adt(d, &[]);
                    }
                    Ty::adt(d, &self.path_args(a, env, d, p, s, depth))
                }
                DefKind::Alias => {
                    let args = self.path_args(a, env, d, p, s, depth);
                    self.expand_alias(d, &args, p.span, s.diags, depth)
                }
                DefKind::Trait if d == self.lang.iter => Ty::adt(d, &self.path_args(a, env, d, p, s, depth)),
                k => {
                    let what = if k == DefKind::Trait { "a trait" } else { "a service" };
                    let mut e = Diag::error("E0218", p.span, format!("`{}` is {what}, not a type", self.name(d)));
                    if k == DefKind::Trait {
                        e = e.note(format!("take a generic parameter instead: `<T: {}>`", self.name(d)));
                    }
                    s.diags.push(e);
                    Ty::ERROR
                }
            },
        }
    }
    pub fn expand_alias(&self, d: DefId, args: &[Ty], span: Span, diags: &mut Vec<Diag>, depth: u32) -> Ty {
        let known = self.numbers.aliases.lock().unwrap().get(&d).copied();
        let ty = match known {
            Some(t) => t,
            None => self.alias(d, span, diags, depth),
        };
        let all = ty.subst(args);
        if all.size() > LARGEST {
            diags.push(too_large(span));
            return Ty::ERROR;
        }
        if !self.knows_impls || !all.has(dream_thir::flags::ASSOC) {
            return all;
        }
        let all = crate::resolve::normalize(&self.p, all);
        if let Some(missing) = self.missing_projection(all, span) {
            diags.push(missing);
            return Ty::ERROR;
        }
        all
    }
    fn alias(&self, d: DefId, span: Span, diags: &mut Vec<Diag>, depth: u32) -> Ty {
        if self.in_library(d) {
            return self.declared[&d].alias;
        }
        let ItemKind::TypeAlias { ty, .. } = self.item(d).kind else { return Ty::ERROR };
        if ty.is_none() || ALIASES.with_borrow(|a| a.broken) {
            return Ty::ERROR;
        }
        let (again, links) = ALIASES.with_borrow(|a| (a.open.contains(&d), a.open.len()));
        if again || links > MAX_LINKS {
            diags.push(if again { Diag::error("E0219", span, format!("type alias `{}` refers to itself", self.name(d))) } else { too_large(span) });
            ALIASES.with_borrow_mut(|a| a.broken = true);
            return Ty::ERROR;
        }
        let g = match self.item(d).kind {
            ItemKind::TypeAlias { generics, .. } if self.declared_generics(d).iter().any(|p| !p.bounds.is_empty()) => self.generics(self.ast(d), self.src[d].scope, None, generics, (None, &[]), &[], &mut vec![]),
            _ => self.plain_generics(d),
        };
        let env = TyEnv { scope: self.src[d].scope, generics: &g, self_ty: None, assoc: &[] };
        let before = diags.len();
        ALIASES.with_borrow_mut(|a| a.open.push(d));
        let t = read_by(Reader::Header(d), || self.ty_at(self.ast(d), env, ty, &mut Sink { diags, infer: None }, depth + 1));
        let sound = diags.len() == before;
        ALIASES.with_borrow_mut(|a| {
            a.open.pop();
            a.broken = !sound && links > 0;
        });
        if sound {
            self.numbers.aliases.lock().unwrap().insert(d, t);
        }
        t
    }
    fn plain_generics(&self, d: DefId) -> Generics {
        let params = self
            .declared_generics(d)
            .iter()
            .map(|p| dream_thir::GenericParam { name: p.name.sym, kind: if p.const_ty.is_some() { GenericKind::Const(Ty::USIZE) } else { GenericKind::Type }, at: dream_thir::Written(p.name.span), is_named: true })
            .collect::<Vec<_>>()
            .into();
        Generics { params, parent_count: 0, bounds: Seldom::NOTHING }
    }

    pub fn lower_bound(&self, a: &Ast, env: TyEnv, me: Ty, t: ast::TyId, s: &mut Sink) -> Option<TraitRef> {
        let A::Path(p) = a.tys[t].kind else {
            s.diags.push(Diag::error("E0220", a.tys[t].span, "expected a trait"));
            return None;
        };
        if let Some(i) = a.single_ident(p)
            && i.sym == sym::COPY
            && self.lang.copy.is_none()
        {
            s.diags.push(Diag::error("E0199", i.span, "the standard library does not define `Copy`"));
            return None;
        }
        match self.type_path(a, env, p, s.diags) {
            TypeRes::Def(d) if self.p.defs[d].kind == DefKind::Trait => {
                let wanted = self.count_of_params(d);
                let given = &a.generic_args[a.segs[p.segs].last().unwrap().args];
                let args = if wanted > 0 && !given.iter().any(|g| !matches!(g, GenericArg::Is(..))) { vec![me; wanted] } else { self.path_args(a, env, d, p, s, 0) };
                Some(TraitRef { def: d, args: dream_thir::intern_tys(&args) })
            }
            TypeRes::Error => None,
            _ => {
                s.diags.push(Diag::error("E0220", p.span, format!("`{}` is not a trait", a.path_string(p))));
                None
            }
        }
    }
    pub fn lower_bounds(&self, a: &Ast, env: TyEnv, ty: Ty, l: dream_base::List<ast::TyId>, s: &mut Sink, out: &mut Vec<Bound>) {
        for b in &a.ty_lists[l] {
            self.lower_whole_bound(a, env, ty, *b, s, out);
        }
    }
    pub fn lower_whole_bound(&self, a: &Ast, env: TyEnv, ty: Ty, b: ast::TyId, s: &mut Sink, out: &mut Vec<Bound>) {
        let Some(trait_) = self.lower_bound(a, env, ty, b, s) else { return };
        out.push(Bound { ty, trait_ });
        for (name, is) in self.assoc_defaults(ty, trait_) {
            if self.lang.is.is_some() && !assigned(a, b).any(|x| x.0.sym == name) {
                let of = Ty::new(TyKind::Assoc { of: ty, trait_: trait_.def, args: trait_.args, name });
                out.push(Bound { ty: of, trait_: TraitRef { def: self.lang.is, args: intern_tys(&[is]) } });
            }
        }
        for (name, is) in assigned(a, b) {
            let is = self.lower_ty(a, env, is, s);
            if let Some(of) = self.assoc_of(ty, trait_, name, s.diags)
                && self.lang.is.is_some()
            {
                out.push(Bound { ty: of, trait_: TraitRef { def: self.lang.is, args: intern_tys(&[is]) } });
            }
        }
    }
    pub fn assoc_names(&self, trait_: DefId) -> Vec<Symbol> {
        let ItemKind::Trait { items, .. } = self.item(trait_).kind else { return vec![] };
        let a = self.ast(trait_);
        a.item_lists[items].iter().map(|i| &a.items[*i]).filter(|m| matches!(m.kind, ItemKind::TypeAlias { .. })).map(|m| m.name.sym).collect()
    }
    pub fn assoc_defaults(&self, of: Ty, t: TraitRef) -> Vec<(Symbol, Ty)> {
        let ItemKind::Trait { items, .. } = self.item(t.def).kind else { return vec![] };
        let a = self.ast(t.def);
        let given = |i: &dream_ast::ItemId| if let ItemKind::TypeAlias { ty, .. } = a.items[*i].kind { ty } else { ast::TyId::NONE };
        if a.item_lists[items].iter().all(|i| given(i).is_none()) {
            return vec![];
        }
        let args: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
        let mut generics = self.generics_with_self(t.def);
        let me = Ty::param(0, sym::SELF_TYPE);
        let own: Vec<Ty> = generics.params.iter().enumerate().skip(1).map(|(i, p)| Ty::param(i as u32, p.name)).collect();
        generics.bounds.push(Bound { ty: me, trait_: TraitRef { def: t.def, args: intern_tys(&own) } });
        let env = TyEnv { scope: self.src[t.def].scope, generics: &generics, self_ty: Some(me), assoc: &[] };
        let known = a.item_lists[items].iter().filter(|i| given(i).is_some());
        known.map(|i| (a.items[*i].name.sym, self.lower_ty(a, env, given(i), &mut Sink { diags: &mut vec![], infer: None }).subst(&args))).collect()
    }
    fn generics_with_self(&self, trait_: DefId) -> Generics {
        let mut generics = self.plain_generics(trait_);
        generics.params.insert(0, dream_thir::GenericParam { name: sym::SELF_TYPE, kind: GenericKind::Type, at: dream_thir::Written::default(), is_named: true });
        generics
    }
    pub fn bounds_above(&self, of: Ty, t: TraitRef) -> Vec<Bound> {
        let ItemKind::Trait { supers, .. } = self.item(t.def).kind else { return vec![] };
        if supers.is_empty() {
            return vec![];
        }
        let a = self.ast(t.def);
        let me = Ty::param(0, sym::SELF_TYPE);
        let mut generics = self.plain_generics(t.def);
        generics.params.insert(0, dream_thir::GenericParam { name: sym::SELF_TYPE, kind: GenericKind::Type, at: dream_thir::Written::default(), is_named: true });
        let env = TyEnv { scope: self.src[t.def].scope, generics: &generics, self_ty: Some(me), assoc: &[] };
        let mut found = vec![];
        for s in &a.ty_lists[supers] {
            self.lower_whole_bound(a, env, me, *s, &mut Sink { diags: &mut vec![], infer: None }, &mut found);
        }
        let args: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
        found.into_iter().map(|b| Bound { ty: b.ty.subst(&args), trait_: TraitRef { def: b.trait_.def, args: dream_thir::subst_tys(b.trait_.args, &args) } }).collect()
    }
    pub fn assoc_of(&self, ty: Ty, trait_: TraitRef, name: ast::Ident, diags: &mut Vec<Diag>) -> Option<Ty> {
        let mut givers = vec![];
        self.traits_with_assoc(ty, trait_, name.sym, &mut vec![], &mut givers);
        if let [t] = givers[..] {
            return Some(Ty::new(TyKind::Assoc { of: ty, trait_: t.def, args: t.args, name: name.sym }));
        }
        let shown = self.name(trait_.def);
        diags.push(match givers.len() {
            0 => Diag::error("E0215", name.span, format!("`{shown}` has no associated type `{}`", name.sym)).label(def_span(self, trait_.def), "declared here"),
            _ => Diag::error("E0241", name.span, format!("`{}` is ambiguous: several traits that `{shown}` asks for have one", name.sym)),
        });
        None
    }

    pub fn array_length(&self, a: &Ast, env: TyEnv, e: ast::ExprId, s: &mut Sink) -> Ty {
        let n = self.const_arg(a, env, e, Ty::USIZE, s);
        if n.as_const().is_some_and(|n| n > i64::MAX as i128) {
            s.diags.push(Diag::error("E0222", a.exprs[e].span, format!("an array has at most {} elements", i64::MAX)));
            return Ty::ERROR;
        }
        n
    }
    pub fn const_arg(&self, a: &Ast, env: TyEnv, e: ast::ExprId, want: Ty, s: &mut Sink) -> Ty {
        let ast::Expr { kind, span } = a.exprs[e];
        if let ExprKind::Path(p) = kind {
            return self.const_path(a, env, p, want, s).unwrap_or(Ty::ERROR);
        }
        match self.const_int(a, env, e, want, 0) {
            Ok(n) => self.const_of(n, want, span, s),
            Err(d) => {
                s.diags.push(d);
                Ty::ERROR
            }
        }
    }
    fn const_of(&self, n: i128, want: Ty, span: Span, s: &mut Sink) -> Ty {
        let fits = match want.kind() {
            TyKind::Int(i) => (int_min(i)..=int_max(i)).contains(&n),
            _ => true,
        };
        if !fits {
            s.diags.push(Diag::error("E0200", span, format!("the constant {n} does not fit in `{}`", self.show(want))));
            return Ty::ERROR;
        }
        Ty::const_int(n)
    }
    fn const_path(&self, a: &Ast, env: TyEnv, p: ast::Path, want: Ty, s: &mut Sink) -> Option<Ty> {
        if let Some(i) = a.single_ident(p)
            && let Some(k) = self.param_index(env, i.sym)
        {
            if let GenericKind::Const(own) = env.generics.params[k as usize].kind {
                if own != want && own != Ty::ERROR && want != Ty::ERROR {
                    s.diags.push(Diag::error("E0200", p.span, format!("expected a constant of type `{}`, found `{}`", self.show(want), self.show(own))));
                    return None;
                }
                return Some(Ty::param(k, i.sym));
            }
            s.diags.push(Diag::error("E0217", p.span, format!("`{}` is a type, a constant is needed here", i.sym)));
            return None;
        }
        match self.const_path_int(a, env, p, want, 0) {
            Ok(n) => Some(self.const_of(n, want, p.span, s)),
            Err(d) => {
                s.diags.push(d);
                None
            }
        }
    }
    fn const_path_int(&self, a: &Ast, env: TyEnv, p: ast::Path, want: Ty, depth: u32) -> Result<i128, Diag> {
        let segs = &a.segs[p.segs];
        let bad = || Diag::error("E0221", p.span, format!("`{}` is not a constant integer", a.path_string(p))).note(RUN_TIME_LENGTH);
        if let Some(i) = a.single_ident(p)
            && let Some(k) = self.param_index(env, i.sym)
            && let GenericKind::Const(_) = env.generics.params[k as usize].kind
        {
            let d = Diag::error("E0221", p.span, format!("nothing can be calculated here with `{0}`, which is another number in each use: only `{0}` alone can be a length", i.sym));
            return Err(d.note("take the length as a constant parameter of its own, or use a `Vec`, whose length may be any expression"));
        }
        let mut sink = vec![];
        let d = if segs.len() == 1 { self.lookup(env.scope, segs[0].name.sym, VAL).val } else { self.module_path(env.scope, segs, &mut sink).map_or(DefId::NONE, |n| n.0.val) };
        if d.is_none() || self.p.defs[d].kind != DefKind::Const {
            return Err(sink.pop().unwrap_or_else(bad));
        }
        self.const_value(d, p.span, want, depth)
    }
    pub fn constant_in_a_pattern(&self, d: DefId, span: Span, ty: Ty) -> Option<i128> {
        if !matches!(ty.kind(), TyKind::Int(_) | TyKind::Bool | TyKind::Char) {
            return None;
        }
        let ItemKind::Const { value, .. } = self.item(d).kind else { return None };
        let n = self.const_value(d, span, ty, 0).ok()?;
        if let TyKind::Int(i) = ty.kind()
            && !(int_min(i)..=int_max(i)).contains(&n)
        {
            return None;
        }
        let a = self.ast(d);
        if !matches!(a.exprs[value].kind, ExprKind::Int { .. } | ExprKind::Bool(_) | ExprKind::Char(_)) {
            self.numbers.used.lock().unwrap().push(Number { ast: self.src[d].ast, expr: value, scope: self.src[d].scope, ty, value: n });
        }
        Some(n)
    }
    fn const_value(&self, d: DefId, span: Span, want: Ty, depth: u32) -> Result<i128, Diag> {
        if depth > ALIAS_DEPTH {
            return Err(Diag::error("E0219", span, format!("constant `{}` refers to itself", self.name(d))));
        }
        if let Some(n) = self.numbers.constants.lock().unwrap().get(&(d, want)) {
            return Ok(*n);
        }
        let ItemKind::Const { value, ty } = self.item(d).kind else { return Err(Diag::error("E0221", span, "this is not a constant")) };
        let g = Generics::default();
        let (a, env) = (self.ast(d), TyEnv { scope: self.src[d].scope, generics: &g, self_ty: None, assoc: &[] });
        if ty.is_some() {
            let circle = |by: DefId| Diag::error("E0219", span, format!("constant `{}` refers to itself", self.name(by)));
            if TYPE_WANTED.with_borrow(|w| w.contains(&d)) {
                return Err(circle(d));
            }
            let mut inner = vec![];
            TYPE_WANTED.with_borrow_mut(|w| w.push(d));
            let own = self.lower_ty(a, env, ty, &mut Sink { diags: &mut inner, infer: None });
            TYPE_WANTED.with_borrow_mut(|w| w.pop());
            if inner.iter().any(|d| d.code == "E0219") {
                return Err(circle(d));
            }
            if own != want && own != Ty::ERROR && want != Ty::ERROR {
                return Err(Diag::error("E0200", span, format!("expected a constant of type `{}`, found `{}`", self.show(want), self.show(own))));
            }
        }
        if value.is_none() {
            return Err(Diag::error("E0221", span, "this constant has no value"));
        }
        let n = self.const_int(a, env, value, want, depth + 1)?;
        self.numbers.constants.lock().unwrap().insert((d, want), n);
        Ok(n)
    }
    pub fn const_int(&self, a: &Ast, env: TyEnv, e: ast::ExprId, want: Ty, depth: u32) -> Result<i128, Diag> {
        let x = a.exprs[e];
        let wrong = |t: Ty| Diag::error("E0200", x.span, format!("expected a constant of type `{}`, found `{}`", self.show(want), self.show(t)));
        let go = |e| self.const_int(a, env, e, want, depth);
        let holds = |n: i128| if let TyKind::Int(i) = want.kind() { (int_min(i)..=int_max(i)).contains(&n) } else { true };
        let kept = |n: i128| if holds(n) { Ok(n) } else { Err(Diag::error("E0200", x.span, format!("the constant {n} does not fit in `{}`", self.show(want)))) };
        match x.kind {
            ExprKind::Bool(b) if want == Ty::BOOL => Ok(b as i128),
            ExprKind::Char(c) if want == Ty::CHAR => Ok(c as i128),
            ExprKind::Bool(_) | ExprKind::Char(_) => Err(wrong(if matches!(x.kind, ExprKind::Bool(_)) { Ty::BOOL } else { Ty::CHAR })),
            ExprKind::Binary(BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies, ..) | ExprKind::Unary(UnOp::Not, _) if want == Ty::BOOL => self.computed(a, env, e, want),
            ExprKind::Cast(..) if want == Ty::CHAR => self.computed(a, env, e, want),
            ExprKind::Int { .. } | ExprKind::Unary(..) | ExprKind::Binary(..) | ExprKind::Cast(..) if want == Ty::BOOL || want == Ty::CHAR => Err(wrong(Ty::I64)),
            ExprKind::Int { suffix, .. } if primitive(suffix).is_some_and(|t| t != want) => Err(wrong(primitive(suffix).unwrap())),
            ExprKind::Int { value, .. } => kept(value as i128),
            ExprKind::Paren(e) => go(e),
            ExprKind::Comptime(e) if matches!(a.exprs[e].kind, ExprKind::Int { .. } | ExprKind::Path(_)) => go(e),
            ExprKind::Block { stmts, tail } if stmts.is_empty() && tail.is_some() => go(tail),
            ExprKind::Unary(UnOp::Neg, e) => match a.exprs[e].kind {
                ExprKind::Int { value, suffix } if suffix == sym::EMPTY => kept(-(value as i128)),
                _ => kept(-go(e)?),
            },
            ExprKind::Path(p) => self.const_path_int(a, env, p, want, depth),
            ExprKind::Field(..) => {
                let mut segs = vec![];
                let mut cur = e;
                loop {
                    match a.exprs[cur].kind {
                        ExprKind::Field(b, n) => {
                            segs.push(ast::PathSeg { name: n, args: dream_base::List::EMPTY });
                            cur = b;
                        }
                        ExprKind::Path(p) => {
                            segs.extend(a.segs[p.segs].iter().rev());
                            break;
                        }
                        _ => return self.computed(a, env, e, want),
                    }
                }
                segs.reverse();
                if let [t, m] = &segs[..]
                    && let Some(t) = primitive(t.name.sym)
                    && let TyKind::Int(i) = t.kind()
                {
                    match m.name.sym.as_str() {
                        "MAX" => return Ok(int_max(i)),
                        "MIN" => return Ok(int_min(i)),
                        _ => {}
                    }
                }
                let n = self.module_path(env.scope, &segs, &mut vec![]).map_or(DefId::NONE, |n| n.0.val);
                if n.is_none() || self.p.defs[n].kind != DefKind::Const {
                    return self.computed(a, env, e, want);
                }
                self.const_value(n, x.span, want, depth)
            }
            ExprKind::Binary(op, l, r) => {
                if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor) || !matches!(want.kind(), TyKind::Int(_)) {
                    return self.computed(a, env, e, want);
                }
                let (l, r) = (go(l)?, go(r)?);
                let stopped = |why: String| Diag::error("E0221", x.span, format!("computing this constant stopped: {why}"));
                if r == 0 && matches!(op, BinOp::Div | BinOp::Rem) {
                    return Err(stopped("division by zero".into()));
                }
                match op {
                    BinOp::Add => l.checked_add(r),
                    BinOp::Sub => l.checked_sub(r),
                    BinOp::Mul => l.checked_mul(r),
                    BinOp::Div => l.checked_div(r),
                    BinOp::Rem => Some(l % r).filter(|_| r != -1 || holds(-l)),
                    BinOp::BitAnd => Some(l & r),
                    BinOp::BitOr => Some(l | r),
                    BinOp::BitXor => Some(l ^ r),
                    _ => None,
                }
                .filter(|n| holds(*n))
                .ok_or_else(|| stopped(format!("{l} {} {r} overflows {}", op.as_str(), self.show(want))))
            }
            _ => self.computed(a, env, e, want),
        }
    }
    fn computed(&self, a: &Ast, env: TyEnv, e: ast::ExprId, want: Ty) -> Result<i128, Diag> {
        let n = self.numbers.values.integer(self.asts, self.sm, a, e, Symbol::intern(&self.show(want)))?;
        let ast = self.asts.iter().position(|x| x.is(a)).unwrap() as u32;
        self.numbers.used.lock().unwrap().push(Number { ast, expr: e, scope: env.scope, ty: want, value: n });
        Ok(n)
    }
}

pub enum TypeRes {
    Error,
    Ty(Ty),
    Def(DefId),
    Builtin(Symbol),
}

fn fresh_arg(s: &mut Sink, span: Span) -> Ty {
    s.infer.as_mut().unwrap().fresh(Kind::Any, span)
}

pub fn int_max(i: IntTy) -> i128 {
    (1i128 << (i.bits() - i.signed() as u32)) - 1
}
pub fn int_min(i: IntTy) -> i128 {
    if i.signed() { -(1i128 << (i.bits() - 1)) } else { 0 }
}

pub fn absent(d: Diag, module: &str, name: Symbol, near: Option<Symbol>) -> Diag {
    let std = module == "std" || module.starts_with("std.");
    match vocabulary::module(name.as_str()).filter(|_| std) {
        Some(w) => foreign_word(d, w),
        None if near.is_none() && module == "std" => d.note("`dream api` lists the modules, `dream api --search WORDS` finds a function"),
        None if near.is_none() => d.note(format!("`dream api {module}` lists what it has")),
        None => did_you_mean(d, near),
    }
}
