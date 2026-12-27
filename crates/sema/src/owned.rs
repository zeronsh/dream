use crate::cx::Cx;
use crate::resolve::{LARGEST, holds, in_env, normalize_in};
use dream_ast as ast;
use dream_base::{Diag, FxHashSet, Span, sym};
use dream_thir::*;

fn owned_trait(p: &Program) -> Option<DefId> {
    p.lang.items.get(&sym::OWNED).copied()
}

pub fn asks(p: &Program, trait_: DefId) -> bool {
    let Some(owned) = owned_trait(p) else { return false };
    let mut seen = vec![trait_];
    let mut next = 0;
    while next < seen.len() {
        if seen[next] == owned {
            return true;
        }
        for s in p.traits.get(&seen[next]).map_or(&[][..], |t| &t.supers) {
            if !seen.contains(&s.def) {
                seen.push(s.def);
            }
        }
        next += 1;
    }
    false
}

pub fn is_owned(p: &Program, t: Ty) -> bool {
    is_owned_in(p, &[], t)
}

pub fn is_owned_in(p: &Program, env: &[Bound], t: Ty) -> bool {
    let closed = !t.has(flags::PARAM | flags::INFER);
    if closed && let Some(known) = p.impl_cache.owned(t) {
        return known;
    }
    let holds = borrow_in(p, env, t).is_none();
    if closed {
        p.impl_cache.set_owned(t, holds);
    }
    holds
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    View,
    Callback,
    Iterator,
    Pointer,
    Unknown,
    TooLarge,
    Hidden,
    Behind,
}
#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub holder: Ty,
    pub variant: u32,
    pub index: u32,
    pub span: Span,
}
#[derive(Clone, Debug)]
pub struct Borrowed {
    pub ty: Ty,
    pub why: Why,
    pub through: Vec<Field>,
}

pub fn borrow_in(p: &Program, env: &[Bound], t: Ty) -> Option<Borrowed> {
    Search { p, env, seen: FxHashSet::default(), certain: false }.borrow_in(t)
}

struct Search<'a> {
    p: &'a Program,
    env: &'a [Bound],
    seen: FxHashSet<Ty>,
    certain: bool,
}
impl Search<'_> {
    fn is_promised(&self, t: Ty) -> bool {
        owned_trait(self.p).is_some_and(|def| in_env(self.p, self.env, t, TraitRef { def, args: &[] }))
    }
    fn first_of(&mut self, ts: &[Ty]) -> Option<Borrowed> {
        ts.iter().find_map(|t| self.borrow_in(*t))
    }
    fn borrow_in(&mut self, t: Ty) -> Option<Borrowed> {
        let borrowed = |why: Why| Some(Borrowed { ty: t, why, through: vec![] });
        match t.kind() {
            TyKind::Infer(_) if self.certain => None,
            TyKind::Error | TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) | TyKind::ConstInt(_) => None,
            TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_) => borrowed(Why::View),
            TyKind::Fn(f) if f.kind == FnKind::Address => None,
            TyKind::Fn(_) | TyKind::Closure(..) => borrowed(Why::Callback),
            TyKind::Opaque(..) => borrowed(Why::Iterator),
            TyKind::Ptr(_) => borrowed(Why::Pointer),
            TyKind::Infer(_) | TyKind::Service(..) => borrowed(Why::Unknown),
            TyKind::Any(ts) => if crate::any::parts(ts).any(|x| asks(self.p, x.0)) { None } else { borrowed(Why::Behind) },
            TyKind::Array(x, _) => self.borrow_in(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => self.first_of(ts),
            TyKind::Param(..) => if self.is_promised(t) { None } else { borrowed(Why::Unknown) },
            TyKind::Assoc { .. } => match normalize_in(self.p, self.env, t) {
                same if same == t => if self.is_promised(t) { None } else { borrowed(Why::Unknown) },
                known => self.borrow_in(known),
            },
            TyKind::Adt(d, _) if self.p.is_address_of_c(d) => None,
            TyKind::Adt(d, args) => self.borrow_in_fields(t, d, args),
        }
    }
    fn borrow_in_lasting(&mut self, t: Ty) -> Option<Borrowed> {
        match t.kind() {
            TyKind::Str => None,
            TyKind::Slice(x) => self.borrow_in_lasting(x),
            TyKind::Adt(d, &[x]) if self.p.lang.items.get(&sym::OPTION) == Some(&d) => self.borrow_in_lasting(x),
            _ => self.borrow_in(t),
        }
    }
    fn borrow_in_fields(&mut self, t: Ty, d: DefId, args: Tys) -> Option<Borrowed> {
        if self.seen.contains(&t) || self.is_promised(t) {
            return None;
        }
        let Some(a) = self.p.adts.get(&d).filter(|_| self.seen.len() < LARGEST as usize && t.size() <= LARGEST) else {
            return Some(Borrowed { ty: t, why: Why::TooLarge, through: vec![] });
        };
        self.seen.insert(t);
        for (v, variant) in a.variants.iter().enumerate() {
            for (i, f) in variant.fields.iter().enumerate() {
                let content = match f.ty.kind() {
                    TyKind::Ptr(x) => x,
                    TyKind::Adt(o, &[inner]) if self.p.lang.items.get(&sym::OPTION) == Some(&o) && self.p.is_handle(d) && let TyKind::Ptr(x) = inner.kind() => x,
                    _ => f.ty,
                };
                let found = if f.lasting { self.borrow_in_lasting(f.ty.subst(args)) } else { self.borrow_in(content.subst(args)) };
                if let Some(mut found) = found {
                    found.through.insert(0, Field { holder: t, variant: v as u32, index: i as u32, span: f.span });
                    return Some(found);
                }
            }
        }
        if self.p.defs[d].sealed {
            let types = args.iter().zip(&a.generics.params).filter(|(_, q)| q.kind.constant().is_none()).map(|(t, _)| *t);
            let hidden = types.clone().find_map(|x| self.borrow_in(x));
            return hidden.map(|_| Borrowed { ty: t, why: Why::Hidden, through: vec![] });
        }
        None
    }
}

pub fn never_written(p: &Program, env: &[Bound], t: Ty) -> Option<String> {
    let mut inner = t;
    while let TyKind::Adt(d, &[x]) = inner.kind()
        && p.lang.items.get(&sym::OPTION) == Some(&d)
    {
        inner = x;
    }
    if !matches!(inner.kind(), TyKind::Str | TyKind::Slice(_)) {
        let owns = is_owned_in(p, env, t);
        return Some(if owns { format!("`{}` looks at nothing, so there is nothing to say: leave the `from ()` out", p.ty_str(t)) } else { format!("`{}` is neither a text nor a list", p.ty_str(inner)) });
    }
    let found = Search { p, env, seen: FxHashSet::default(), certain: false }.borrow_in_lasting(t)?;
    let shown = p.ty_str(found.ty);
    let way = if let TyKind::Param(..) = found.ty.kind() { format!("; ask for `{shown}: Owned`") } else { String::new() };
    Some(format!("`{shown}` is not `Owned`, so a list of it could look at something that ends{way}"))
}

pub(crate) fn asks_in_vain(p: &Program, env: &[Bound], t: Ty) -> Option<(Ty, String)> {
    let mut found = None;
    t.any(&mut |x| {
        found = itself_asks_in_vain(p, env, x);
        found.is_some()
    });
    found
}
pub(crate) fn itself_asks_in_vain(p: &Program, env: &[Bound], t: Ty) -> Option<(Ty, String)> {
    let TyKind::Fn(f) = t.kind() else { return None };
    f.params.iter().enumerate().filter(|(i, q)| Origin::asks(f.from, *i) && !q.1.has(flags::ERROR | flags::INFER)).find_map(|(_, q)| Some((q.1, never_written(p, env, q.1)?)))
}
pub(crate) fn cannot_ask(p: &Program, span: Span, t: Ty, why: String) -> Diag {
    let d = Diag::error("E0254", span, format!("a parameter of type `{}` cannot say `from ()`", p.ty_str(t)));
    d.note(why).note("`from ()` after the type of a plain parameter says that it takes only texts and lists that are written in the program: a `str`, a `[T]` of an `Owned` type, or one of them in an `Option`")
}

pub const RULE: &str = "the compiler decides it from what the type holds: a type is `Owned` if no value of it can contain a view";

pub fn field_text(p: &Program, f: Field) -> String {
    let Some((d, _)) = f.holder.as_adt() else { return String::new() };
    let a = &p.adts[&d];
    let variant = &a.variants[f.variant as usize];
    let owner = if a.is_enum { format!("{}.{}", p.defs[d].name, variant.name) } else { p.defs[d].name.to_string() };
    if variant.tuple { format!("value {} of `{owner}`", f.index + 1) } else { format!("field `{}` of `{owner}`", variant.fields[f.index as usize].name) }
}

pub fn explain(p: &Program, env: &[Bound], t: Ty, want: DefId, d: Diag) -> Diag {
    if owned_trait(p) != Some(want) {
        return d;
    }
    let certainly = Search { p, env, seen: FxHashSet::default(), certain: true }.borrow_in(t);
    let Some(found) = certainly.or_else(|| borrow_in(p, env, t)) else { return d };
    let shown = p.ty_str(found.ty);
    let what = match found.why {
        Why::View => format!("`{shown}` is a view"),
        Why::Callback => format!("`{shown}` is a callback, whose type does not say what it captured"),
        Why::Iterator => format!("`{shown}` is an iterator, whose type does not say what it reads"),
        Why::Pointer => format!("`{shown}` is an address"),
        Why::Unknown => format!("`{shown}` could be a type that borrows"),
        Why::TooLarge => format!("`{shown}` is too large to look through"),
        Why::Behind => format!("`{shown}` may hide a value that borrows"),
        Why::Hidden => format!("`{shown}` may keep values of a type that borrows"),
    };
    let user = |f: &&Field| f.holder.as_adt().is_some_and(|(d, _)| !p.is_std(d));
    let d = match found.through.iter().rev().find(user) {
        Some(f) => d.label(f.span, format!("{} borrows", field_text(p, *f))),
        None => d,
    };
    let path: Vec<String> = found.through.iter().filter(|f| user(f)).map(|f| field_text(p, *f)).collect();
    let is_a_field = found.through.last().is_some_and(|f| user(&f) && f.holder.as_adt().is_some_and(|(d, _)| p.adts[&d].variants[f.variant as usize].fields[f.index as usize].ty == found.ty));
    let instead = match (found.why, found.ty.kind()) {
        (Why::View, TyKind::Str) if is_a_field => "; `String` owns its text, and `str from ()` as the type of the field holds only texts that are written in the program",
        (Why::View, TyKind::Slice(_)) if is_a_field => &format!("; a `Vec` owns its elements, and `{shown} from ()` as the type of the field holds only lists that are written in the program"),
        (Why::View, TyKind::Str) => "; `String` owns its text",
        (Why::Behind, _) => &format!("; `{shown} + Owned` takes only what owns itself"),
        (Why::View, TyKind::Slice(_)) => "; a `Vec` owns its elements",
        (Why::Unknown, TyKind::Param(..) | TyKind::Assoc { .. }) => &format!("; ask for `{shown}: Owned`"),
        (Why::View, TyKind::View(_)) => "; `.clone()` makes a value that owns itself",
        _ => "",
    };
    d.note(if path.is_empty() { format!("{what}{instead}") } else { format!("{what}, held by {}{instead}", path.join(", in ")) })
}

pub fn refused(p: &Program, def: DefId, generics: &Generics, t: Ty) -> Option<String> {
    let shown = p.ty_str(t);
    let borrows = |t: Ty| Search { p, env: &[], seen: FxHashSet::default(), certain: true }.borrow_in(t).is_some_and(|b| !matches!(b.why, Why::Unknown | Why::TooLarge));
    let own = generics.bounds.iter().filter(|b| b.ty == t && !p.is_std(b.trait_.def)).map(|b| b.trait_.def);
    let kept_out = own.filter_map(|d| Some((d, p.impls_of_trait.get(&d)?))).find_map(|(d, all)| all.iter().map(|i| p.impls[i].ty).find(|t| borrows(*t)).map(|t| (t, d)));
    if let Some((by, of)) = kept_out {
        return Some(format!("the bound `Owned` would refuse `{}`, which implements `{}` and borrows", p.ty_str(by), p.defs[of].name));
    }
    let is_open_to_others = p.main.is_none() && p.mains.is_empty() && p.defs[def].is_pub;
    is_open_to_others.then(|| format!("`{}` is public: `{shown}: Owned` would also refuse types of other packages that borrow", p.defs[def].name))
}

pub fn with_bound(p: &Program, def: DefId, generics: &Generics, t: Ty, bound: &str, d: Diag) -> Diag {
    let TyKind::Param(i, name) = t.kind() else { return d };
    if bound == "Owned" && let Some(why) = refused(p, def, generics, t) {
        return d.note(why);
    }
    let is_promised_elsewhere = i >= generics.parent_count && p.impls.get(&p.defs[def].parent).is_some_and(|im| im.of != ImplOf::Inherent);
    match generics.params.get(i as usize) {
        Some(q) if matches!(q.kind, GenericKind::Type) && name != sym::SELF_TYPE && q.at.0 != Span::NONE && !is_promised_elsewhere => {
            let is_first = (q.at.0.hi - q.at.0.lo) as usize == name.as_str().len();
            d.insert_after(q.at.0, format!("{} {bound}", if is_first { ":" } else { " +" }))
        }
        _ => d,
    }
}

pub(crate) fn asked(cx: &Cx, owner: DefId, sig: &FnSig, g: ast::Generics) -> Vec<Ask> {
    let a = &cx.asts[cx.src[owner].ast as usize];
    let written = |b: &ast::TyId| match a.tys[*b].kind {
        ast::TyKind::Path(p) => a.segs[p.segs].last().is_some_and(|s| s.name.sym == sym::OWNED),
        _ => false,
    };
    let (params, wheres) = (&a.generic_params[g.params], &a.wheres[g.wheres]);
    let named = params.iter().map(|p| p.bounds).chain(wheres.iter().map(|w| w.bounds)).any(|l| a.ty_lists[l].iter().any(written));
    let parent = cx.p.defs[owner].parent;
    let own = match cx.p.defs[parent].kind {
        DefKind::Trait | DefKind::Service => false,
        DefKind::Impl => cx.p.impls[&parent].of == ImplOf::Inherent,
        _ => true,
    };
    if !named || !own || matches!(sig.flavor, FnFlavor::Ghost | FnFlavor::Macro) {
        return vec![];
    }
    let mut out = vec![];
    let own_bounds = &sig.generics.bounds;
    let mut ask = |ty: Ty, at: Span, cut: Span| {
        let found = own_bounds.iter().find(|b| b.ty == ty && b.trait_.def == cx.lang.owned);
        out.extend(found.map(|b| Ask { bound: *b, at, cut }));
    };
    let span = |b: ast::TyId| a.tys[b].span;
    let within = |l: &[ast::TyId], i: usize| match i {
        0 => Span::new(span(l[0]).lo, span(l[1]).lo),
        _ => Span::new(span(l[i - 1]).hi, span(l[i]).hi),
    };
    for (n, p) in params.iter().enumerate() {
        let l = &a.ty_lists[p.bounds];
        for i in (0..l.len()).filter(|i| written(&l[*i])) {
            let cut = if l.len() == 1 { Span::new(p.name.span.hi, span(l[0]).hi) } else { within(l, i) };
            ask(Ty::param(sig.generics.parent_count + n as u32, p.name.sym), span(l[i]), cut);
        }
    }
    let ends: Vec<Span> = wheres.iter().filter_map(|w| Some(span(w.ty).to(span(*a.ty_lists[w.bounds].last()?)))).collect();
    if ends.len() != wheres.len() {
        return out;
    }
    for (n, w) in wheres.iter().enumerate() {
        let l = &a.ty_lists[w.bounds];
        for i in (0..l.len()).filter(|i| written(&l[*i])) {
            let cut = match (l.len(), wheres.len()) {
                (2.., _) => within(l, i),
                (_, 1) => cx.with_word_before(ends[0], "where"),
                _ if n == 0 => Span::new(ends[0].lo, ends[1].lo),
                _ => Span::new(ends[n - 1].hi, ends[n].hi),
            };
            let env = crate::types::TyEnv { scope: cx.src[owner].scope, generics: &sig.generics, self_ty: cx.container(owner).1, assoc: cx.own_assoc(owner) };
            let ty = cx.lower_ty(a, env, w.ty, &mut crate::types::Sink { diags: &mut vec![], infer: None });
            ask(ty, span(l[i]), cut);
        }
    }
    out
}

pub struct Needs<'a> {
    pub p: &'a Program,
    pub owner: DefId,
    pub env: &'a [Bound],
}
impl Needs<'_> {
    fn bounds_hold(&self, bounds: &[Bound], args: Tys) -> bool {
        bounds.iter().all(|b| {
            let ty = normalize_in(self.p, self.env, b.ty.subst(args));
            holds(self.p, self.env, ty, TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) })
        })
    }
    fn type_holds(&self, t: Ty) -> bool {
        !t.any(&mut |x| match x.kind() {
            TyKind::Adt(d, args) => self.p.adts.get(&d).is_some_and(|a| !self.bounds_hold(&a.generics.bounds, args)),
            TyKind::Service(d, args) => self.p.services.get(&d).is_some_and(|s| !self.bounds_hold(&s.generics.bounds, args)),
            _ => false,
        })
    }
    fn use_holds(&self, d: DefId, args: Tys) -> bool {
        let Some(sig) = self.p.fns.get(&d) else { return true };
        if d == self.owner {
            let left: Vec<Bound> = sig.generics.bounds.iter().filter(|b| self.env.contains(b)).copied().collect();
            return self.bounds_hold(&left, args);
        }
        self.bounds_hold(&sig.generics.bounds, args)
    }
    fn callee_holds(&self, c: Callee) -> bool {
        match c {
            Callee::Fn { def, args } => self.use_holds(def, args),
            Callee::Trait { method, self_ty, args } => {
                let tr = self.p.defs[method].parent;
                let known = self.p.traits.get(&tr).map_or(0, |t| t.generics.params.len());
                let own: Vec<Ty> = args.iter().take(known).skip(1).copied().collect();
                self.use_holds(method, args) && (tr == self.p.defs[self.owner].parent || holds(self.p, self.env, normalize_in(self.p, self.env, self_ty), TraitRef { def: tr, args: intern_tys(&own) }))
            }
            Callee::Service { service, method, args } => self.type_holds(service) && self.use_holds(method, args),
            Callee::Value(_) => true,
        }
    }
    fn hides(&self, value: Ty, shown: Ty) -> bool {
        let seen = |t: Ty| if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        let (value, shown) = (seen(value), seen(shown));
        value == shown || crate::any::of(shown).is_none_or(|any| crate::any::meets(self.p, any).all(|(t, _)| holds(self.p, self.env, value, t)))
    }
    fn compares(&self, full: &[Bound], t: Ty) -> bool {
        let t = t.erase_views();
        [sym::EQ, sym::ORD].iter().filter_map(|n| self.p.lang.items.get(n)).all(|d| {
            let want = TraitRef { def: *d, args: &[] };
            !holds(self.p, full, t, want) || holds(self.p, self.env, t, want)
        })
    }
    pub fn are_met(&self, sig: &FnSig, b: &Body) -> bool {
        let signature = sig.params.iter().map(|p| p.ty).chain([sig.ret]).chain(sig.generator).chain(sig.needs.iter().chain(&sig.fails).copied());
        signature.chain(b.exprs.raw.iter().map(|x| x.ty)).chain(b.locals.raw.iter().map(|l| l.ty)).all(|t| self.type_holds(t))
            && b.interp.raw.iter().all(|i| if let InterpPart::Expr { method, .. } = i { self.callee_holds(*method) } else { true })
            && b.exprs.raw.iter().all(|x| match x.kind {
                ExprKind::Call { callee, .. } => self.callee_holds(callee),
                ExprKind::Coerce(Coercion::Boxed | Coercion::Behind, value) => self.hides(b.ty(value), x.ty),
                ExprKind::Const(d, args) | ExprKind::FnItem(d, args) => self.use_holds(d, args),
                ExprKind::For { source: IterSource::Next { method, args }, .. } => self.use_holds(method, args),
                ExprKind::Propagate { map: ErrorMap::From { def, args }, .. } | ExprKind::PropagateResult { map: ErrorMap::From { def, args }, .. } => self.use_holds(def, args),
                ExprKind::Binary(_, _, l, _) | ExprKind::AssignOp { place: l, .. } if b.ty(l).has(flags::PARAM) => self.compares(&sig.generics.bounds, b.ty(l)),
                _ => true,
            })
    }
}
