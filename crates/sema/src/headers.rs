use crate::collect::Owned;
use crate::cx::*;
use crate::from::Stated;
use crate::infer::{Infer, Kind};
use crate::types::*;
use crate::uses::{Reader, read_by};
use dream_ast as ast;
use dream_ast::{Ast, ExprKind, Ident, ItemId, ItemKind, TokenKind, TokenRange, TyKind as A};
use dream_base::par::par_map;
use dream_base::{Seldom, Diag, FxHashMap, FxHashSet, List, SourceMap, Span, Symbol, sym};
use dream_thir::*;
use std::cell::RefCell;

const MOST_ALIGN: u64 = 4096;
const IN_TURNS: [&str; 3] = ["before_turns", "run_in_turn", "after_turns"];

pub enum Head {
    None,
    Adt(Adt),
    Trait(Trait),
    Service(Service),
    Impl(Impl, Option<Vec<(Symbol, Symbol)>>),
    Const(Ty),
    Law(FnSig),
    Fn(FnSig, Option<OpaqueIter>),
}

#[derive(Default)]
struct Part {
    adts: Vec<(DefId, Adt)>,
    impls: Vec<(DefId, Impl)>,
    consts: Vec<(DefId, Ty)>,
    fns: Vec<(DefId, FnSig)>,
    traits: Vec<(DefId, Trait)>,
    services: Vec<(DefId, Service)>,
    opaque: Vec<(DefId, OpaqueIter)>,
    laws: Vec<(DefId, Law)>,
    sealed: Vec<DefId>,
    roots: Vec<(DefId, DefId, Vec<(Symbol, Symbol)>)>,
    diags: Vec<Owned>,
}
impl Part {
    fn add(&mut self, cx: &Cx, d: DefId, h: Head, diags: &mut Vec<Diag>) {
        match h {
            Head::None => {}
            Head::Adt(a) => {
                if cx.trusts(d) && (a.variants.iter().flat_map(|v| &v.fields).any(|f| cx.p.holds_memory(f.ty)) || cx.promises_memory(d)) {
                    self.sealed.push(d);
                }
                self.adts.push((d, a));
            }
            Head::Trait(t) => self.traits.push((d, t)),
            Head::Service(s) => self.services.push((d, s)),
            Head::Impl(i, root) => {
                if let (Some(lacks), ImplOf::Service(s, _)) = (root, i.of) {
                    let is_own = cx.in_std(d) || cx.sm.packages.package_of(cx.module_name_of(d)).is_some() || cx.package_of(s) == cx.package_of(d);
                    if !is_own {
                        let e = Diag::error("E0104", cx.p.defs[d].span, format!("a program cannot be the system behind `{}`, which is not its own service", cx.name(s)));
                        diags.push(e.note("without `@root` it is a handler like any other, and who wants it writes `provide`"));
                    } else if s < d || cx.is_old(s) {
                        self.roots.push((d, s, lacks));
                    }
                }
                self.impls.push((d, i));
            }
            Head::Const(t) => self.consts.push((d, t)),
            Head::Law(s) => {
                self.laws.push((d, Law::unproven(s.ret)));
                self.fns.push((d, s));
            }
            Head::Fn(s, o) => {
                self.opaque.extend(o.map(|o| (d, o)));
                self.fns.push((d, s));
            }
        }
    }
}

type Position = (u32, bool, u32, DefId);

#[derive(Default)]
pub(crate) struct Starts(RefCell<FxHashMap<u32, Vec<TokenRange>>>);
impl Starts {
    pub(crate) fn of(&self, ast: u32, a: &Ast, item: ItemId, sm: &SourceMap) -> u32 {
        let tokens = a.items[item].tokens;
        let first = a.tokens.get(tokens.start as usize).map_or(Span::NONE, |t| t.span());
        if tokens.end as usize <= a.written {
            return first.lo;
        }
        let at = a.extents(tokens).last().map_or(first, |s| sm.called(s)).lo;
        let mut starts = self.0.borrow_mut();
        let starts = starts.entry(ast).or_insert_with(|| {
            let written = a.items.iter().filter(|i| !i.tokens.is_empty() && i.tokens.end as usize <= a.written);
            let mut starts: Vec<TokenRange> = written.map(|i| i.tokens).collect();
            starts.sort_unstable_by_key(|t| t.start);
            starts
        });
        let until = a.written_tokens().partition_point(|t| t.lo <= at);
        let before = starts[..starts.partition_point(|t| (t.start as usize) < until)].last();
        before.filter(|t| until <= t.end as usize).map_or(at, |t| a.tokens[t.start as usize].lo)
    }
}

impl Cx<'_> {
    pub fn build_headers(&mut self, found: &mut Vec<Owned>, again: bool) {
        self.knows_impls = false;
        self.index_associated();
        self.pass(found, |k| matches!(k, DefKind::Struct | DefKind::Enum | DefKind::Trait | DefKind::Service | DefKind::Impl), false);
        self.index_impls(found);
        let packages = self.sm.packages.clone();
        if packages.merged {
            found.extend(self.p.impls.iter_from(self.old.impls).filter(|(d, i)| i.ty != Ty::ERROR && self.reaches_outside(**d, i)).map(|(d, _)| (*d, Diag::error(crate::APART, self.p.defs[*d].span, self.module_name_of(*d)))));
        }
        if !packages.is_alone() || !packages.name.is_empty() {
            found.extend(self.p.impls.iter_from(self.old.impls).filter(|(_, i)| i.ty != Ty::ERROR).filter_map(|(d, i)| Some((*d, self.outside_of_its_package(*d, i)?))));
        }
        self.check_projected_circles(found);
        self.settle_projections(found);
        self.pass(found, |k| matches!(k, DefKind::Fn | DefKind::Const | DefKind::Law | DefKind::Test | DefKind::Alias), false);
        self.pass(found, |k| k == DefKind::Fn, true);
        self.index_what_gives_back(found);
        self.index_what_runs_in_turns(found);
        self.index_members(found);
        if again {
            self.put_in_order();
        }
        self.settle_views();
        self.inherit_clauses();
        self.validate(found, again);
    }

    fn pass(&mut self, found: &mut Vec<Owned>, want: impl Fn(DefKind) -> bool, thunks: bool) {
        let ids: Vec<DefId> = self.new_defs().filter(|d| want(self.p.defs[*d].kind) && self.src[*d].thunk.is_some() == thunks).collect();
        let this = &*self;
        let grain = 16;
        let parts = par_map(ids.len().div_ceil(grain), 1, |i| {
            let mut part = Part::default();
            let mut ds = vec![];
            for d in &ids[i * grain..ids.len().min((i + 1) * grain)] {
                let h = read_by(Reader::Header(*d), || this.header(*d, &mut ds));
                part.add(this, *d, h, &mut ds);
                part.diags.extend(ds.drain(..).map(|x| (*d, x)));
            }
            part
        });
        let p = &mut self.known.p;
        let (mut adts, mut impls, mut consts, mut fns, mut roots) = (vec![], vec![], vec![], vec![], vec![]);
        for part in parts {
            found.extend(part.diags);
            adts.push(part.adts);
            impls.push(part.impls);
            consts.push(part.consts);
            fns.push(part.fns);
            part.sealed.into_iter().for_each(|d| p.defs[d].sealed = true);
            part.traits.into_iter().for_each(|(d, t)| _ = p.traits.insert(d, t));
            part.services.into_iter().for_each(|(d, s)| _ = p.services.insert(d, s));
            part.opaque.into_iter().for_each(|(d, o)| _ = p.opaque.insert(d, o));
            part.laws.into_iter().for_each(|(d, l)| _ = p.laws.insert(d, l));
            roots.extend(part.roots);
        }
        p.adts.append(adts);
        p.impls.append(impls);
        p.consts.append(consts);
        p.fns.append(fns);
        for (d, of, lacks) in roots {
            if let Some(s) = p.services.get_mut(&of) {
                s.root_handler = Some(d);
                s.lacks = lacks;
            }
        }
    }

    fn promises_memory(&self, d: DefId) -> bool {
        let (a, scope) = (self.ast(d), self.src[d].scope);
        let ItemKind::Struct { invariants, .. } = self.item(d).kind else { return false };
        let within: Vec<Span> = a.expr_lists[invariants].iter().map(|e| a.exprs[*e].span).collect();
        !within.is_empty()
            && a.exprs.iter().any(|x| {
                let of_states = |name: ast::Ident| MEMORY_STATES.contains(&name.sym.as_str());
                within.iter().any(|w| w.lo <= x.span.lo && x.span.hi <= w.hi)
                    && match x.kind {
                        ExprKind::Method { name, .. } => of_states(name),
                        ExprKind::Call { callee, .. } if let ExprKind::Path(p) = a.exprs[callee].kind => match &a.segs[p.segs] {
                            [one] => Some(self.lookup(scope, one.name.sym, VAL).val).is_some_and(|d| d.is_some() && self.p.states_of_memory(d)),
                            more => more.last().is_some_and(|s| of_states(s.name)),
                        },
                        _ => false,
                    }
            })
    }
    pub fn header(&self, d: DefId, diags: &mut Vec<Diag>) -> Head {
        let a = self.ast(d);
        let it = self.item(d);
        let src = self.src[d];
        if src.thunk.is_some() {
            return self.thunk_header(d, diags);
        }
        match it.kind {
            ItemKind::Struct { generics, fields, invariants, linear, tuple } => {
                self.without_callbacks(a, generics, diags);
                let g = self.generics(a, src.scope, None, generics, (None, &[]), &[], diags);
                let v = Variant { name: it.name.sym, fields: self.fields(a, src, &g, fields, diags), tuple };
                let invariant = a.expr_lists[invariants].first().and_then(|e| self.thunks.get(&(src.ast, *e)).copied());
                let zero_keeps = invariant.is_some() && g.params.is_empty() && self.zero_keeps(a, src.scope, &v.fields, &a.expr_lists[invariants]);
                let says = |word: &str, of_all: bool| !linear && invariant.is_some() && self.says_of(word, of_all, a, src.scope, &g, &v.fields, &a.expr_lists[invariants]);
                let owns = says("owned", false);
                let lasts = !owns && says("lasting", true);
                let has = |s: Symbol| a.attrs[it.attrs].iter().any(|x| x.name.sym == s);
                let of_c = |s: Symbol| a.attrs[it.attrs].iter().any(|x| x.applied && x.name.sym == s);
                let kinds = [(sym::C_STRUCT, if has(sym::PACKED) { CKind::Packed } else { CKind::Struct }), (sym::C_UNION, CKind::Union), (sym::C_OPAQUE, CKind::Opaque), (sym::C_NUMBER, CKind::Number)];
                let c = kinds.into_iter().find(|k| of_c(k.0)).map(|k| k.1);
                let mut align = 1;
                for at in a.attrs[it.attrs].iter().filter(|x| x.name.sym == sym::ALIGN) {
                    match a.expr_lists[at.args] {
                        [e] if let ExprKind::Int { value: n, .. } = a.exprs[e].kind && n.is_power_of_two() && n <= MOST_ALIGN => align = n as u32,
                        _ => diags.push(Diag::error("E0104", at.span, format!("`@align` takes one power of two up to {MOST_ALIGN}, as in `@align(64)`"))),
                    }
                }
                let bits = a.attrs[it.attrs].iter().find(|x| x.applied && x.name.sym == sym::BITS_OF_C).and_then(|x| match a.expr_lists[x.args] {
                    [e] if let ExprKind::Str(s) = a.exprs[e].kind => Some(s),
                    _ => None,
                });
                let lends = a.attrs[it.attrs].iter().find(|x| x.name.sym == sym::LENDS).and_then(|at| {
                    let method = |e: ast::ExprId| if let ExprKind::Path(p) = a.exprs[e].kind { a.single_ident(p) } else { None };
                    let said = |e: ast::ExprId| if let ExprKind::Str(s) = a.exprs[e].kind { Some(s) } else { None };
                    let found = match a.expr_lists[at.args] {
                        [m] => method(m).map(|m| Lends { method: m.sym, changes: sym::EMPTY, advice: sym::EMPTY }),
                        [m, s] if let Some(advice) = said(s) => method(m).map(|m| Lends { method: m.sym, changes: sym::EMPTY, advice }),
                        [m, c] => method(m).zip(method(c)).map(|(m, c)| Lends { method: m.sym, changes: c.sym, advice: sym::EMPTY }),
                        _ => None,
                    };
                    if found.is_none() {
                        diags.push(Diag::error("E0104", at.span, "`@lends` takes the name of a method that lends what the value holds, and if wanted one that lends it to be changed, as in `@lends(get, get_mut)`, or a text for who tries to change it, as in `@lends(inside, \"use `set`\")`"));
                    }
                    found
                });
                Head::Adt(Adt { generics: g, linear, is_enum: false, ordered: has(sym::ORDERED) || c.is_some(), c, kept: of_c(sym::C_KEPT), align, bits, lends, variants: vec![v], invariant, zero_keeps, lasts, owns })
            }
            ItemKind::Enum { generics, variants } => {
                self.without_callbacks(a, generics, diags);
                let g = self.generics(a, src.scope, None, generics, (None, &[]), &[], diags);
                let mut seen: FxHashMap<Symbol, Span> = FxHashMap::default();
                let vs = a.variants[variants]
                    .iter()
                    .map(|v| {
                        if let Some(old) = seen.insert(v.name.sym, v.name.span) {
                            diags.push(Diag::error("E0100", v.name.span, format!("variant `{}` is defined twice", v.name.sym)).label(old, "first defined here"));
                        }
                        Variant { name: v.name.sym, fields: self.fields(a, src, &g, v.fields, diags), tuple: v.shape == ast::VariantShape::Tuple }
                    })
                    .collect();
                Head::Adt(Adt { generics: g, linear: false, is_enum: true, ordered: false, c: None, kept: false, align: 1, bits: None, lends: None, variants: vs, invariant: None, zero_keeps: false, lasts: false, owns: false })
            }
            ItemKind::Trait { generics, supers, items } => {
                self.without_callbacks(a, generics, diags);
                let me = Ty::param(0, sym::SELF_TYPE);
                let base = Generics { params: vec![GenericParam { name: sym::SELF_TYPE, kind: GenericKind::Type, at: written(a, it.name.span, supers), is_named: true }].into(), parent_count: 0, bounds: Seldom::NOTHING };
                let mut g = self.generics(a, src.scope, Some(&base), generics, (Some(me), &[]), &[], diags);
                g.parent_count = 0;
                let own: Vec<Ty> = g.params.iter().enumerate().skip(1).map(|(i, p)| Ty::param(i as u32, p.name)).collect();
                g.bounds.insert(0, Bound { ty: me, trait_: TraitRef { def: d, args: intern_tys(&own) } });
                let mut bounds = vec![];
                let env = TyEnv { scope: src.scope, generics: &g, self_ty: Some(me), assoc: &[] };
                self.lower_bounds(a, env, me, supers, &mut Sink { diags, infer: None }, &mut bounds);
                let mut equal: Vec<Bound> = bounds.extract_if(.., |b| b.ty != me).collect();
                items_twice(a, &a.item_lists[items], "trait", diags);
                let (mut methods, mut consts, mut assoc, mut assoc_at, mut promises) = (vec![], vec![], vec![], vec![], vec![]);
                for i in &a.item_lists[items] {
                    let m = &a.items[*i];
                    match m.kind {
                        ItemKind::Fn(_) => methods.push((m.name.sym, self.item_defs[src.ast as usize][i])),
                        ItemKind::TypeAlias { ty, bounds: of, .. } => {
                            if ty.is_some() {
                                self.lower_ty(a, env, ty, &mut Sink { diags, infer: None });
                            }
                            assoc.push(m.name.sym);
                            assoc_at.push(written(a, m.name.span, of).0);
                            let t = Ty::new(TyKind::Assoc { of: me, trait_: d, args: intern_tys(&own), name: m.name.sym });
                            let mut out = vec![];
                            self.lower_bounds(a, env, t, of, &mut Sink { diags, infer: None }, &mut out);
                            equal.extend(out.extract_if(.., |b| b.ty != t));
                            promises.extend(out.into_iter().map(|b| (m.name.sym, b.trait_)));
                        }
                        ItemKind::Error => {}
                        ItemKind::Const { .. } => consts.push((m.name.sym, self.item_defs[src.ast as usize][i])),
                        _ => diags.push(Diag::error("E0225", m.span, "only functions, constants and associated types can appear in a trait")),
                    }
                }
                Head::Trait(Trait { generics: g, supers: bounds.iter().map(|b| b.trait_).collect(), methods, consts, assoc, assoc_at, promises, equal })
            }
            ItemKind::Service { generics, items } => {
                self.without_callbacks(a, generics, diags);
                let g = self.generics(a, src.scope, None, generics, (None, &[]), &[], diags);
                items_twice(a, &a.item_lists[items], "service", diags);
                let mut methods = vec![];
                for i in &a.item_lists[items] {
                    let m = &a.items[*i];
                    match m.kind {
                        ItemKind::Fn(_) => methods.push((m.name.sym, self.item_defs[src.ast as usize][i])),
                        ItemKind::Error => {}
                        _ => diags.push(Diag::error("E0225", m.span, "only functions can appear in a service")),
                    }
                }
                Head::Service(Service { generics: g, methods, root_handler: None, lacks: vec![] })
            }
            ItemKind::Impl { generics, of, ty, items } => self.impl_header(d, a, src, it, generics, of, ty, items, diags),
            ItemKind::Const { ty, value } => {
                let (g, self_ty) = self.container(d);
                let env = TyEnv { scope: src.scope, generics: g.unwrap_or(&EMPTY), self_ty, assoc: self.own_assoc(d) };
                if value.is_none() && self.p.defs[self.p.defs[d].parent].kind != DefKind::Trait && self.p.defs[self.p.defs[d].parent].kind != DefKind::Service {
                    diags.push(Diag::error("E0226", it.span, format!("constant `{}` has no value", it.name.sym)));
                }
                if ty.is_none() {
                    diags.push(Diag::error("E0226", it.name.span, format!("constant `{}` needs a type", it.name.sym)).note(if it.name.sym.as_str().contains(|c: char| c.is_ascii_lowercase()) {
                        format!("write `const {0}: usize = ..`, or `let {0} = ..` inside a function", it.name.sym)
                    } else {
                        format!("write `const {}: usize = ..`", it.name.sym)
                    }));
                    return Head::Const(Ty::ERROR);
                }
                Head::Const(self.lower_ty(a, env, ty, &mut Sink { diags, infer: None }))
            }
            ItemKind::Law { params, .. } => {
                params_twice(&a.params[params], diags);
                let env = TyEnv { scope: src.scope, generics: &EMPTY, self_ty: None, assoc: &[] };
                let ps = a.params[params].iter().map(|p| Param { name: p.name.sym, mode: Mode::Read, ty: self.lower_ty(a, env, p.ty, &mut Sink { diags, infer: None }), default: None }).collect();
                let sampled = a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::SAMPLED);
                Head::Law(FnSig { params: ps, ret: if sampled { Ty::BOOL } else { Ty::UNIT }, flavor: FnFlavor::Ghost, ..plain_sig() })
            }
            ItemKind::Test { .. } => Head::Fn(plain_sig(), None),
            ItemKind::Fn(f) => {
                let (s, o) = self.fn_header(d, a, src, it, f, diags);
                Head::Fn(s, o)
            }
            ItemKind::TypeAlias { ty, generics, .. } if !matches!(self.p.defs[self.p.defs[d].parent].kind, DefKind::Impl | DefKind::Trait) => {
                if ty.is_none() {
                    let name = it.name.sym;
                    diags.push(Diag::error("E0226", it.name.span, format!("type alias `{name}` names no type")).note(format!("write `type {name} = ..`; a type without one is declared inside a trait")));
                    return Head::None;
                }
                let args: Vec<Ty> = a.generic_params[generics.params].iter().enumerate().map(|(i, p)| Ty::param(i as u32, p.name.sym)).collect();
                self.expand_alias(d, &args, it.name.span, diags, 0);
                Head::None
            }
            _ => Head::None,
        }
    }

    fn thunk_header(&self, d: DefId, diags: &mut Vec<Diag>) -> Head {
        let src = self.src[d];
        let owner = self.p.defs[d].parent;
        let (g, self_ty) = match self.p.adts.get(&owner) {
            Some(x) => (&x.generics, None),
            None => (&self.p.fns[&owner].generics, self.container(owner).1),
        };
        if src.thunk_ty.is_none()
            && let Some(x) = self.p.adts.get(&owner)
        {
            let me = Ty::adt(owner, &g.params.iter().enumerate().map(|(i, p)| Ty::param(i as u32, p.name)).collect::<Vec<_>>());
            let param = |name: Symbol, ty: Ty| Param { name, mode: Mode::Read, ty, default: None };
            let params = [param(sym::SELF_VALUE, me)].into_iter().chain(x.variants[0].fields.iter().map(|f| param(f.name, f.ty))).collect();
            return Head::Fn(FnSig { generics: g.clone(), params, ret: Ty::BOOL, flavor: FnFlavor::Ghost, has_body: false, has_contracts: true, ..plain_sig() }, None);
        }
        let env = TyEnv { scope: src.scope, generics: g, self_ty, assoc: self.own_assoc(owner) };
        let _ = diags;
        let ret = self.lower_ty(self.ast(d), env, src.thunk_ty, &mut Sink { diags: &mut vec![], infer: None });
        Head::Fn(FnSig { generics: g.clone(), ret, inline: InlineHint::Always, has_body: true, ..plain_sig() }, None)
    }

    pub fn own_assoc(&self, d: DefId) -> &[(Symbol, Ty)] {
        self.p.impls.get(&self.p.defs[d].parent).map_or(&[], |i| &i.assoc)
    }
    pub fn container(&self, d: DefId) -> (Option<&Generics>, Option<Ty>) {
        let parent = self.p.defs[d].parent;
        match self.p.defs[parent].kind {
            DefKind::Impl => {
                let i = &self.p.impls[&parent];
                (Some(&i.generics), Some(i.ty))
            }
            DefKind::Trait => (Some(&self.p.traits[&parent].generics), Some(Ty::param(0, sym::SELF_TYPE))),
            DefKind::Service => (Some(&self.p.services[&parent].generics), None),
            _ => (None, None),
        }
    }

    pub fn generics(&self, a: &Ast, scope: ScopeId, parent: Option<&Generics>, g: ast::Generics, (self_ty, assoc): (Option<Ty>, &[(Symbol, Ty)]), errors: &[Symbol], diags: &mut Vec<Diag>) -> Generics {
        let mut out = parent.cloned().unwrap_or_default();
        out.parent_count = out.params.len() as u32;
        let own = &a.generic_params[g.params];
        if own.is_empty() && g.wheres.is_empty() {
            return out;
        }
        let outer = out.params.iter().map(|x| Ident { sym: x.name, span: x.at.0 });
        find_twice(outer.chain(own.iter().map(|p| p.name)), |i, now, first| {
            if i >= out.params.len() {
                diags.push(declared_twice("generic parameter", now, first));
            }
        });
        for p in own {
            let kind = if p.const_ty.is_some() {
                let t = self.lower_ty(a, TyEnv { scope, generics: &EMPTY, self_ty: None, assoc: &[] }, p.const_ty, &mut Sink { diags, infer: None });
                if !(t.is_int() || t == Ty::BOOL || t == Ty::CHAR || t == Ty::ERROR) {
                    diags.push(Diag::error("E0227", a.tys[p.const_ty].span, "constant parameters must be integers, `bool` or `char`"));
                }
                GenericKind::Const(t)
            } else if errors.contains(&p.name.sym) {
                GenericKind::Errors
            } else {
                GenericKind::Type
            };
            out.params.push(GenericParam { name: p.name.sym, kind, at: written(a, p.name.span, p.bounds), is_named: true });
        }
        for (i, p) in own.iter().enumerate() {
            let at = out.parent_count as usize + i;
            let me = Ty::param(at as u32, p.name.sym);
            for b in &a.ty_lists[p.bounds] {
                let env = TyEnv { scope, generics: &out, self_ty, assoc };
                if let A::Fn { .. } = a.tys[*b].kind {
                    let called = self.lower_ty(a, env, *b, &mut Sink { diags, infer: None }).as_stored();
                    let is_owned = matches!(called.kind(), TyKind::Fn(f) if f.kind.is_owned());
                    if !is_owned && called != Ty::ERROR {
                        diags.push(Diag::error("E0220", a.tys[*b].span, "a type parameter for a callback is an owned one").note(format!("write `{}: move fn(..)`; a callback that is only called needs no name: take it as `body: fn(..)`", p.name.sym)));
                    } else if a.ty_lists[p.bounds].len() > 1 {
                        diags.push(Diag::error("E0220", a.tys[*b].span, format!("`{}` is a callback, so it has no other bounds", p.name.sym)));
                    } else if is_owned {
                        out.params[at].kind = GenericKind::Implicit(called);
                    }
                    continue;
                }
                let mut found = vec![];
                self.lower_whole_bound(a, env, me, *b, &mut Sink { diags, infer: None }, &mut found);
                out.bounds.extend(found);
            }
        }
        for w in &a.wheres[g.wheres] {
            let ty = self.lower_ty(a, TyEnv { scope, generics: &out, self_ty, assoc }, w.ty, &mut Sink { diags, infer: None });
            for b in &a.ty_lists[w.bounds] {
                let env = TyEnv { scope, generics: &out, self_ty, assoc };
                let mut found = vec![];
                self.lower_whole_bound(a, env, ty, *b, &mut Sink { diags, infer: None }, &mut found);
                out.bounds.extend(found);
            }
        }
        out
    }
    fn without_callbacks(&self, a: &Ast, g: ast::Generics, diags: &mut Vec<Diag>) {
        for p in &a.generic_params[g.params] {
            if let Some(b) = a.ty_lists[p.bounds].iter().find(|b| matches!(a.tys[**b].kind, A::Fn { .. })) {
                diags.push(Diag::error("E0220", a.tys[*b].span, format!("`{}` cannot be named as a callback here, only on a function and on an `impl` without a trait", p.name.sym)).note("what a callback takes and returns is checked where a function is called; write the bound on the functions that call it, or hold a `move fn(..)`"));
            }
        }
    }

    pub fn ghostly(&self, t: Ty) -> Ty {
        if self.lang.ghost.is_none() { Ty::ERROR } else { Ty::adt(self.lang.ghost, &[t]) }
    }
    fn fields(&self, a: &Ast, src: Src, g: &Generics, l: List<ast::FieldDecl>, diags: &mut Vec<Diag>) -> Vec<Field> {
        let env = TyEnv { scope: src.scope, generics: g, self_ty: None, assoc: &[] };
        let fs = &a.fields[l];
        let mut out: Vec<Field> = Vec::with_capacity(fs.len());
        find_twice(fs.iter().map(|f| f.name), |_, now, first| diags.push(declared_twice("field", now, first)));
        for f in fs {
            let mut ty = self.lower_ty(a, env, f.ty, &mut Sink { diags, infer: None }).as_stored();
            if let TyKind::Fn(ft) = ty.kind()
                && ft.kind.is_borrowed()
            {
                diags.push(Diag::error("E0212", a.tys[f.ty].span, "a borrowed callback cannot be stored in a field").note("write `move fn(..)` for an owned callback, or `once fn(..)` for one that runs once"));
                ty = Ty::ERROR;
            }
            if f.ghost && ty != Ty::ERROR {
                ty = self.ghostly(ty);
            }
            let default = self.thunks.get(&(src.ast, f.default)).copied();
            if let Some(n) = a.idents[f.from].iter().find(|n| n.sym != sym::EMPTY) {
                let d = Diag::error("E0254", n.span, format!("a field names no source: `{}` is no value here", n.sym));
                diags.push(d.note("`from ()` says that the field holds only what is written in the program; what else a field may look at, the types of the functions say that make the value"));
            }
            out.push(Field { name: f.name.sym, ty, lasting: !f.from.is_empty(), default, span: f.name.span, silent: if f.from.is_empty() { crate::from::ends_of_silent_callback(a, f.ty) } else { [Span::NONE; 2] } });
        }
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn impl_header(&self, d: DefId, a: &Ast, src: Src, it: &ast::Item, generics: ast::Generics, of: ast::TyId, ty: ast::TyId, items: List<dream_ast::ItemId>, diags: &mut Vec<Diag>) -> Head {
        let g = self.generics(a, src.scope, None, generics, (None, &[]), &[], diags);
        let env = TyEnv { scope: src.scope, generics: &g, self_ty: None, assoc: &[] };
        let self_ty = self.lower_top_ty(a, env, ty, &mut Sink { diags, infer: None });
        let mut assoc = vec![];
        for i in &a.item_lists[items] {
            if let ItemKind::TypeAlias { ty, .. } = a.items[*i].kind
                && ty.is_some()
            {
                let env = TyEnv { self_ty: Some(self_ty), assoc: &assoc, ..env };
                let t = self.lower_ty(a, env, ty, &mut Sink { diags, infer: None });
                assoc.push((a.items[*i].name.sym, t));
            }
        }
        let env = TyEnv { self_ty: Some(self_ty), assoc: &assoc, ..env };
        let mut ok = self_ty != Ty::ERROR;
        let mut target = ImplOf::Inherent;
        if of.is_some() {
            ok = false;
            self.without_callbacks(a, generics, diags);
            if let A::Path(p) = a.tys[of].kind {
                match self.type_path(a, env, p, diags) {
                    TypeRes::Def(t) if self.p.defs[t].kind == DefKind::Service => {
                        if self.p.defs[t].sealed && !self.in_std(d) && !self.trusts(d) {
                            diags.push(Diag::error("E0103", a.tys[of].span, format!("only std and a module marked `@trusted` can implement `{}`", self.p.defs[t].name)).note("std relies on what its handlers do to memory"));
                        }
                        if let TyKind::Service(s, args) = self.lower_service(a, env, of, &mut Sink { diags, infer: None }).kind() {
                            target = ImplOf::Service(s, args);
                            ok = self_ty != Ty::ERROR;
                        }
                    }
                    TypeRes::Error => {}
                    _ => {
                        if let Some((name, _)) = crate::types::assigned(a, of).next() {
                            diags.push(Diag::error("E0217", name.span, format!("an impl says what `{}` is with a line of its own", name.sym)).note(format!("write `type {} = ..` inside of the impl", name.sym)));
                        }
                        if let Some(t) = self.lower_bound(a, env, self_ty, of, &mut Sink { diags, infer: None }) {
                            if Some(&t.def) == self.p.lang.items.get(&sym::COPY) && !((self.trusts(d) || self.in_std(d)) && self_ty.as_adt().is_some_and(|(s, _)| self.module_of(s) == self.module_of(d))) {
                                diags.push(Diag::error("E0223", a.tys[of].span, "`Copy` cannot be implemented by hand").note("a type is copyable when all its parts are"));
                            } else if t.def == self.lang.owned && self.lang.owned.is_some() {
                                diags.push(Diag::error("E0223", a.tys[of].span, "`Owned` cannot be implemented by hand").note(crate::owned::RULE).note("remove this `impl`: where the type borrows nothing, the bound holds already"));
                            } else if Some(&t.def) == self.p.lang.items.get(&sym::PLAIN) {
                                diags.push(Diag::error("E0223", a.tys[of].span, "`Plain` cannot be implemented by hand").note(crate::resolve::PLAIN_RULE));
                            } else if Some(&t.def) == self.p.lang.items.get(&sym::WORDWISE) {
                                diags.push(Diag::error("E0223", a.tys[of].span, "`Wordwise` cannot be implemented by hand").note(crate::resolve::WORDWISE_RULE));
                            } else if self.p.defs[t.def].sealed && !self.in_std(d) {
                                diags.push(Diag::error("E0103", a.tys[of].span, format!("only std can implement `{}`", self.p.defs[t.def].name)).note("its methods and the types built on it work on the numbers of the machine; implement `Num` instead"));
                            }
                            if let TyKind::Any(any) = self_ty.kind()
                                && crate::any::args_of(&self.p, any, t.def).is_some()
                            {
                                let shown = self.show(self_ty);
                                diags.push(Diag::error("E0223", a.tys[of].span, format!("`{shown}` has the methods of `{}` already: they are those of the value behind it", self.p.defs[t.def].name)));
                            }
                            target = ImplOf::Trait(t);
                            let left: Vec<(Symbol, Ty)> = self.assoc_defaults(self_ty, t).into_iter().filter(|x| !assoc.iter().any(|y| y.0 == x.0)).collect();
                            assoc.extend(left);
                            ok = self_ty != Ty::ERROR;
                        }
                    }
                }
            } else {
                diags.push(Diag::error("E0220", a.tys[of].span, "expected a trait or a service before `for`"));
            }
        }
        items_twice(a, &a.item_lists[items], IMPL, diags);
        let mut methods: FxHashMap<Symbol, DefId> = FxHashMap::default();
        for i in &a.item_lists[items] {
            let m = &a.items[*i];
            match m.kind {
                ItemKind::Fn(_) | ItemKind::Const { .. } => _ = methods.insert(m.name.sym, self.item_defs[src.ast as usize][i]),
                ItemKind::TypeAlias { .. } | ItemKind::Error => {}
                _ => diags.push(Diag::error("E0225", m.span, "only functions, constants and associated types can appear in an impl")),
            }
        }
        let used = |i: usize| self_ty.any(&mut |t| matches!(t.kind(), TyKind::Param(k, _) if k as usize == i));
        for (i, p) in g.params.iter().enumerate() {
            let in_target = match target {
                ImplOf::Trait(t) => t.args,
                ImplOf::Service(_, args) => args,
                ImplOf::Inherent => &[],
            };
            let hit = used(i) || in_target.iter().any(|t| t.any(&mut |t| matches!(t.kind(), TyKind::Param(k, _) if k as usize == i)));
            if ok && !hit {
                diags.push(Diag::error("E0228", it.name.span, format!("generic parameter `{}` does not appear in the implemented type", p.name)));
                ok = false;
            }
        }
        let text = |e: &ast::ExprId| if let ExprKind::Str(s) = a.exprs[*e].kind { Some(s) } else { None };
        let lacks = a.attrs[it.attrs].iter().filter(|x| x.name.sym == sym::LACKS).filter_map(|x| match &a.expr_lists[x.args] {
            [system, why] => Some((text(system)?, text(why)?)),
            _ => None,
        });
        let root = a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::ROOT).then(|| lacks.collect());
        let _ = d;
        if !ok {
            target = ImplOf::Inherent;
        }
        Head::Impl(Impl { generics: g, of: target, ty: if ok { self_ty } else { Ty::ERROR }, methods, assoc }, root)
    }

    fn fn_header(&self, d: DefId, a: &Ast, src: Src, it: &ast::Item, f: ast::FnDecl, diags: &mut Vec<Diag>) -> (FnSig, Option<OpaqueIter>) {
        let (parent, self_ty) = self.container(d);
        let mut errors = vec![];
        let mut note = |l: List<ast::TyId>| {
            for t in &a.ty_lists[l] {
                if let A::Path(p) = a.tys[*t].kind
                    && let Some(i) = a.single_ident(p)
                {
                    errors.push(i.sym);
                }
            }
        };
        if !f.generics.params.is_empty() {
            note(f.fails);
            for p in &a.params[f.params] {
                if p.ty.is_some()
                    && let A::Fn { fails, .. } = a.tys[p.ty].kind
                {
                    note(fails);
                }
            }
        }
        let mut g = self.generics(a, src.scope, parent, f.generics, (self_ty, self.own_assoc(d)), &errors, diags);
        let mut params: Vec<Param> = Vec::with_capacity(f.params.len());
        let mut has_self = false;
        let (mut implicit, mut silent) = (vec![], vec![]);
        params_twice(&a.params[f.params], diags);
        for (i, p) in a.params[f.params].iter().enumerate() {
            let env = TyEnv { scope: src.scope, generics: &g, self_ty, assoc: self.own_assoc(d) };
            let mut ty = if p.name.sym == sym::SELF_VALUE && p.ty.is_none() {
                has_self = i == 0;
                match self_ty {
                    Some(t) if i == 0 => t,
                    _ if i == 0 && self.p.defs[self.p.defs[d].parent].kind == DefKind::Service => Ty::ERROR,
                    _ => {
                        diags.push(Diag::error("E0229", p.name.span, if self_ty.is_some() { "`self` must be the first parameter" } else { "`self` is only allowed in functions inside a trait or an impl" }));
                        Ty::ERROR
                    }
                }
            } else {
                self.lower_top_ty(a, env, p.ty, &mut Sink { diags, infer: None })
            };
            if p.mode == ast::Mode::Move {
                ty = ty.as_stored();
            } else if let TyKind::Fn(ft) = ty.kind()
                && ft.kind == FnKind::Single
                && let A::Fn { needs, .. } = a.tys[p.ty].kind
                && let Some(n) = a.ty_lists[needs].first()
            {
                diags.push(Diag::error("E0300", a.tys[*n].span, crate::types::NO_SERVICES.0).note(crate::types::NO_SERVICES.1));
                ty = Ty::func_from(FnKind::Once, ft.params, ft.ret, &[], ft.fails, ft.from);
            }
            let by_bound = match ty.kind() {
                TyKind::Fn(ft) => ft.kind.is_borrowed(),
                TyKind::Adt(x, _) => x == self.lang.iter && x.is_some(),
                _ => false,
            };
            if let TyKind::Fn(ft) = ty.kind()
                && let TyKind::Adt(x, _) = ft.ret.kind()
                && x == self.lang.iter
                && x.is_some()
            {
                if !by_bound {
                    diags.push(Diag::error("E0211", a.tys[p.ty].span, "an owned callback cannot return an `Iter`").note("return a `Vec` instead"));
                }
                let at = (g.params.len() + implicit.len()) as u32;
                implicit.push(GenericParam { name: p.name.sym, kind: GenericKind::Implicit(ft.ret), at: Written(p.name.span), is_named: false });
                ty = Ty::func_like(ft.kind, ft.params, Ty::param(at, p.name.sym), ft.needs, ft.fails, ft.from, ft.like);
            }
            if by_bound {
                let at = (g.params.len() + implicit.len()) as u32;
                implicit.push(GenericParam { name: p.name.sym, kind: GenericKind::Implicit(ty), at: Written(p.name.span), is_named: false });
                ty = Ty::param(at, p.name.sym);
            }
            if p.from.is_empty() {
                silent.extend(Some((params.len() as u32, crate::from::ends_of_silent_callback(a, p.ty))).filter(|s| s.1 != [Span::NONE; 2]));
            }
            params.push(Param { name: p.name.sym, mode: mode(p.mode), ty, default: self.thunks.get(&(src.ast, p.default)).copied() });
        }
        g.params.extend(implicit);
        let env = TyEnv { scope: src.scope, generics: &g, self_ty, assoc: self.own_assoc(d) };
        let sink = &mut Sink { diags, infer: None };
        let mut ret = if f.ret.is_some() { self.lower_top_ty(a, env, f.ret, sink).as_stored() } else { Ty::UNIT };
        let (mut needs, shared) = self.lower_needs(a, env, f.needs, sink);
        let alloc = Ty::new(TyKind::Service(self.lang.alloc, &[]));
        if f.flavor == ast::FnFlavor::Comptime && self.lang.alloc.is_some() && !needs.contains(&alloc) {
            needs.push(alloc);
        }
        if f.flavor == ast::FnFlavor::Macro {
            let name = it.name;
            if let Some((_, at)) = needs.iter().zip(&a.ty_lists[f.needs]).find(|(n, _)| **n != alloc && **n != Ty::ERROR) {
                sink.diags.push(Diag::error("E0316", a.tys[*at].span, format!("the macro `{}` cannot need a service", name.sym)).note("macros are pure: the same input always makes the same code"));
            }
            let of_item = params.len() == 2 && matches!(params[1].ty.kind(), TyKind::Adt(x, _) if x == self.lang.item);
            if of_item && ast::attribute::is_of_the_language(name.sym) {
                sink.diags.push(Diag::error("E0316", name.span, format!("`@{}` is an attribute of the language", name.sym)).note("an attribute of your own needs another name"));
            }
            if params.len() != 1 && !of_item {
                sink.diags.push(Diag::error("E0316", name.span, format!("the macro `{}` takes {} parameters", name.sym, params.len())).note(format!("a macro takes the tokens of its block, `macro {0}(input: Tokens) -> Code`, or as an attribute its arguments and the item, `macro {0}(args: Tokens, item: Item) -> Code`", name.sym)));
            }
        }
        let fails = self.lower_fails(a, env, f.fails, sink);
        let mut opaque = None;
        let mut generator = None;
        if let TyKind::Adt(x, args) = ret.kind()
            && x == self.lang.iter
            && x.is_some()
        {
            let ids: Vec<Ty> = g.params.iter().enumerate().map(|(i, p)| Ty::param(i as u32, p.name)).collect();
            ret = Ty::new(TyKind::Opaque(d, intern_tys(&ids)));
            opaque = Some(OpaqueIter { item: args[0], hidden: None });
            if a.tokens[f.body_tokens.range()].iter().any(|t| t.kind == TokenKind::KwYield) {
                generator = Some(args[0]);
            }
        } else if let TyKind::Fn(ft) = ret.kind()
            && ft.kind.is_borrowed()
        {
            diags.push(Diag::error("E0212", a.tys[f.ret].span, "a borrowed callback cannot be returned").note("write `move fn(..)` for an owned callback, or `once fn(..)` for one that runs once"));
            ret = Ty::ERROR;
        }
        let from = if [f.from, f.fails_from].iter().chain(a.params[f.params].iter().map(|p| &p.from)).all(|from| from.is_empty()) {
            vec![]
        } else {
            let stated: Vec<Stated> = a.params[f.params].iter().zip(&params).zip(0..).map(|((p, q), into)| crate::from::stated(self, &g.bounds, into, p.name.sym, (q.mode, q.ty), p.from)).collect();
            crate::from::clauses(a, &stated, [f.from, f.fails_from], self.p.defs[self.p.defs[d].parent].kind == DefKind::Service, needs.contains(&alloc), diags)
        };
        let mut sig = FnSig {
            generics: g,
            flavor: match f.flavor {
                ast::FnFlavor::Normal => FnFlavor::Normal,
                ast::FnFlavor::Comptime => FnFlavor::Comptime,
                ast::FnFlavor::Ghost => FnFlavor::Ghost,
                ast::FnFlavor::Macro => FnFlavor::Macro,
            },
            params: params.into(),
            has_self,
            ret,
            written: if f.ret.is_some() && matches!(a.tys[f.ret].kind, ast::TyKind::View(_)) && ret.always_copy() && !matches!(ret.kind(), TyKind::Str | TyKind::Slice(_) | TyKind::Ptr(_)) { Ty::new(TyKind::View(ret)) } else { Ty::UNIT },
            generator,
            needs: needs.into(),
            shared: shared.into(),
            fails: fails.into(),
            from: from.into(),
            silent: silent.into(),
            has_body: f.body.is_some() || !f.body_tokens.is_empty(),
            has_contracts: !f.requires.is_empty() || !f.ensures.is_empty(),
            ..plain_sig()
        };
        let mut native = false;
        let given = || {
            let text = |e: &ast::ExprId| if let ExprKind::Str(s) = a.exprs[*e].kind { Some(s) } else { None };
            let args = a.attrs[it.attrs].iter().find(|x| x.name.sym == sym::SYMBOL).map(|x| &a.expr_lists[x.args]);
            args.map_or((None, None), |x| (x.first().and_then(text), x.get(1).and_then(text)))
        };
        for at in &a.attrs[it.attrs] {
            match at.name.sym {
                sym::INLINE => sig.inline = InlineHint::Always,
                sym::NOINLINE => sig.inline = InlineHint::Never,
                sym::COLD => sig.cold = true,
                sym::FOLDED => sig.folded = true,
                sym::NEWER_CPU => sig.newer = true,
                sym::ALIGN => {
                    if let [e] = a.expr_lists[at.args]
                        && let ExprKind::Int { value: n, .. } = a.exprs[e].kind
                        && n.is_power_of_two()
                        && n <= MOST_ALIGN
                    {
                        sig.align_log2 = n.trailing_zeros() as u8;
                    }
                }
                sym::WITHOUT_VECTORS => sig.scalar = true,
                sym::CHECKED => sig.checked = true,
                sym::ONLY_WITH if self.comes_with_the_compiler(d) => sig.only_with = self.companions(a, src.scope, it, f, at, diags).into(),
                sym::FOREIGN if at.applied => {
                    let is_weak = a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::WEAK);
                    let (symbol, system) = given();
                    let symbol = symbol.unwrap_or(it.name.sym);
                    let symbol = if is_weak { Symbol::intern(&format!("{symbol}?")) } else { symbol };
                    let is_view = |p: &ast::Param| p.ty.is_some() && matches!(a.tys[p.ty].kind, ast::TyKind::View(_));
                    let by_address = a.params[f.params].iter().take(64).enumerate().map(|(i, p)| (is_view(p) as u64) << i).sum();
                    if let Some(p) = a.params[f.params].iter().skip(64).find(|p| is_view(p)) {
                        diags.push(Diag::error("E0717", p.name.span, "only the first 64 parameters of a function that C calls can be a `view`").note("take a `ptr` here, or move the parameter further to the front"));
                    }
                    let has = |s: Symbol| a.attrs[it.attrs].iter().any(|x| x.name.sym == s);
                    let moment = if has(sym::AT_LOAD) { Moment::Loaded } else if has(sym::AT_UNLOAD) { Moment::Unloaded } else { Moment::Any };
                    sig.c = Some(CFn::Called { symbol, by_address, moment, system });
                }
                sym::C_OWN if at.applied => sig.c = Some(CFn::Own { symbol: given().0.unwrap_or(it.name.sym) }),
                sym::C_IMPORT if at.applied => {
                    sig.c = Some(CFn::Imported);
                    sig.place = match a.expr_lists[at.args] {
                        [symbol, by_address] => match (a.exprs[symbol].kind, a.exprs[by_address].kind) {
                            (ExprKind::Str(symbol), ExprKind::Int { value, .. }) => Some(Box::new((symbol, value))),
                            _ => None,
                        },
                        _ => None,
                    };
                }
                sym::OVERLAPPING => sig.callbacks = sig.callbacks.and(Callbacks::OVERLAPPING),
                sym::PARALLEL => sig.callbacks = sig.callbacks.and(Callbacks::PARALLEL),
                sym::ELSEWHERE => sig.callbacks = sig.callbacks.and(Callbacks::ELSEWHERE),
                sym::KEEPS => sig.keeps = true,
                sym::EMPTIES => sig.empties = true,
                sym::GIVES_BACK => sig.gives_back = true,
                sym::IN_TURNS => sig.in_turns = true,
                sym::NEVER_LOSES => {
                    for e in &a.expr_lists[at.args] {
                        let named = |p: &GenericParam| matches!(a.exprs[*e].kind, ExprKind::Str(s) if s == p.name);
                        match sig.generics.params.iter().take(64).position(named) {
                            Some(i) => sig.never_loses |= 1 << i,
                            None => diags.push(Diag::error("E0230", at.span, "`@never_loses` names type parameters of the function")),
                        }
                    }
                }
                sym::NATIVE => {
                    native = true;
                    sig.flavor = FnFlavor::Comptime;
                }
                sym::INTRINSIC => match a.expr_lists[at.args].first().map(|e| a.exprs[*e].kind) {
                    Some(ExprKind::Str(s)) if Intrinsic::from_name(s).is_some() => sig.intrinsic = Intrinsic::from_name(s),
                    _ => diags.push(Diag::error("E0230", at.span, "unknown intrinsic")),
                },
                _ => {}
            }
        }
        let parent_kind = self.p.defs[self.p.defs[d].parent].kind;
        let known_to_prover = sig.flavor == FnFlavor::Ghost && a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::LANG);
        if !sig.has_body && !native && sig.intrinsic.is_none() && !known_to_prover && !matches!(parent_kind, DefKind::Trait | DefKind::Service) {
            diags.push(Diag::error("E0231", it.name.span, format!("function `{}` has no body", it.name.sym)));
        }
        if let Some(x) = sig.shared.first()
            && (sig.c.is_some() || sig.flavor != FnFlavor::Normal)
        {
            let x = self.show(*x);
            let who = if sig.c.is_some() { "a function between Dream and C" } else { "a function that runs in the compiler" };
            diags.push(Diag::error("E0213", it.name.span, format!("{who} cannot ask for a shared `{x}`")).note(format!("`provide` the `{x}` inside, where the parallel work starts")));
        }
        if has_self && parent_kind == DefKind::Service {
            diags.push(Diag::error("E0229", it.name.span, "service methods take no `self`; the handler's methods do"));
            sig.params = sig.params[1..].into();
            sig.has_self = false;
        }
        let in_impl = parent_kind == DefKind::Impl && self.p.impls[&self.p.defs[d].parent].of != ImplOf::Inherent;
        if sig.has_body && !in_impl && parent_kind != DefKind::Trait && !sig.generics.params.is_empty() && !a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::MOVES) {
            self.imply_copies(&mut sig, opaque.map(|o| o.item));
        }
        (sig, opaque)
    }

    fn companions(&self, a: &Ast, scope: ScopeId, it: &ast::Item, f: ast::FnDecl, at: &ast::Attr, diags: &mut Vec<Diag>) -> Vec<DefId> {
        let has_body = f.body.is_some() || !f.body_tokens.is_empty();
        let says_nothing = f.ret.is_none() && f.fails.is_empty() && f.ensures.is_empty() && has_body && f.flavor == ast::FnFlavor::Normal;
        if !says_nothing || a.params[f.params].iter().any(|p| p.mode == ast::Mode::Move) || a.attrs[it.attrs].iter().any(|x| x.name.sym == sym::FOREIGN) {
            diags.push(Diag::error("E0104", at.span, "only a function that gives and promises nothing can be `@only_with` others").note("a program that cannot reach the others leaves the call out: the function has no result, `fails`, `ensures` or `move` parameters"));
            return vec![];
        }
        let named = |e: &ast::ExprId| if let ExprKind::Path(p) = a.exprs[*e].kind { Some(p) } else { None };
        let paths: Vec<Option<ast::Path>> = a.expr_lists[at.args].iter().map(named).collect();
        if paths.is_empty() || paths.contains(&None) {
            diags.push(Diag::error("E0104", at.span, "`@only_with` takes the names of functions, as in `@only_with(pop_up, ask)`"));
            return vec![];
        }
        let env = TyEnv { scope, generics: &EMPTY, self_ty: None, assoc: &[] };
        paths.into_iter().flatten().filter_map(|p| self.function_named(a, env, p, "`@only_with` takes the names of functions that stand in modules", diags)).collect()
    }

    fn imply_copies(&self, sig: &mut FnSig, item: Option<Ty>) {
        let ret = item.unwrap_or(sig.ret);
        let copy = TraitRef { def: self.lang.copy, args: &[] };
        for i in 0..sig.generics.params.len() as u32 {
            let p = &sig.generics.params[i as usize];
            let me = Ty::param(i, p.name);
            if p.kind != GenericKind::Type || !self.owns(ret, me) || copy.def.is_none() || crate::resolve::in_env(&self.p, &sig.generics.bounds, me, copy) {
                continue;
            }
            let has = |t: Ty| t.any(&mut |x| x == me);
            let from_ptr = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Ptr(y) if has(y)));
            let borrowed = sig.params.iter().any(|q| q.mode == Mode::Read && self.mentions_held(q.ty, i, false, &mut vec![]));
            let given = sig.params.iter().any(|q| q.mode != Mode::Read && has(q.ty) || from_ptr(q.ty));
            let called = sig.generics.params.iter().any(|q| match q.kind {
                GenericKind::Implicit(b) => match b.kind() {
                    TyKind::Fn(f) => has(f.ret) || f.params.iter().any(|x| x.0 == Mode::Mut && has(x.1)),
                    _ => has(b),
                },
                _ => false,
            }) || sig.params.iter().any(|q| self.hands_out(q.ty, i, &mut vec![]));
            if borrowed && !given && !called && !sig.generics.bounds.iter().any(|b| b.ty == me && crate::resolve::with_supers(&self.p, me, b.trait_).iter().any(|t| self.can_make(*t, me))) {
                sig.generics.bounds.push(Bound { ty: me, trait_: copy });
            }
        }
    }
    fn may_be_many(&self, t: Ty) -> bool {
        let known = head_key(t).and_then(|k| self.p.impl_index.get(&(self.lang.copy, k)));
        known.is_some_and(|all| all.iter().any(|d| self.p.impls[d].generics.bounds.iter().all(|b| b.trait_.def == self.lang.owned))) || t.as_adt().is_some_and(|(d, _)| self.p.adts.get(&d).is_some_and(|a| a.lasts))
    }
    fn owns(&self, t: Ty, x: Ty) -> bool {
        match t.kind() {
            _ if t == x => true,
            TyKind::Tuple(ts) => ts.iter().any(|t| self.owns(*t, x)),
            TyKind::Adt(..) if self.may_be_many(t) => false,
            TyKind::Adt(d, ts) => ts.iter().enumerate().any(|(i, t)| self.owns(*t, x) && self.holds_argument(d, i as u32, true, &mut vec![])),
            TyKind::Array(_, n) if n.kind() == TyKind::ConstInt(0) => false,
            TyKind::Array(t, _) => self.owns(t, x),
            _ => false,
        }
    }
    fn holds_argument(&self, d: DefId, i: u32, as_its_own: bool, seen: &mut Vec<(DefId, u32)>) -> bool {
        let Some(a) = self.p.adts.get(&d) else { return true };
        if seen.contains(&(d, i)) {
            return false;
        }
        seen.push((d, i));
        a.variants.iter().flat_map(|v| &v.fields).any(|f| self.mentions_held(f.ty, i, as_its_own, seen))
    }
    fn mentions_held(&self, t: Ty, i: u32, as_its_own: bool, seen: &mut Vec<(DefId, u32)>) -> bool {
        let has = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if i == j));
        match t.kind() {
            TyKind::Param(j, _) => i == j,
            TyKind::Adt(..) if as_its_own && self.may_be_many(t) => false,
            TyKind::Adt(d, ts) => ts.iter().enumerate().any(|(j, t)| self.mentions_held(*t, i, as_its_own, seen) && self.holds_argument(d, j as u32, as_its_own, seen)),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.mentions_held(*t, i, as_its_own, seen)),
            TyKind::Array(_, n) if n.kind() == TyKind::ConstInt(0) => false,
            TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_) if as_its_own => false,
            TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::View(t) | TyKind::MutRef(t) | TyKind::Ptr(t) => self.mentions_held(t, i, as_its_own, seen),
            _ if !has(t) => false,
            TyKind::Any(any) => !crate::any::meets(&self.p, any).any(|(of, known)| {
                known.iter().any(|(_, t)| has(*t)) || crate::resolve::with_supers(&self.p, t, of).iter().any(|t| self.gives_one_of(*t, vec![], &|x| has(x)))
            }),
            _ => true,
        }
    }
    fn hands_out(&self, t: Ty, i: u32, seen: &mut Vec<(DefId, u32)>) -> bool {
        let has = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(j, _) if i == j));
        match t.kind() {
            TyKind::Fn(f) => has(f.ret) || f.params.iter().any(|p| p.0 == Mode::Mut && has(p.1)),
            TyKind::Adt(d, ts) => ts.iter().enumerate().any(|(j, t)| has(*t) && (self.hands_out(*t, i, seen) || self.hands_out_argument(d, j as u32, seen))),
            TyKind::Tuple(ts) => ts.iter().any(|t| self.hands_out(*t, i, seen)),
            TyKind::Array(t, _) | TyKind::Slice(t) | TyKind::View(t) | TyKind::MutRef(t) | TyKind::Ptr(t) => self.hands_out(t, i, seen),
            _ => false,
        }
    }
    fn hands_out_argument(&self, d: DefId, i: u32, seen: &mut Vec<(DefId, u32)>) -> bool {
        let Some(a) = self.p.adts.get(&d) else { return false };
        if seen.contains(&(d, i)) {
            return false;
        }
        seen.push((d, i));
        let says_so = self.ast(d).attrs[self.item(d).attrs].iter().any(|x| x.name.sym == sym::MOVES);
        says_so || a.variants.iter().flat_map(|v| &v.fields).any(|f| self.hands_out(f.ty, i, seen))
    }
    fn can_make(&self, t: TraitRef, me: Ty) -> bool {
        self.gives_one_of(t, vec![sym::SELF_TYPE], &|x| x.any(&mut |x| x == me))
    }
    fn gives_one_of(&self, t: TraitRef, mut names: Vec<Symbol>, is_one: &dyn Fn(Ty) -> bool) -> bool {
        let ItemKind::Trait { items, generics, .. } = self.item(t.def).kind else { return false };
        let a = self.ast(t.def);
        names.extend(a.generic_params[generics.params].iter().zip(t.args).filter(|(_, x)| is_one(**x)).map(|(p, _)| p.name.sym));
        a.item_lists[items].iter().any(|i| match a.items[*i].kind {
            ItemKind::Fn(f) => f.ret.is_some() && names_one_of(a, f.ret, &names) && !a.wheres[f.generics.wheres].iter().any(|w| names_self(a, w.ty)),
            _ => false,
        })
    }

    fn derives_clone(&self, d: DefId) -> bool {
        let a = self.ast(d);
        let derives = a.attrs[self.item(d).attrs].iter().filter(|at| at.name.sym == sym::DERIVE).flat_map(|at| &a.expr_lists[at.args]);
        let clone = self.p.defs[self.lang.clone].name;
        derives.into_iter().any(|e| matches!(a.exprs[*e].kind, dream_ast::ExprKind::Path(p) if a.segs[p.segs].last().is_some_and(|s| s.name.sym == clone)))
    }
    fn index_own_clones(&mut self) {
        let written = |(d, i): (&DefId, &Impl)| match (i.of, i.ty.kind()) {
            (ImplOf::Trait(t), TyKind::Adt(a, _)) if t.def == self.lang.clone && !self.in_std(*d) => Some(a),
            _ => None,
        };
        let types: Vec<DefId> = self.p.impls.iter_from(self.old.impls).filter_map(written).collect();
        if types.is_empty() {
            return;
        }
        let derive = Symbol::intern("derive_clone");
        let of_std = !self.p.defs.iter_enumerated().any(|(d, x)| x.name == derive && !self.in_std(d));
        let own: Vec<DefId> = types.into_iter().filter(|a| !(of_std && self.derives_clone(*a))).collect();
        if !own.is_empty() {
            self.p.own_clone.extend(own);
            self.p.impl_cache.forget_copyable();
        }
    }
    fn index_what_gives_back(&mut self, diags: &mut Vec<Owned>) {
        let mut found = vec![];
        for (d, s) in self.p.fns.iter_from(self.old.fns).filter(|(_, s)| s.gives_back) {
            let written = self.p.impls.get(&self.p.defs[*d].parent).filter(|i| i.of == ImplOf::Inherent).and_then(|i| i.ty.as_adt());
            let is_whole = |args: Tys| args.len() == s.generics.params.len() && args.iter().enumerate().all(|(i, t)| matches!(t.kind(), TyKind::Param(k, _) if k as usize == i));
            let is_right = s.has_self && s.params.len() == 1 && s.params[0].mode == Mode::Move && s.ret == Ty::UNIT && s.fails.is_empty() && s.needs.iter().all(|n| matches!(n.kind(), TyKind::Service(x, _) if x == self.lang.alloc));
            match written {
                Some((a, args)) if is_right && is_whole(args) => found.push((a, *d)),
                _ => {
                    let note = "it is called when the last owner of a value ends: write `fn give_back(move self) needs Alloc` in the `impl` of the type, for all of its parameters";
                    diags.push((*d, Diag::error("E0104", self.p.defs[*d].span, "`@gives_back` marks the method that ends a value").note(note)));
                }
            }
        }
        for (a, d) in found {
            self.p.gives_back.insert(a, d);
        }
    }
    fn index_what_runs_in_turns(&mut self, diags: &mut Vec<Owned>) {
        let marked: Vec<DefId> = self.p.fns.iter_from(self.old.fns).filter(|(_, s)| s.in_turns).map(|(d, _)| *d).collect();
        for d in marked {
            let of = |name: Symbol| self.p.fns.iter_from(self.old.fns).map(|(x, _)| *x).find(|x| self.p.defs[*x].parent == self.p.defs[d].parent && self.p.defs[*x].name == name);
            let is_on_what_changes = |x: DefId| self.p.fns[&x].has_self && self.p.fns[&x].params[0].mode == Mode::Mut;
            match IN_TURNS.map(|n| of(Symbol::intern(n)).filter(|x| is_on_what_changes(*x))) {
                [Some(before), Some(turn), Some(after)] if is_on_what_changes(d) && self.p.fns[&d].params.len() == 2 => {
                    self.p.in_turns.insert(d, [before, turn, after]);
                }
                _ => diags.push((d, Diag::error("E0104", self.p.defs[d].span, "`@in_turns` marks a method of which the same `impl` has a second form for loops").note(format!("the forms are called `{}`", IN_TURNS.join("`, `"))))),
            }
        }
    }
    fn reaches_outside(&self, d: DefId, i: &Impl) -> bool {
        let packages = &self.sm.packages;
        let Some(home) = packages.number_of(self.module_name_of(d)).filter(|n| packages.members[*n].program.is_some()) else { return false };
        let is_own = |d: DefId| packages.number_of(self.module_name_of(d)) == Some(home);
        !crate::is_of_its_own(&self.p, d, i, is_own)
    }
    fn outside_of_its_package(&self, d: DefId, i: &Impl) -> Option<Diag> {
        let home = self.package_of(d);
        let package = self.sm.packages.package_of(self.name(home).as_str())?;
        let is_own = |d: DefId| self.package_of(d) == home;
        let has_own = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::Adt(d, _) | TyKind::Service(d, _) if is_own(d)));
        let owns = |t: Ty| t.as_adt().is_some_and(|(a, _)| is_own(a));
        let (what, note) = match i.of {
            ImplOf::Inherent if owns(i.ty) || i.ty.as_adt().is_some_and(|(_, args)| !args.is_empty() && args.iter().all(|t| owns(*t))) => return None,
            ImplOf::Inherent => (format!("the package `{package}` cannot add methods to `{}`, which is not its own", self.show(i.ty)), "declare a trait with these methods in the package and implement that, or write functions"),
            ImplOf::Service(s, _) if !is_own(s) && self.p.services[&s].root_handler == Some(d) => {
                (format!("the package `{package}` cannot be the system behind `{}`, which is not its own service", self.name(s)), "without `@root` it is a handler like any other, and who wants it writes `provide`")
            }
            ImplOf::Trait(TraitRef { def, args, .. }) | ImplOf::Service(def, args) => {
                if is_own(def) || has_own(i.ty) || args.iter().any(|t| has_own(*t)) {
                    return None;
                }
                (format!("the package `{package}` cannot implement `{}` for `{}`: neither is its own", self.name(def), self.show(i.ty)), "two packages could do the same, and a program that uses both would have two meanings: implement it for a type of the package that holds the value")
            }
        };
        Some(Diag::error("E0724", self.impl_span(d), what).note(note))
    }
    fn index_impls(&mut self, diags: &mut Vec<Owned>) {
        let State { p, old, .. } = &mut self.known;
        let mut touched = vec![];
        for (d, i) in p.impls.iter_from(old.impls) {
            let (target, map) = match i.of {
                ImplOf::Trait(t) => (t.def, &mut p.impls_of_trait),
                ImplOf::Service(s, _) => (s, &mut p.impls_of_service),
                ImplOf::Inherent => continue,
            };
            p.impl_index.entry((target, head_key(i.ty).unwrap_or(0))).or_default().push(*d);
            let impls = map.or_default(target);
            if impls.last().is_none_or(|l| (l.0 as usize) < old.defs) {
                touched.push(target);
            }
            impls.push(*d);
        }
        self.settle_open(diags);
        self.settle_impls(diags);
        self.index_own_clones();
        let mut found = vec![];
        for target in touched {
            let impls = self.p.impls_of_trait.get(&target).or_else(|| self.p.impls_of_service.get(&target)).unwrap();
            self.check_overlap(impls, &mut found);
        }
        found.sort_by_key(|d| d.0);
        diags.extend(found.into_iter().map(|d| d.1));
    }
    fn check_overlap(&self, impls: &[DefId], found: &mut Vec<([Position; 2], Owned)>) {
        let mut groups: FxHashMap<u64, Vec<DefId>> = FxHashMap::default();
        let is_known = |d: &&DefId| {
            let i = &self.p.impls[*d];
            let args = if let ImplOf::Trait(TraitRef { args, .. }) | ImplOf::Service(_, args) = i.of { args } else { &[] };
            !i.ty.has(flags::ERROR) && !args.iter().any(|t| t.has(flags::ERROR))
        };
        for d in impls.iter().filter(is_known) {
            groups.entry(head_key(self.p.impls[d].ty).unwrap_or(0)).or_default().push(*d);
        }
        let blanket = groups.remove(&0).unwrap_or_default();
        let starts = Starts::default();
        let mut report = |x: DefId, y: DefId| {
            if !(self.is_old(x) && self.is_old(y)) && self.overlaps(x, y) {
                let mut both = [self.place_of(x, &starts), self.place_of(y, &starts)];
                both.sort();
                let [first, second] = both.map(|p| p.3);
                let what = match self.p.impls[&first].of {
                    ImplOf::Trait(t) => self.name(t.def),
                    ImplOf::Service(s, _) => self.name(s),
                    ImplOf::Inherent => sym::EMPTY,
                };
                let d = Diag::error("E0232", self.impl_span(second), format!("`{what}` is implemented twice for `{}`", self.show(self.p.impls[&second].ty)));
                let d = if self.in_std(first) && !self.in_std(second) { d.note("std has this one, so yours can go: remove it") } else { d };
                both.reverse();
                found.push((both, (second, d.label(self.impl_span(first), "first implemented here"))));
            }
        };
        for g in groups.values().chain([&blanket]) {
            let mut told_apart: FxHashMap<u64, Vec<DefId>> = FxHashMap::default();
            let mut loose: Vec<DefId> = vec![];
            for (i, x) in g.iter().enumerate() {
                loose.iter().for_each(|y| report(*y, *x));
                match inner_key(self.p.impls[x].ty) {
                    Some(k) => {
                        let same = told_apart.entry(k).or_default();
                        same.iter().for_each(|y| report(*y, *x));
                        same.push(*x);
                    }
                    None => {
                        g[..i].iter().filter(|y| !loose.contains(y)).for_each(|y| report(*y, *x));
                        loose.push(*x);
                    }
                }
            }
        }
        for b in blanket.iter().filter(|b| !self.clones_copies(**b)) {
            groups.values().flatten().for_each(|x| report(*b, *x));
        }
    }
    fn clones_copies(&self, d: DefId) -> bool {
        let i = &self.p.impls[&d];
        matches!(i.of, ImplOf::Trait(t) if t.def == self.lang.clone) && i.generics.bounds.iter().any(|b| b.trait_.def == self.lang.copy)
    }
    fn overlaps(&self, x: DefId, y: DefId) -> bool {
        let (a, b) = (&self.p.impls[&x], &self.p.impls[&y]);
        let args = |i: &Impl| match i.of {
            ImplOf::Trait(t) => t.args,
            ImplOf::Service(_, a) => a,
            ImplOf::Inherent => &[],
        };
        let mut inf = Infer::overlapping(&self.p);
        let mut fresh = |i: &Impl| -> Vec<Ty> { i.generics.params.iter().map(|_| inf.fresh(Kind::Any, Span::NONE)).collect() };
        let (ga, gb) = (fresh(a), fresh(b));
        if !inf.unify(a.ty.subst(&ga), b.ty.subst(&gb)) || !args(a).iter().zip(args(b)).all(|(s, t)| inf.unify(s.subst(&ga), t.subst(&gb))) {
            return false;
        }
        let excluded = |i: &Impl, g: &[Ty]| {
            i.generics.bounds.iter().any(|b| {
                let t = inf.zonk(b.ty.subst(g));
                !t.has(flags::INFER | flags::PARAM | flags::ERROR) && b.trait_.args.is_empty() && !crate::resolve::holds(&self.p, &[], t, b.trait_)
            })
        };
        !excluded(a, &ga) && !excluded(b, &gb)
    }
    pub fn impl_span(&self, d: DefId) -> Span {
        match self.item(d).kind {
            ItemKind::Impl { of, ty, .. } => {
                let a = self.ast(d);
                if of.is_some() { a.tys[of].span.to(a.tys[ty].span) } else { a.tys[ty].span }
            }
            _ => def_span(self, d),
        }
    }

    fn index_members(&mut self, diags: &mut Vec<Owned>) {
        let mut inherent = std::mem::take(&mut self.inherent);
        let mut told_apart: FxHashMap<(u64, Symbol, Option<u64>), Vec<(DefId, DefId)>> = FxHashMap::default();
        for (d, i) in self.p.impls.iter_from(self.old.impls) {
            if i.of != ImplOf::Inherent || i.ty == Ty::ERROR {
                continue;
            }
            let Some(head) = head_key(i.ty) else {
                diags.push((*d, Diag::error("E0233", self.impl_span(*d), "methods cannot be added to every type; implement a trait instead")));
                continue;
            };
            let mut ms: Vec<(Symbol, DefId)> = i.methods.iter().map(|(s, m)| (*s, *m)).collect();
            ms.sort_by_key(|m| m.1);
            for (s, m) in ms {
                let list = inherent.entry((head, s)).or_default();
                let inner = inner_key(i.ty);
                let known = match inner {
                    Some(_) => {
                        let like = |k| told_apart.get(&(head, s, k)).into_iter().flatten();
                        list.iter().take_while(|o| self.is_old(o.0)).chain(like(inner)).chain(like(None)).filter(|o| self.overlaps(o.0, *d)).min_by_key(|o| o.0)
                    }
                    None => list.iter().find(|o| self.overlaps(o.0, *d)),
                };
                if let Some(old) = known {
                    diags.push((*d, Diag::error("E0100", def_span(self, m), format!("`{s}` is already defined for `{}`", self.show(i.ty))).label(def_span(self, old.1), "first defined here")));
                    continue;
                }
                told_apart.entry((head, s, inner)).or_default().push((*d, m));
                list.push((*d, m));
            }
        }
        self.inherent = inherent;
        let mut crowds: [FxHashSet<(u64, Symbol)>; 2] = Default::default();
        crowds[0].extend(told_apart.keys().map(|k| (k.0, k.1)));
        let State { p, old, handler_methods, trait_methods, inherent, crowded, .. } = &mut self.known;
        for (d, i) in p.impls.iter_from(old.impls) {
            if let (ImplOf::Service(..), Some(head)) = (i.of, head_key(i.ty)) {
                i.methods.iter().for_each(|(s, m)| {
                    handler_methods.entry((head, *s)).or_default().push((*d, *m));
                    crowds[1].insert((head, *s));
                });
            }
        }
        for ((map, crowd), into) in [&*inherent, &*handler_methods].into_iter().zip(crowds).zip(crowded) {
            for (head, name) in crowd {
                let list = &map[&(head, name)];
                if list.len() > CROWDED {
                    let before = list.partition_point(|x| (x.0.0 as usize) < old.defs);
                    let had = if before > CROWDED { before } else { 0 };
                    for x in &list[had..] {
                        into.entry((head, name, inner_key(p.impls[&x.0].ty))).or_default().push(*x);
                    }
                }
            }
        }
        for (d, t) in p.traits.iter_from(old.traits) {
            for (s, m) in t.methods.iter().chain(&t.consts) {
                trait_methods.entry(*s).or_default().push((*d, *m));
            }
        }
    }

    fn place_of(&self, d: DefId, starts: &Starts) -> Position {
        let src = &self.src[d];
        let Some(m) = self.scopes.get(src.scope).map(|s| s.module).filter(|_| !self.p.changeable.first.is_none() && d >= self.p.changeable.first) else { return (0, false, 0, d) };
        let a = &self.asts[src.ast as usize];
        let start = self.known.mentions.start_of(src.ast, src.item).unwrap_or_else(|| starts.of(src.ast, a, src.item, self.sm));
        (a.file.0.0 + 1, self.module_scope.get(&m) != Some(&src.scope) && self.proof_scopes.get(&m) != Some(&src.scope), self.sm.settled(start), d)
    }
    fn put_in_order(&mut self) {
        let starts = Starts::default();
        let first = self.p.changeable.first;
        let (mut inherent, mut handlers, mut crowded, mut of_traits) = (std::mem::take(&mut self.inherent), std::mem::take(&mut self.handler_methods), std::mem::take(&mut self.crowded), std::mem::take(&mut self.trait_methods));
        let lists = inherent.values_mut().chain(handlers.values_mut()).chain(crowded.iter_mut().flat_map(|c| c.values_mut())).chain(of_traits.values_mut());
        lists.filter(|l| l.len() > 1 && l.iter().any(|x| x.0 >= first)).for_each(|l| l.sort_by_cached_key(|x| self.place_of(x.0, &starts)));
        (self.inherent, self.handler_methods, self.crowded, self.trait_methods) = (inherent, handlers, crowded, of_traits);
        let p = &mut self.known.p;
        let (mut traits, mut services, mut index) = (std::mem::take(&mut p.impls_of_trait), std::mem::take(&mut p.impls_of_service), std::mem::take(&mut p.impl_index));
        let lists = traits.values_mut().chain(services.values_mut()).chain(index.values_mut());
        lists.filter(|l| l.len() > 1 && l.iter().any(|x| *x >= first)).for_each(|l| l.sort_by_cached_key(|x| self.place_of(*x, &starts)));
        let p = &mut self.known.p;
        (p.impls_of_trait, p.impls_of_service, p.impl_index) = (traits, services, index);
    }

    fn inherit_clauses(&mut self) {
        let silent = |s: &FnSig, c: &Origin| !c.is_asked() && Origin::of(&s.from, c.into).is_none();
        let mut more = vec![];
        for (d, i) in self.p.impls.iter_from(self.old.impls).filter(|(_, i)| i.of != ImplOf::Inherent) {
            for m in i.methods.values() {
                debug_assert_eq!(self.p.defs[*m].parent, *d);
                let Some((want, is_service)) = crate::from::declared(&self.p, *m).filter(|w| self.p.fns.get(&w.0).is_some_and(|s| !s.from.is_empty())) else { continue };
                let stated = self.p.fns[&want].from.iter().map(|c| if is_service { crate::from::of_handler(c) } else { *c });
                more.extend(stated.filter(|c| self.p.fns.get(m).is_some_and(|s| silent(s, c))).map(|c| (*m, c)));
            }
        }
        for (m, c) in more {
            let s = self.p.fns.get_mut(&m).unwrap();
            let mut all = s.from.to_vec();
            all.push(c);
            all.sort_unstable();
            s.from = all.into();
        }
    }
    fn settle_projections(&mut self, found: &mut Vec<Owned>) {
        let mut open = vec![];
        for (d, a) in self.p.adts.iter_from(self.old.adts) {
            for (v, x) in a.variants.iter().enumerate() {
                for (i, f) in x.fields.iter().enumerate().filter(|(_, f)| f.ty.has(flags::ASSOC)) {
                    let ty = crate::resolve::normalize_in(&self.p, &a.generics.bounds, f.ty);
                    if let Some(diag) = self.missing_projection(ty, f.span) {
                        found.push((*d, diag));
                        open.push((*d, v, i, Ty::ERROR));
                    } else if ty != f.ty {
                        open.push((*d, v, i, ty));
                    }
                }
            }
        }
        for (d, v, i, ty) in open {
            self.p.adts.get_mut(&d).unwrap().variants[v].fields[i].ty = ty;
        }
    }
    pub fn missing_projection(&self, t: Ty, span: Span) -> Option<Diag> {
        let mut missing = None;
        t.any(&mut |x| {
            if let TyKind::Assoc { of, name, .. } = x.kind()
                && !of.has(flags::PARAM | flags::ASSOC | flags::INFER)
            {
                missing = Some((of, name));
            }
            missing.is_some()
        });
        missing.map(|(of, name)| self.no_projection(of, ast::Ident { sym: name, span }))
    }

    fn settle_views(&mut self) {
        let settle = |p: &Program, env: &[Bound], t: Ty| crate::resolve::normalize_in(p, env, t);
        let is = self.lang.is;
        let fns = self.p.fns.entries_from(self.old.fns);
        let shows_views = |(_, s): &(DefId, FnSig)| s.generics.bounds.iter().any(|b| b.trait_.def == is) || s.ret.has(flags::VIEW) || s.params.iter().any(|q| q.ty.has(flags::VIEW)) || s.generator.is_some_and(|t| t.has(flags::VIEW));
        let grain = 512;
        let viewed = par_map(fns.len().div_ceil(grain), 1, |i| fns[i * grain..fns.len().min((i + 1) * grain)].iter().filter(|f| shows_views(f)).map(|f| f.0).collect::<Vec<_>>()).concat();
        for d in viewed {
            let s = &self.p.fns[&d];
            let env = &s.generics.bounds;
            let ret = settle(&self.p, env, s.ret);
            let generator = s.generator.map(|t| settle(&self.p, env, t));
            let params: Vec<Ty> = s.params.iter().map(|q| settle(&self.p, env, q.ty)).collect();
            let item = self.p.opaque.get(&d).map(|o| settle(&self.p, env, o.item));
            let items = self.p.opaque.get(&d).zip(item).filter(|(o, t)| o.item != *t).map(|(o, _)| Ty::adt(self.lang.iter, &[o.item]));
            let s = self.p.fns.get_mut(&d).unwrap();
            if let Some(items) = items {
                s.written = items;
            }
            if ret != s.ret && !s.ret.has(flags::ASSOC) {
                s.written = s.ret;
            }
            s.ret = ret;
            s.generator = generator;
            s.params.iter_mut().zip(params).for_each(|(q, t)| q.ty = t);
            if let (Some(o), Some(t)) = (self.p.opaque.get_mut(&d), item) {
                o.item = t;
            }
        }
    }

    fn validate(&mut self, found: &mut Vec<Owned>, again: bool) {
        found.extend(self.judge(self.p.impls.entries_from(self.old.impls), |(d, i), diags| match i.of {
            ImplOf::Trait(t) => self.check_conformance(*d, i, t.def, t.args, &self.p.traits[&t.def].methods, diags),
            ImplOf::Service(s, args) => self.check_conformance(*d, i, s, args, &self.p.services[&s].methods, diags),
            ImplOf::Inherent => self.check_ends_of_copies(*d, i, diags),
        }));
        let mut diags = vec![];
        self.check_super_cycles(&mut diags, again);
        found.extend(diags.into_iter().map(|x| (DefId::NONE, x)));
        self.check_bounds(found);
        self.check_lasting(found);
        self.check_c_types(&mut |d, diags| found.extend(diags.drain(..).map(|x| (d, x))));
        self.check_recursion(found, again);
    }
    fn check_ends_of_copies(&self, d: DefId, i: &Impl, diags: &mut Vec<Diag>) {
        let Some((of, _)) = i.ty.as_adt().filter(|(of, _)| self.trusts(d) && self.trusts(*of)) else { return };
        let ends = |m: &DefId| self.p.fns.get(m).is_some_and(|s| s.has_self && s.params[0].mode == Mode::Move && s.ret == Ty::UNIT && s.generator.is_none());
        let is_declared = || self.p.lang.items.get(&sym::COPY).is_some_and(|c| self.p.impl_index.contains_key(&(*c, head_key(i.ty).unwrap())));
        if !i.methods.values().any(ends) || !crate::resolve::is_copy_in(&self.p, &i.generics.bounds, i.ty) || is_declared() {
            return;
        }
        let name = self.name(of);
        for (s, m) in sorted(&i.methods).into_iter().filter(|(_, m)| ends(m)) {
            let found = Diag::error("E0255", def_span(self, m), format!("`{s}` ends a `{name}`, but a `{name}` can be copied, and the copies live on"));
            diags.push(found.label(self.p.defs[of].span, format!("write `linear` before `{name}`: then there is one owner, and it ends once")).note(format!("where nothing ends, take a plain `self`; if copies are meant, say so with `impl Copy for {name} {{}}`")));
        }
    }
    fn judge<T: Sync>(&self, all: &[(DefId, T)], judge: impl Fn(&(DefId, T), &mut Vec<Diag>) + Sync) -> Vec<Owned> {
        let grain = 128;
        let parts = par_map(all.len().div_ceil(grain), 1, |i| {
            let (mut out, mut diags) = (vec![], vec![]);
            for x in &all[i * grain..all.len().min((i + 1) * grain)] {
                judge(x, &mut diags);
                out.extend(diags.drain(..).map(|d| (x.0, d)));
            }
            out
        });
        parts.into_iter().flatten().collect()
    }

    fn check_lasting(&self, found: &mut Vec<Owned>) {
        found.extend(self.judge(self.p.adts.entries_from(self.old.adts), |(_, x), diags| {
            for f in x.variants.iter().flat_map(|v| &v.fields).filter(|f| f.lasting && !f.ty.has(flags::ERROR)) {
                if let Some(why) = crate::owned::never_written(&self.p, &x.generics.bounds, f.ty) {
                    let d = Diag::error("E0254", f.span, format!("a field of type `{}` cannot say `from ()`", self.show(f.ty)));
                    diags.push(d.note(why).note("`from ()` after the type of a field says that it holds only texts and lists that are written in the program: a `str`, a `[T]` of an `Owned` type, or one of them in an `Option`"));
                }
            }
        }));
    }
    fn check_bounds(&self, found: &mut Vec<Owned>) {
        if self.p.adts.iter().all(|(_, a)| a.generics.bounds.is_empty()) {
            return;
        }
        found.extend(self.judge(self.p.adts.entries_from(self.old.adts), |(d, x), diags| {
            for f in x.variants.iter().flat_map(|v| &v.fields) {
                self.bounds_hold(f.ty, (*d, &x.generics), f.span, diags);
            }
        }));
        found.extend(self.judge(self.p.impls.entries_from(self.old.impls), |(d, i), diags| self.bounds_hold(i.ty, (*d, &i.generics), self.impl_span(*d), diags)));
        found.extend(self.judge(self.p.fns.entries_from(self.old.fns), |(d, s), diags| {
            if self.src[*d].thunk.is_none() {
                self.check_signature_bounds(*d, s, diags);
            }
        }));
        found.extend(self.judge(self.p.consts.entries_from(self.old.consts), |(d, t), diags| self.bounds_hold(*t, (*d, self.container(*d).0.unwrap_or(&EMPTY)), def_span(self, *d), diags)));
    }
    pub fn check_signature_bounds(&self, d: DefId, s: &FnSig, diags: &mut Vec<Diag>) {
        for (i, q) in s.params.iter().enumerate().filter(|(i, q)| Origin::asks(&s.from, *i) && !q.ty.has(flags::ERROR)) {
            if let Some(why) = crate::owned::never_written(&self.p, &s.generics.bounds, q.ty) {
                diags.push(crate::owned::cannot_ask(&self.p, param_span(self, d, i), q.ty, why));
            }
        }
        let bounds = s.generics.params.iter().filter_map(|g| if let GenericKind::Implicit(t) = g.kind { Some(t) } else { None });
        bounds.for_each(|t| self.origins_hold(t, &s.generics.bounds, def_span(self, d), diags));
        let known = self.container(d).1;
        for t in s.params.iter().map(|p| p.ty).chain([s.ret]).filter(|t| Some(*t) != known) {
            self.bounds_hold(t, (d, &s.generics), def_span(self, d), diags);
        }
    }
    fn origins_hold(&self, t: Ty, env: &[Bound], span: Span, diags: &mut Vec<Diag>) {
        if let Some((x, why)) = crate::owned::asks_in_vain(&self.p, env, t) {
            diags.push(crate::owned::cannot_ask(&self.p, span, x, why));
        }
    }
    fn bounds_hold(&self, t: Ty, (owner, generics): (DefId, &Generics), span: Span, diags: &mut Vec<Diag>) {
        let env = &generics.bounds;
        let first = diags.len();
        let mut asked = None;
        t.any(&mut |x| {
            let TyKind::Adt(d, args) = x.kind() else {
                asked = asked.take().or_else(|| crate::owned::itself_asks_in_vain(&self.p, env, x));
                return false;
            };
            let bounds = self.p.adts.get(&d).map_or(&[][..], |a| &a.generics.bounds);
            for b in bounds {
                let ty = crate::resolve::normalize_in(&self.p, env, b.ty.subst(args));
                let want = TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) };
                if !ty.has(flags::ERROR) && !crate::resolve::holds(&self.p, env, ty, want) {
                    let d = Diag::error("E0240", span, format!("`{}` needs `{}: {}`", self.show(x), self.show(ty), self.name(want.def)));
                    let stopped = crate::resolve::why_stopped(&self.p, env, ty, want);
                    diags.push(if let Some(why) = stopped {
                        d.note(why)
                    } else if let TyKind::Param(_, n) = ty.kind() {
                        let d = d.note(format!("add the bound `{n}: {}`", self.name(want.def)));
                        if want.args.is_empty() { self.with_trait_named(crate::owned::with_bound(&self.p, owner, generics, ty, self.name(want.def).as_str(), d), self.src[owner].scope, want.def) } else { d }
                    } else {
                        crate::owned::explain(&self.p, env, ty, want.def, d)
                    });
                }
            }
            false
        });
        if let Some((x, why)) = asked {
            diags.insert(first, crate::owned::cannot_ask(&self.p, span, x, why));
        }
    }

    fn check_conformance(&self, d: DefId, i: &Impl, target: DefId, args: Tys, wanted: &[(Symbol, DefId)], diags: &mut Vec<Diag>) {
        let is_service = matches!(i.of, ImplOf::Service(..));
        let what = self.name(target);
        let mut missing = vec![];
        for (name, m) in wanted {
            match i.methods.get(name) {
                Some(have) => self.check_signature(i, args, *m, *have, is_service, diags),
                None if !self.p.fns[m].has_body => missing.push(format!("`{name}`")),
                None => {}
            }
        }
        let consts = self.p.traits.get(&target).map_or(&[][..], |t| &t.consts);
        for (name, c) in consts {
            match i.methods.get(name) {
                Some(have) => self.check_constant(i, args, *c, *have, diags),
                None if !self.has_value(*c) => missing.push(format!("`const {name}`")),
                None => {}
            }
        }
        if let Some(t) = self.p.traits.get(&target) {
            missing.extend(t.assoc.iter().filter(|a| !i.assoc.iter().any(|b| b.0 == **a)).map(|a| format!("`type {a}`")));
            for s in &t.supers {
                let mut full = vec![i.ty];
                full.extend_from_slice(args);
                let args: Vec<Ty> = s.args.iter().map(|x| crate::resolve::normalize_in(&self.p, &i.generics.bounds, x.subst(&full))).collect();
                let s = TraitRef { def: s.def, args: intern_tys(&args) };
                if self.p.lang.items.get(&sym::PLAIN) != Some(&target) && !crate::resolve::holds(&self.p, &i.generics.bounds, i.ty, s) {
                    let diag = Diag::error("E0235", self.impl_span(d), format!("`{what}` requires `{}`, which `{}` does not implement", self.name(s.def), self.show(i.ty)));
                    let (at, needed) = (self.impl_span(d), self.name(s.def));
                    let by_derive = at.is_made() && self.sm.fragment_of(at.lo).is_some_and(|f| f.by.as_str().starts_with("@derive("));
                    if by_derive && matches!(needed.as_str(), "Eq" | "Ord" | "Clone") {
                        let place = Span::new(self.sm.called(at).lo, self.sm.called(at).lo);
                        diags.push(diag.note(format!("write `@derive({needed}, {what})`")).replace(place, format!("{needed}, ")));
                        continue;
                    }
                    diags.push(crate::owned::explain(&self.p, &i.generics.bounds, i.ty, s.def, diag));
                }
            }
        }
        if let Some(t) = self.p.traits.get(&target) {
            let mut full = vec![i.ty];
            full.extend_from_slice(args);
            for (name, b) in &t.promises {
                let Some((_, given)) = i.assoc.iter().find(|a| a.0 == *name) else { continue };
                let env = &i.generics.bounds;
                let given = crate::resolve::normalize_in(&self.p, env, *given);
                let b = TraitRef { def: b.def, args: intern_tys(&b.args.iter().map(|x| crate::resolve::normalize_in(&self.p, env, x.subst(&full))).collect::<Vec<_>>()) };
                if !crate::resolve::holds(&self.p, env, given, b) {
                    let shown = crate::print::trait_ref(&self.p, b);
                    let d = Diag::error("E0235", self.assoc_span(d, *name), format!("`{what}` asks `type {name}: {shown}`, which `{}` does not implement", self.show(given)));
                    let d = d.label(def_span(self, target), "declared here");
                    diags.push(crate::owned::explain(&self.p, env, given, b.def, d));
                }
            }
        }
        if let Some(t) = self.p.traits.get(&target)
            && missing.is_empty()
        {
            let mut full = vec![i.ty];
            full.extend_from_slice(args);
            for b in &t.equal {
                let env = &i.generics.bounds;
                let [given, want] = [b.ty, b.trait_.args[0]].map(|t| crate::resolve::normalize_in(&self.p, env, t.subst(&full)));
                if given != want && !given.has(flags::ERROR) && !want.has(flags::ERROR) {
                    let name = self.p.ty_str(b.ty);
                    let d = Diag::error("E0235", self.impl_span(d), format!("`{what}` asks that `{name}` is `{}`, for `{}` it is `{}`", self.show(want), self.show(i.ty), self.show(given)));
                    diags.push(d.label(def_span(self, target), "declared here"));
                }
            }
        }
        if !missing.is_empty() {
            let kind = if is_service { "service" } else { "trait" };
            diags.push(Diag::error("E0236", self.impl_span(d), format!("this impl of {kind} `{what}` is missing {}", missing.join(", "))).label(def_span(self, target), "declared here"));
        }
        if let ItemKind::Impl { items, .. } = self.item(d).kind {
            let a = self.ast(d);
            let known = self.assoc_names(target);
            for m in a.item_lists[items].iter().map(|i| &a.items[*i]).filter(|m| matches!(m.kind, ItemKind::TypeAlias { .. }) && !known.contains(&m.name.sym)) {
                let mut c = Closest::new(m.name.sym.as_str());
                known.iter().for_each(|n| c.offer(*n));
                diags.push(did_you_mean(Diag::error("E0237", m.name.span, format!("`{what}` has no type `{}`", m.name.sym)), c.get()));
            }
        }
        for (name, m) in sorted(&i.methods) {
            if let Some(w) = wanted.iter().find(|w| w.0 == name && !self.may_use(w.1, d)) {
                diags.push(self.internal(w.1, dream_ast::Ident { sym: name, span: def_span(self, m) }));
            } else if consts.iter().any(|c| c.0 == name) {
            } else if self.p.defs[m].kind == DefKind::Const && consts.is_empty() {
                diags.push(Diag::error("E0225", def_span(self, m), format!("`{what}` declares no constants")).note(format!("move `{name}` into an `impl {} {{ .. }}` of its own", self.show(i.ty))));
            } else if !wanted.iter().any(|w| w.0 == name) {
                let mut c = Closest::new(name.as_str());
                let (all, kind) = if self.p.defs[m].kind == DefKind::Const { (consts, "constant") } else { (wanted, "method") };
                all.iter().for_each(|w| c.offer(w.0));
                diags.push(did_you_mean(Diag::error("E0237", def_span(self, m), format!("`{what}` has no {kind} `{name}`")), c.get()));
            }
        }
    }

    fn assoc_span(&self, d: DefId, name: Symbol) -> Span {
        let a = self.ast(d);
        let ItemKind::Impl { items, .. } = self.item(d).kind else { return self.impl_span(d) };
        let given = a.item_lists[items].iter().map(|i| &a.items[*i]).find(|m| m.name.sym == name);
        match given.map(|m| m.kind) {
            Some(ItemKind::TypeAlias { ty, .. }) if ty.is_some() => a.tys[ty].span,
            _ => self.impl_span(d),
        }
    }
    fn has_value(&self, c: DefId) -> bool {
        matches!(self.item(c).kind, ItemKind::Const { value, .. } if value.is_some())
    }
    fn check_constant(&self, i: &Impl, args: Tys, want: DefId, have: DefId, diags: &mut Vec<Diag>) {
        let name = self.name(have);
        let fail = |diags: &mut Vec<Diag>, msg: String| diags.push(Diag::error("E0238", def_span(self, have), msg).label(def_span(self, want), "declared here"));
        let Some(h) = self.p.consts.get(&have) else { return fail(diags, format!("`{name}` is declared as a constant")) };
        let full: Vec<Ty> = [i.ty].into_iter().chain(args.iter().copied()).collect();
        let [w, h] = [self.p.consts[&want].subst(&full), *h].map(|t| crate::resolve::normalize_in(&self.p, &i.generics.bounds, t));
        if w != h && !w.has(flags::ERROR) && !h.has(flags::ERROR) {
            fail(diags, format!("`{name}` is declared as `{}`, this one is `{}`", self.show(w), self.show(h)));
        }
    }
    fn check_signature(&self, i: &Impl, args: Tys, want: DefId, have: DefId, is_service: bool, diags: &mut Vec<Diag>) {
        let span = def_span(self, have);
        let Some(h) = self.p.fns.get(&have) else {
            let d = Diag::error("E0238", span, format!("`{}` is declared as a function", self.name(have)));
            return diags.push(d.label(def_span(self, want), "declared here"));
        };
        let w = &self.p.fns[&want];
        let (wn, hn) = (w.generics.parent_count as usize, h.generics.parent_count as usize);
        let fail = |diags: &mut Vec<Diag>, msg: String| diags.push(Diag::error("E0238", span, msg).label(def_span(self, want), "declared here"));
        let name = self.name(have);
        if (h.flavor == FnFlavor::Ghost) != (w.flavor == FnFlavor::Ghost) {
            return fail(diags, format!("only one of `{name}` and its declaration is a ghost function"));
        }
        if !w.has_contracts
            && let ItemKind::Fn(f) = self.item(have).kind
            && let [first, ..] = self.ast(have).expr_lists[f.requires]
        {
            let asks = self.ast(have).exprs[first].span;
            diags.push(Diag::error("E0701", asks, format!("this `requires` asks for more than `{}` promises its callers", self.p.path(want))).label(def_span(self, want), "declared here"));
        }
        if w.generics.params.len() - wn != h.generics.params.len() - hn {
            return fail(diags, format!("`{name}` does not have the same generic parameters as its declaration"));
        }
        let mut map: Vec<Ty> = if is_service { args.to_vec() } else { std::iter::once(i.ty).chain(args.iter().copied()).collect() };
        map.extend(h.generics.params[hn..].iter().enumerate().map(|(k, p)| Ty::param((hn + k) as u32, p.name)));
        let env = &h.generics.bounds;
        let sub = |t: Ty| erase_names(crate::resolve::normalize_in(&self.p, env, t.subst(&map)));
        let norm = |t: Ty| erase_names(crate::resolve::normalize_in(&self.p, env, t));
        let mut hp = &h.params[..];
        if is_service {
            if !h.has_self {
                return fail(diags, format!("handler method `{name}` must take `self` first"));
            }
            hp = &hp[1..];
        } else if h.has_self != w.has_self {
            return fail(diags, format!("`{name}` {} take `self`", if w.has_self { "must" } else { "must not" }));
        }
        if hp.len() != w.params.len() {
            return fail(diags, format!("`{name}` takes {} parameters, its declaration has {}", hp.len(), w.params.len()));
        }
        for (x, y) in hp.iter().zip(&w.params) {
            if x.name != y.name && w.params.iter().any(|p| p.name == x.name && p.name != sym::UNDERSCORE) {
                return fail(diags, format!("`{}` is the name of another parameter in the declaration of `{name}`: arguments given by name would mean different parameters", x.name));
            }
            if x.default.is_some() {
                return fail(diags, format!("the default of `{}` belongs to the declaration of `{name}`", x.name));
            }
            if x.ty.has(flags::ERROR) || y.ty.has(flags::ERROR) {
                continue;
            }
            if x.mode != y.mode {
                fail(diags, format!("parameter `{}` of `{name}` must be {}", x.name, mode_words(y.mode)));
                let src = &self.src[have];
                let ast = &self.asts[src.ast as usize];
                if let dream_ast::ItemKind::Fn(f) = ast.items[src.item].kind
                    && x.mode == Mode::Read
                    && let Some(p) = ast.params[f.params].iter().find(|p| p.name.sym == x.name)
                {
                    let d = diags.pop().unwrap();
                    diags.push(d.insert_before(p.name.span, if y.mode == Mode::Mut { "mut " } else { "move " }));
                }
                return;
            }
            if norm(x.ty) != sub(y.ty) {
                return fail(diags, format!("parameter `{}` of `{name}` must have type `{}`, found `{}`", x.name, self.show(sub(y.ty)), self.show(x.ty)));
            }
        }
        for (x, y) in h.generics.params[hn..].iter().zip(&w.generics.params[wn..]) {
            match (x.kind, y.kind) {
                (GenericKind::Implicit(x), GenericKind::Implicit(y)) if norm(x) != sub(y) => return fail(diags, format!("a callback of `{name}` must have type `{}`, found `{}`", self.show(sub(y)), self.show(x))),
                (GenericKind::Const(x), GenericKind::Const(y)) if x == y => {}
                (GenericKind::Const(_), _) | (_, GenericKind::Const(_)) | (GenericKind::Implicit(_), GenericKind::Type | GenericKind::Errors) | (GenericKind::Type | GenericKind::Errors, GenericKind::Implicit(_)) => {
                    return fail(diags, format!("`{name}` does not have the same generic parameters as its declaration"));
                }
                _ => {}
            }
        }
        match (h.ret.kind(), w.ret.kind()) {
            (TyKind::Opaque(x, _), TyKind::Opaque(y, _)) => {
                let (x, y) = (self.p.opaque[&x].item, self.p.opaque[&y].item);
                if norm(x) != sub(y) {
                    return fail(diags, format!("`{name}` must yield `{}`, not `{}`", self.show(sub(y)), self.show(x)));
                }
            }
            _ if h.ret.has(flags::ERROR) || w.ret.has(flags::ERROR) => {}
            _ if norm(h.ret) != sub(w.ret) => return fail(diags, format!("`{name}` must return `{}`, found `{}`", self.show(sub(w.ret)), self.show(h.ret))),
            _ => {}
        }
        let stated: Vec<Origin> = w.from.iter().map(|c| if is_service { crate::from::of_handler(c) } else { *c }).collect();
        if let Some(c) = h.from.iter().find(|c| c.is_asked() && !stated.contains(c)) {
            let p = &h.params[c.into as usize].name;
            fail(diags, format!("`{p}` of `{name}` says `from ()`, which its declaration does not"));
            let d = diags.pop().unwrap();
            return diags.push(d.note(if self.p.is_std(want) {
                format!("callers know only the declaration, which belongs to `std`, and may give any text: leave the `from ()` out and keep a copy of `{p}` (`String` with `.to_string()`, `Vec` with `.to_vec()`)")
            } else {
                format!("callers know only the declaration and may give any text: write `from ()` there too, or leave it out here and keep a copy of `{p}` (`String` with `.to_string()`, `Vec` with `.to_vec()`)")
            }));
        }
        for c in &h.from {
            let known = Origin::of(&stated, c.into);
            let names = |set: u32| h.params.iter().take(Origin::MOST).enumerate().filter(|(i, _)| set >> i & 1 != 0).map(|(_, p)| format!("`{}`", p.name)).chain((set & Origin::ALLOC != 0).then(|| "`Alloc`".into())).collect::<Vec<_>>().join(" and ");
            let more = c.from & !known.unwrap_or(if c.is_given_back() { !0 } else { 0 });
            if more != 0 {
                let what = h.params.get(c.into as usize).map_or(if c.into == Origin::ERROR { "the error" } else { "the result" }.into(), |p| format!("`{}`", p.name));
                let of_self = c.into == 0 && h.has_self;
                let note = if is_service && of_self && more & Origin::ALLOC != 0 {
                    format!("a handler lives longer than the calls of its methods, so it keeps memory of its own `Alloc`: write `needs Alloc` only here and not at `{name}` of the service, then `from` is not needed")
                } else if is_service && of_self {
                    format!("a handler keeps only what is moved into it: `move` before {} in the service and here, then `from` is not needed; or keep an owned copy", names(more))
                } else if self.p.is_std(want) {
                    format!("the declaration belongs to `std` and cannot say more: leave `from` out, {what} then holds only owned copies (`.to_string()`, `.clone()`)")
                } else {
                    "callers know only the declaration: write `from` there too, or use an owned copy (`.to_string()`, `.clone()`)".into()
                };
                fail(diags, format!("{what} of `{name}` may hold views of {}, which its declaration does not say", names(more)));
                let d = diags.pop().unwrap();
                return diags.push(d.note(note));
            }
        }
        let same_args = |x: TraitRef, b: TraitRef| x.def == b.def && x.args.iter().zip(b.args).all(|(x, b)| sub(*x) == norm(*b));
        for b in &h.generics.bounds[..] {
            let known = i.generics.bounds.contains(b) || w.generics.bounds.iter().any(|x| sub(x.ty) == norm(b.ty) && same_args(x.trait_, b.trait_));
            if !known {
                return fail(diags, format!("`{name}` requires `{}: {}`, which its declaration does not", self.show(b.ty), self.name(b.trait_.def)));
            }
        }
        for e in &h.fails {
            if !w.fails.iter().any(|x| sub(*x) == norm(*e)) {
                return fail(diags, format!("`{name}` may fail with `{}`, which its declaration does not list", self.show(*e)));
            }
        }
        let is_root = || matches!(self.p.impls[&self.p.defs[have].parent].of, ImplOf::Service(s, _) if self.p.services[&s].root_handler == Some(self.p.defs[have].parent));
        for s in &h.shared {
            let is_asked = w.needs.iter().any(|x| sub(*x) == norm(*s));
            if !w.shared.iter().any(|x| sub(*x) == norm(*s)) && (is_asked || !is_service || is_root()) {
                return fail(diags, format!("`{name}` needs a shared `{}`, which its declaration does not ask for", self.show(*s)));
            }
        }
        let releases = self.p.lang.get("Release") == Some(self.p.defs[want].parent);
        if !is_service && !releases && !crate::resolve::is_operator(&self.p, self.p.defs[want].parent) {
            for s in &h.needs {
                if !w.needs.iter().any(|x| sub(*x) == norm(*s)) {
                    return fail(diags, format!("`{name}` needs `{}`, which its declaration does not list", self.show(*s)));
                }
            }
        }
    }
}

fn sorted(m: &FxHashMap<Symbol, DefId>) -> Vec<(Symbol, DefId)> {
    let mut v: Vec<_> = m.iter().map(|(s, d)| (*s, *d)).collect();
    v.sort_by_key(|x| x.1);
    v
}
fn find_twice(names: impl Iterator<Item = Ident> + Clone, mut found: impl FnMut(usize, Ident, Span)) {
    const FEW: usize = 32;
    let mut seen: FxHashMap<Symbol, (usize, Span)> = FxHashMap::default();
    for (i, now) in names.clone().enumerate().filter(|(_, n)| n.sym != sym::EMPTY) {
        let first = if i < FEW {
            names.clone().take(i).find(|n| n.sym == now.sym).map(|n| n.span)
        } else {
            if seen.is_empty() {
                names.clone().take(FEW).enumerate().for_each(|(k, n)| _ = seen.entry(n.sym).or_insert((k, n.span)));
            }
            let first = *seen.entry(now.sym).or_insert((i, now.span));
            (first.0 != i).then_some(first.1)
        };
        if let Some(first) = first {
            found(i, now, first);
        }
    }
}
fn declared_twice(what: &str, now: Ident, first: Span) -> Diag {
    Diag::error("E0100", now.span, format!("{what} `{}` is declared twice", now.sym)).label(first, "first declared here")
}
fn params_twice(params: &[ast::Param], diags: &mut Vec<Diag>) {
    find_twice(params.iter().map(|p| p.name).filter(|n| n.sym != sym::UNDERSCORE), |_, now, first| diags.push(declared_twice("parameter", now, first)));
}
const IMPL: &str = "impl";
fn items_twice(a: &Ast, items: &[ItemId], place: &str, diags: &mut Vec<Diag>) {
    let named = |is_type: bool| {
        let is_wanted = move |k: &ItemKind| match k {
            ItemKind::TypeAlias { .. } => is_type,
            ItemKind::Fn(_) | ItemKind::Const { .. } => !is_type,
            _ => false,
        };
        items.iter().map(|i| &a.items[*i]).filter(move |m| is_wanted(&m.kind)).map(|m| m.name)
    };
    for is_type in [false, true] {
        find_twice(named(is_type), |_, now, first| {
            let made = if place == IMPL { "defined" } else { "declared" };
            diags.push(Diag::error("E0100", now.span, format!("`{}` is {made} twice in this {place}", now.sym)).label(first, format!("first {made} here")));
        });
    }
}
fn names_self(a: &Ast, t: ast::TyId) -> bool {
    names_one_of(a, t, &[sym::SELF_TYPE])
}
fn names_one_of(a: &Ast, t: ast::TyId, names: &[Symbol]) -> bool {
    match a.tys[t].kind {
        A::Path(p) => a.segs[p.segs].iter().any(|s| names.contains(&s.name.sym) || a.generic_args[s.args].iter().any(|g| matches!(g, ast::GenericArg::Ty(t) if names_one_of(a, *t, names)))),
        A::Option(t) | A::Array(t, _) => names_one_of(a, t, names),
        A::Tuple(ts) => a.ty_lists[ts].iter().any(|t| names_one_of(a, *t, names)),
        _ => false,
    }
}
fn erase_names(t: Ty) -> Ty {
    if !t.has(flags::PARAM) {
        return t;
    }
    match t.kind() {
        TyKind::Param(i, _) => Ty::param(i, sym::EMPTY),
        _ => t.map(&mut erase_names),
    }
}
fn written(a: &Ast, name: Span, bounds: List<ast::TyId>) -> Written {
    Written(a.ty_lists[bounds].last().map_or(name, |b| name.to(a.tys[*b].span)))
}
pub fn mode_words(m: Mode) -> &'static str {
    match m {
        Mode::Read => "a plain (read-only) parameter",
        Mode::Mut => "a `mut` parameter",
        Mode::Move => "a `move` parameter",
    }
}

pub static EMPTY: Generics = Generics { params: Seldom::NOTHING, parent_count: 0, bounds: Seldom::NOTHING };

pub fn plain_sig() -> FnSig {
    FnSig {
        generics: Generics::default(),
        flavor: FnFlavor::Normal,
        params: Box::default(),
        has_self: false,
        ret: Ty::UNIT,
        written: Ty::UNIT,
        generator: None,
        needs: Box::default(),
        shared: Seldom::NOTHING,
        fails: Seldom::NOTHING,
        from: Seldom::NOTHING,
        silent: Seldom::NOTHING,
        inline: InlineHint::Auto,
        cold: false,
        folded: false,
        newer: false,
        align_log2: 0,
        scalar: false,
        callbacks: Callbacks::IN_TURN,
        keeps: false,
        empties: false,
        gives_back: false,
        in_turns: false,
        never_loses: 0,
        intrinsic: None,
        has_body: true,
        has_contracts: false,
        checked: false,
        only_with: Seldom::NOTHING,
        c: None,
        place: None,
    }
}
