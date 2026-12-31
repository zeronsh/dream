use super::*;
use crate::resolve;
use dream_base::FxHashMap;

const MOST_AT_ONCE: usize = 10_000;

pub enum Sel {
    Impl(DefId, Vec<Ty>),
    Env,
    Builtin,
    Unknown,
    None,
}

fn shortened(name: String) -> String {
    const LONGEST: usize = 200;
    if name.chars().count() <= LONGEST { name } else { name.chars().take(LONGEST).chain("..".chars()).collect() }
}

impl<'a> Fcx<'a> {
    pub fn zonk(&self, t: Ty) -> Ty {
        self.s.infer.zonk(t)
    }
    pub fn zonk_tys(&self, ts: Tys) -> Tys {
        if ts.iter().all(|t| !t.has(flags::INFER)) { ts } else { intern_tys(&ts.iter().map(|t| self.zonk(*t)).collect::<Vec<_>>()) }
    }
    pub fn trait_ref(&self, t: TraitRef) -> TraitRef {
        TraitRef { def: t.def, args: self.zonk_tys(t.args) }
    }

    pub fn normalize(&mut self, t: Ty) -> Ty {
        if !t.has(flags::ASSOC) {
            return t;
        }
        let t = self.zonk(t);
        self.normalize_zonked(t)
    }
    fn normalize_zonked(&mut self, t: Ty) -> Ty {
        if !t.has(flags::ASSOC) {
            return t;
        }
        let t = t.map(&mut |x| self.normalize_zonked(x));
        if let TyKind::Assoc { of, trait_, args, name } = t.kind()
            && let TyKind::Any(any) = self.see_through(of).kind()
            && let Some(is) = crate::any::assoc(&self.cx.p, any, trait_, args, name)
        {
            return is;
        }
        if let TyKind::Assoc { of, trait_, args, name } = t.kind()
            && let Sel::Impl(d, iargs) = self.select(of, TraitRef { def: trait_, args })
            && let Some(a) = self.cx.p.impls[&d].assoc.iter().find(|a| a.0 == name)
        {
            let r = a.1.subst(&iargs);
            return self.normalize(r);
        }
        if let Some(is) = resolve::stated(&self.cx.p, &self.generics.bounds, t)
            && is != t
        {
            return self.normalize(is);
        }
        t
    }
    fn settles_as(&mut self, ty: Ty, is: Ty) -> Sel {
        let (ty, is) = (self.normalize(ty), self.normalize(is));
        let open = |t: Ty| t.has(flags::ASSOC) && t.has(flags::INFER);
        if open(ty) || open(is) {
            return Sel::Unknown;
        }
        if self.s.infer.unify(ty, is) { Sel::Builtin } else { Sel::None }
    }

    pub fn lacking(&mut self, ty: Ty, tr: DefId) -> Option<DefId> {
        let ty = self.s.infer.zonk(ty);
        match ty.kind() {
            TyKind::Adt(d, _) if !self.cx.sm.loc(self.cx.p.defs[d].span.lo).is_some_and(|l| l.file.module.starts_with("std.")) => {
                matches!(self.select(ty, TraitRef { def: tr, args: &[] }), Sel::None).then_some(d)
            }
            TyKind::Adt(_, ts) | TyKind::Tuple(ts) => ts.iter().find_map(|t| self.lacking(*t, tr)),
            TyKind::Slice(t) | TyKind::Array(t, _) | TyKind::View(t) | TyKind::MutRef(t) => self.lacking(t, tr),
            _ => None,
        }
    }
    pub fn has_copies(&self, t: Ty) -> bool {
        self.has_copies_in(self.s.infer.zonk(t), 0)
    }
    fn has_copies_in(&self, t: Ty, depth: u32) -> bool {
        let clone = self.cx.lang.clone;
        if resolve::holds(&self.cx.p, &self.generics.bounds, t, TraitRef { def: clone, args: &[] }) || t.has(flags::INFER) || matches!(t.kind(), TyKind::Param(..)) || depth > 4 {
            return true;
        }
        match t.kind() {
            TyKind::Adt(d, args) if !self.cx.in_std(d) => self.cx.p.adts[&d].variants.iter().flat_map(|v| &v.fields).all(|f| self.has_copies_in(f.ty.subst(args), depth + 1)),
            TyKind::Adt(_, ts) if !ts.is_empty() => ts.iter().any(|t| matches!(t.kind(), TyKind::Adt(d, _) if !self.cx.in_std(d))) && ts.iter().all(|t| self.has_copies_in(*t, depth + 1)),
            _ => false,
        }
    }
    pub fn suggest_derive(&mut self, d: Diag, ty: Ty, tr: DefId) -> Diag {
        if let Some(why) = resolve::why_stopped(&self.cx.p, &self.generics.bounds, ty, TraitRef { def: tr, args: &[] }) {
            return d.note(why);
        }
        match self.lacking(ty, tr) {
            Some(a) => {
                let d = d.note(format!("add `@derive({})` to `{}`", self.cx.name(tr), self.cx.name(a)));
                if self.cx.in_std(a) || self.cx.asts.get(self.cx.src[a].ast as usize).is_none_or(|x| x.file() != self.ast.file.0) {
                    return d;
                }
                let ast = self.cx.ast(a);
                let item = self.cx.item(a);
                if let Some(at) = ast.attrs[item.attrs].iter().find(|x| x.name.sym == sym::DERIVE) {
                    return d.insert_after(Span::new(at.span.lo, at.span.hi - 1), format!(", {}", self.cx.name(tr)));
                }
                match ast.tokens.get(item.tokens.start as usize) {
                    Some(t) => d.insert_before(t.span(), format!("@derive({})\n", self.cx.name(tr))),
                    None => d,
                }
            }
            None => d,
        }
    }

    pub fn select(&mut self, ty: Ty, t: TraitRef) -> Sel {
        let ty = self.zonk(ty);
        let t = self.trait_ref(t);
        if ty.has(flags::ERROR) {
            return Sel::Builtin;
        }
        if t.def == self.cx.lang.is && t.def.is_some() {
            return self.settles_as(ty, t.args[0]);
        }
        if t.args.iter().any(|a| a.has(flags::ASSOC)) {
            let args: Vec<Ty> = t.args.iter().map(|a| self.normalize(*a)).collect();
            if args != t.args {
                return self.select(ty, TraitRef { def: t.def, args: intern_tys(&args) });
            }
            if args.iter().any(|a| a.has(flags::ASSOC) && a.has(flags::INFER)) {
                return Sel::Unknown;
            }
        }
        if let TyKind::View(x) = ty.kind() {
            return if t.def == self.cx.lang.copy {
                Sel::Builtin
            } else if resolve::only_reads(&self.cx.p, t.def) {
                self.select(x, t)
            } else if x.has(flags::INFER) && crate::owned::asks(&self.cx.p, t.def) {
                Sel::Unknown
            } else {
                Sel::None
            };
        }
        if matches!(ty.kind(), TyKind::Infer(_)) {
            return Sel::Unknown;
        }
        if let TyKind::Any(any) = ty.kind()
            && let Some(own) = crate::any::args_of(&self.cx.p, any, t.def)
        {
            let same = own.iter().zip(t.args).all(|(a, b)| self.s.infer.unify(*a, *b));
            return if same && crate::any::lacks(&self.cx.p, t.def).is_none() { Sel::Env } else { Sel::None };
        }
        let p = &self.cx.p;
        let open = ty.has(flags::INFER) || t.args.iter().any(|a| a.has(flags::INFER));
        if !open {
            if resolve::in_env(p, &self.generics.bounds, ty, t) {
                return Sel::Env;
            }
            if let Some((d, args)) = resolve::find_impl_in(p, &self.generics.bounds, t.def, ty, t.args, 0) {
                return Sel::Impl(d, args.to_vec());
            }
            let yields = t.def == self.cx.lang.iter && self.iter_item_direct(ty) == Some(t.args[0]);
            return if yields || resolve::builtin(p, &self.generics.bounds, ty, t) { Sel::Builtin } else { Sel::None };
        }
        match self.unify_env(ty, t) {
            Some(true) => return Sel::Env,
            Some(false) => return Sel::Unknown,
            None => {}
        }
        if t.def == self.cx.lang.copy || t.def == self.cx.lang.owned {
            let holds = if t.def == self.cx.lang.copy { resolve::is_copy_in } else { crate::owned::is_owned_in };
            return match self.s.infer.settles(ty, holds) {
                Some(true) => Sel::Builtin,
                Some(false) => Sel::None,
                None => Sel::Unknown,
            };
        }
        let mut found: Vec<(DefId, bool)> = vec![];
        for d in resolve::candidates(p, t.def, ty) {
            let snap = self.s.infer.snapshot();
            let args = self.fresh_args(&p.impls[&d].generics);
            if self.match_impl(d, &args, ty, t) {
                let certain = self.impl_bounds(d, &args);
                if certain != Some(false) {
                    found.push((d, certain == Some(true)));
                }
            }
            self.s.infer.rollback(snap);
        }
        match found[..] {
            [(d, _)] => {
                let args = self.fresh_args(&p.impls[&d].generics);
                self.match_impl(d, &args, ty, t);
                for b in &p.impls[&d].generics.bounds {
                    let ty = b.ty.subst(&args);
                    let trait_ = TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, &args) };
                    self.pending.push(Obligation { ty, trait_, span: self.cause, depth: self.depth + 1 });
                }
                Sel::Impl(d, args)
            }
            [] => {
                if t.def == self.cx.lang.iter
                    && let Some(i) = self.iter_item_direct(ty)
                {
                    self.s.infer.unify(t.args[0], i);
                    return Sel::Builtin;
                }
                Sel::None
            }
            _ => Sel::Unknown,
        }
    }
    fn impl_bounds(&mut self, d: DefId, args: &[Ty]) -> Option<bool> {
        let p = &self.cx.p;
        let mut all = Some(true);
        for b in &p.impls[&d].generics.bounds {
            let ty = self.zonk(b.ty.subst(args));
            let t = self.trait_ref(TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) });
            if ty.has(flags::INFER) || t.args.iter().any(|a| a.has(flags::INFER)) {
                all = None;
            } else if !resolve::holds(p, &self.generics.bounds, ty, t) {
                return Some(false);
            }
        }
        all
    }
    fn match_impl(&mut self, d: DefId, args: &[Ty], ty: Ty, t: TraitRef) -> bool {
        let im = &self.cx.p.impls[&d];
        let of = match im.of {
            ImplOf::Trait(x) => x.args,
            ImplOf::Service(_, a) => a,
            ImplOf::Inherent => return false,
        };
        self.s.infer.unify(im.ty.subst(args), ty) && of.iter().zip(t.args).all(|(a, b)| self.s.infer.unify(a.subst(args), *b))
    }
    pub fn fresh_args(&mut self, g: &Generics) -> Vec<Ty> {
        g.params.iter().map(|_| self.s.infer.fresh(Kind::Any, Span::NONE)).collect()
    }
    fn unify_env(&mut self, ty: Ty, t: TraitRef) -> Option<bool> {
        let g = self.generics;
        let mut found = vec![];
        for b in &g.bounds {
            self.matching_supers(b.ty, b.trait_, ty, t, &mut found);
        }
        for b in resolve::promised(&self.cx.p, ty).collect::<Vec<_>>() {
            self.matching_supers(ty, b, ty, t, &mut found);
        }
        match found[..] {
            [] => None,
            [(have, args)] => Some(self.matches_bound(have, args, ty, t)),
            _ => Some(false),
        }
    }
    fn matches_bound(&mut self, have: Ty, args: Tys, ty: Ty, t: TraitRef) -> bool {
        self.s.infer.unify(have, ty) && args.iter().zip(t.args).all(|(a, b)| self.s.infer.unify(*a, *b))
    }
    fn matching_supers(&mut self, have_ty: Ty, have: TraitRef, ty: Ty, t: TraitRef, found: &mut Vec<(Ty, Tys)>) {
        for have in resolve::with_supers(&self.cx.p, have_ty, have) {
            if have.def == t.def && !found.contains(&(have_ty, have.args)) {
                let snap = self.s.infer.snapshot();
                if self.matches_bound(have_ty, have.args, ty, t) {
                    found.push((have_ty, have.args));
                }
                self.s.infer.rollback(snap);
            }
        }
    }

    pub fn require(&mut self, ty: Ty, trait_: TraitRef, span: Span) {
        let ty = self.zonk(ty);
        self.cause = span;
        self.depth = 0;
        if matches!(ty.kind(), TyKind::Infer(_)) && trait_.def != self.cx.lang.is {
            self.pending.push(Obligation { ty, trait_, span, depth: 0 });
            return;
        }
        match self.select(ty, trait_) {
            Sel::Unknown => self.pending.push(Obligation { ty, trait_, span, depth: 0 }),
            Sel::None if self.owned_instead(ty, trait_) => {}
            Sel::None => self.unsatisfied(ty, trait_, span),
            Sel::Impl(d, _) if resolve::asks_more(&self.cx.p, d).is_some() => self.unsatisfied(ty, trait_, span),
            _ => {}
        }
    }
    pub fn require_same(&mut self, ty: Ty, trait_: TraitRef, span: Span) {
        let named = self.zonk(ty);
        self.cause = span;
        match self.select(named, trait_) {
            Sel::Unknown => self.pending.push(Obligation { ty: named, trait_, span, depth: 0 }),
            Sel::None => self.not_the_same(named, trait_, span),
            _ => {}
        }
    }
    fn not_the_same(&mut self, named: Ty, trait_: TraitRef, span: Span) {
        let [given, want] = [named, trait_.args[0]].map(|t| self.normalize(t));
        if given.has(flags::ERROR) || want.has(flags::ERROR) {
            return;
        }
        let TyKind::Assoc { of, trait_: from, args, name } = named.kind() else {
            let (given, want) = (self.show(given), self.show(want));
            self.diags.push(Diag::error("E0240", span, format!("expected `{}` here, found `{}`", shortened(want), shortened(given))).note("the bound says what the associated type has to be"));
            return;
        };
        if given == named {
            if !of.has(flags::PARAM) && matches!(self.select(of, TraitRef { def: from, args }), Sel::None) {
                return;
            }
            let (of, from, want) = (self.show(of), self.cx.name(from), self.show(want));
            let d = Diag::error("E0240", span, format!("nothing says that `{name}` of `{}` is `{}`", shortened(of.clone()), shortened(want.clone())));
            self.diags.push(d.note(format!("write the bound `{of}: {from}<{name} = {want}>`")));
            return;
        }
        let (of, given, want) = (self.show(of), self.show(given), self.show(want));
        self.diags.push(Diag::error("E0240", span, format!("`{name}` of `{}` is `{}`, but `{}` is asked for here", shortened(of), shortened(given), shortened(want))));
    }
    pub fn well_formed(&mut self, t: Ty, span: Span) {
        let mut found = vec![];
        let mut asked = None;
        t.any(&mut |x| {
            asked = asked.take().or_else(|| crate::owned::itself_asks_in_vain(&self.cx.p, &self.generics.bounds, x));
            if let TyKind::Adt(d, args) = x.kind()
                && let Some(a) = self.cx.p.adts.get(&d)
            {
                found.extend(a.generics.bounds.iter().map(|b| (b, args)));
            }
            false
        });
        if let Some((x, why)) = asked {
            self.diags.push(crate::owned::cannot_ask(&self.cx.p, span, x, why));
        }
        for (b, args) in found {
            self.require(b.ty.subst(args), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) }, span);
        }
    }
    fn owns_something(&self, a: DefId, args: Tys) -> bool {
        let fields = self.cx.p.adts[&a].variants.iter().flat_map(|v| &v.fields);
        fields.into_iter().any(|f| !resolve::is_copy_in(&self.cx.p, &self.generics.bounds, f.ty.subst(args)))
    }
    pub(super) fn unsatisfied(&mut self, ty: Ty, t: TraitRef, span: Span) {
        let args = self.zonk_tys(t.args);
        if ty.has(flags::ERROR) || args.iter().any(|a| a.has(flags::ERROR)) {
            return;
        }
        if t.def == self.cx.lang.is {
            return self.not_the_same(ty, t, span);
        }
        let name = self.cx.name(t.def);
        let last = args.iter().rposition(|a| *a != ty && !matches!(a.kind(), TyKind::Infer(_))).map_or(0, |k| k + 1).max(args.len().min(1));
        let shown = if args.is_empty() { name.to_string() } else { format!("{name}<{}>", args[..last].iter().map(|a| self.show(*a)).collect::<Vec<_>>().join(", ")) };
        let d = Diag::error("E0240", span, format!("`{}` does not implement `{shown}`", shortened(self.show(ty))));
        if let TyKind::Any(any) = self.see_through(ty).kind()
            && crate::any::args_of(&self.cx.p, any, t.def).is_some()
            && let Some((what, why)) = crate::any::lacks(&self.cx.p, t.def)
        {
            let cannot = if self.cx.p.consts.contains_key(&what) { "is not known for" } else { "cannot be called on" };
            let what = self.cx.name(what);
            self.diags.push(d.note(format!("`{what}` {cannot} a value behind the trait: {why}")));
            return;
        }
        if let Some((im, _)) = resolve::find_impl_in(&self.cx.p, &self.generics.bounds, t.def, ty, args, 0)
            && let Some(service) = resolve::asks_more(&self.cx.p, im)
        {
            let why = format!("its operator needs `{}`: that works where the type is written, but code that only knows the bound `{shown}` does not hand on a service", self.show(service));
            self.diags.push(Diag::error("E0240", span, format!("`{}` does not implement `{shown}` for generic code", shortened(self.show(ty)))).note(why));
            return;
        }
        let stopped = resolve::why_stopped(&self.cx.p, &self.generics.bounds, ty, TraitRef { def: t.def, args });
        let d = match ty.kind() {
            _ if let Some(why) = stopped => d.note(why),
            TyKind::Param(_, n) => {
                let d = d.note(format!("add the bound `{n}: {shown}`"));
                if args.is_empty() { self.cx.with_trait_named(crate::owned::with_bound(&self.cx.p, self.owner, self.generics, ty, &shown, d), self.scope, t.def) } else { d }
            }
            _ if (t.def == self.cx.lang.owned || !self.cx.p.is_std(t.def)) && crate::owned::asks(&self.cx.p, t.def) && !resolve::builtin(&self.cx.p, &self.generics.bounds, ty, TraitRef { def: self.cx.lang.owned, args: &[] }) => crate::owned::explain(&self.cx.p, &self.generics.bounds, ty, self.cx.lang.owned, d),
            _ if t.args.is_empty() && matches!(name.as_str(), "Eq" | "Ord" | "Hash" | "Debug" | "Clone" | "Default" | "Sample") => self.suggest_derive(d, ty, t.def),
            TyKind::Adt(a, _) if t.def == self.cx.lang.copy && self.cx.p.own_clone.contains(&a) => d.note(format!("`{}` has a `Clone` of its own, so it is copied by `.clone()` and not on its own", self.cx.name(a))),
            TyKind::Adt(a, args) if t.def == self.cx.lang.copy && self.owns_something(a, args) => {
                d.note("it owns what it holds, so it is never copied: a function that keeps or returns its `T` takes it as `move x: T`, and is called with `move`")
            }
            TyKind::Adt(..) if t.def == self.cx.lang.copy => d.note("a type is copyable when all its parts are"),
            _ if self.cx.p.lang.items.get(&sym::PLAIN) == Some(&t.def) => d.note(resolve::PLAIN_RULE),
            _ if self.cx.p.lang.items.get(&sym::WORDWISE) == Some(&t.def) => d.note(resolve::WORDWISE_RULE),
            _ if let Some(why) = self.unfit_for_a_buffer(ty, t, args) => d.note(why),
            _ if let Some(why) = self.implemented_otherwise(ty, TraitRef { def: t.def, args }) => d.note(why),
            TyKind::Adt(a, _) if self.cx.p.is_std(t.def) && self.cx.p.is_std(a) => d,
            TyKind::Adt(a, _) => d.note(format!("write `{}`", crate::print::head_of_impl(&self.cx.p, &shown, a))),
            _ => d,
        };
        self.diags.push(d);
    }
    pub fn settle(&mut self) {
        let (cause, depth) = (self.cause, self.depth);
        self.settle_pending();
        if !self.callbacks.is_empty() {
            for (t, bound, span) in std::mem::take(&mut self.callbacks) {
                self.fits_callback(t, bound, span);
            }
            self.settle_pending();
        }
        (self.cause, self.depth) = (cause, depth);
    }
    fn each_asked_once(&mut self, work: Vec<Obligation>) -> Vec<Obligation> {
        if work.len() < 2 || work.iter().all(|o| o.depth == 0) {
            return work;
        }
        let mut at: FxHashMap<(Span, Ty, TraitRef), usize> = FxHashMap::default();
        let mut all: Vec<Obligation> = vec![];
        for o in work {
            let known = *at.entry((o.span, self.zonk(o.ty), self.trait_ref(o.trait_))).or_insert(all.len());
            match all.get_mut(known) {
                Some(same) => same.depth = same.depth.min(o.depth),
                None => all.push(o),
            }
        }
        if all.iter().filter(|o| o.depth > 0).count() > MOST_AT_ONCE
            && let Some(o) = all.iter().find(|o| o.depth > 0)
        {
            let (ty, trait_, span) = (self.zonk(o.ty), o.trait_, o.span);
            self.unsatisfied(ty, trait_, span);
            all.retain(|o| o.depth == 0);
        }
        all
    }
    fn settle_pending(&mut self) {
        loop {
            let work = std::mem::take(&mut self.pending);
            if work.is_empty() {
                return;
            }
            let work = self.each_asked_once(work);
            let before = work.len();
            let mut solved = false;
            for o in work {
                let ty = self.zonk(o.ty);
                self.cause = o.span;
                self.depth = o.depth;
                if resolve::too_far(ty, o.depth) {
                    self.unsatisfied(ty, o.trait_, o.span);
                    continue;
                }
                match if matches!(ty.kind(), TyKind::Infer(_)) { Sel::Unknown } else { self.select(ty, o.trait_) } {
                    Sel::Unknown => self.pending.push(o),
                    Sel::Impl(d, _) if resolve::asks_more(&self.cx.p, d).is_some() => {
                        solved = true;
                        self.unsatisfied(ty, o.trait_, o.span);
                    }
                    Sel::None if self.owned_instead(ty, o.trait_) => solved = true,
                    Sel::None => {
                        solved = true;
                        self.unsatisfied(ty, o.trait_, o.span);
                    }
                    _ => solved = true,
                }
            }
            if !solved || self.pending.is_empty() && before == 0 {
                return;
            }
        }
    }

    pub fn iter_item_direct(&self, t: Ty) -> Option<Ty> {
        match t.kind() {
            TyKind::Opaque(..) => resolve::iter_item(&self.cx.p, &self.generics.bounds, t),
            TyKind::Param(i, _) => match self.generics.params.get(i as usize)?.kind {
                GenericKind::Implicit(b) => match b.kind() {
                    TyKind::Adt(d, args) if d == self.cx.lang.iter => Some(args[0]),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        }
    }
    pub fn iterated(&mut self, t: Ty) -> Option<Ty> {
        let t = self.s.infer.shallow(t);
        if let Some(i) = self.iter_item_direct(t) {
            return Some(self.normalize(i));
        }
        let iter = self.cx.lang.iter;
        if iter.is_none() || matches!(t.kind(), TyKind::Infer(_)) {
            return None;
        }
        let item = self.s.infer.fresh(Kind::Any, Span::NONE);
        match self.select(t, TraitRef { def: iter, args: intern_tys(&[item]) }) {
            Sel::Impl(..) | Sel::Env | Sel::Builtin => {
                let i = self.zonk(item);
                Some(self.normalize(i))
            }
            _ => None,
        }
    }
    pub fn is_copy(&self, t: Ty) -> bool {
        self.s.infer.is_copy(t)
    }
}
