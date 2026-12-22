use super::*;
use crate::resolve;

pub enum Sel {
    Impl(DefId, Vec<Ty>),
    Env,
    Builtin,
    Unknown,
    None,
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
            && let Sel::Impl(d, iargs) = self.select(of, TraitRef { def: trait_, args })
            && let Some(a) = self.cx.p.impls[&d].assoc.iter().find(|a| a.0 == name)
        {
            let r = a.1.subst(&iargs);
            return self.normalize(r);
        }
        t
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
    pub fn suggest_derive(&mut self, d: Diag, ty: Ty, tr: DefId) -> Diag {
        match self.lacking(ty, tr) {
            Some(a) => d.note(format!("add `@derive({})` to `{}`", self.cx.name(tr), self.cx.name(a))),
            None => d,
        }
    }

    pub fn select(&mut self, ty: Ty, t: TraitRef) -> Sel {
        let ty = self.zonk(ty);
        let t = self.trait_ref(t);
        if ty.has(flags::ERROR) {
            return Sel::Builtin;
        }
        if let TyKind::View(x) = ty.kind() {
            return if t.def == self.cx.lang.copy {
                Sel::Builtin
            } else if resolve::only_reads(&self.cx.p, t.def) {
                self.select(x, t)
            } else {
                Sel::None
            };
        }
        if matches!(ty.kind(), TyKind::Infer(_)) {
            return Sel::Unknown;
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
        if self.unify_env(ty, t) {
            return Sel::Env;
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
                    self.pending.push(Obligation { ty, trait_, span: self.cause });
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
                if t.def == self.cx.lang.copy && matches!(ty.kind(), TyKind::Slice(_) | TyKind::Array(..) | TyKind::Tuple(_)) { Sel::Unknown } else { Sel::None }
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
    fn unify_env(&mut self, ty: Ty, t: TraitRef) -> bool {
        let g = self.generics;
        for b in &g.bounds {
            if self.unify_supers(b.ty, b.trait_, ty, t, 0) {
                return true;
            }
        }
        false
    }
    fn unify_supers(&mut self, have_ty: Ty, have: TraitRef, ty: Ty, t: TraitRef, depth: u32) -> bool {
        if have.def == t.def {
            let snap = self.s.infer.snapshot();
            if self.s.infer.unify(have_ty, ty) && have.args.iter().zip(t.args).all(|(a, b)| self.s.infer.unify(*a, *b)) {
                self.s.infer.commit(snap);
                return true;
            }
            self.s.infer.rollback(snap);
        }
        if depth > 16 {
            return false;
        }
        let mut args = vec![have_ty];
        args.extend_from_slice(have.args);
        let supers = &self.cx.p.traits[&have.def].supers;
        supers.iter().any(|s| self.unify_supers(have_ty, TraitRef { def: s.def, args: subst_tys(s.args, &args) }, ty, t, depth + 1))
    }

    pub fn require(&mut self, ty: Ty, trait_: TraitRef, span: Span) {
        let ty = self.zonk(ty);
        self.cause = span;
        if matches!(ty.kind(), TyKind::Infer(_)) {
            self.pending.push(Obligation { ty, trait_, span });
            return;
        }
        match self.select(ty, trait_) {
            Sel::Unknown => self.pending.push(Obligation { ty, trait_, span }),
            Sel::None => self.unsatisfied(ty, trait_, span),
            _ => {}
        }
    }
    fn unsatisfied(&mut self, ty: Ty, t: TraitRef, span: Span) {
        let args = self.zonk_tys(t.args);
        if ty.has(flags::ERROR) || args.iter().any(|a| a.has(flags::ERROR)) {
            return;
        }
        let name = self.cx.name(t.def);
        let shown = if args.is_empty() { name.to_string() } else { format!("{name}<{}>", args.iter().map(|a| self.show(*a)).collect::<Vec<_>>().join(", ")) };
        let d = Diag::error("E0240", span, format!("`{}` does not implement `{shown}`", self.show(ty)));
        let d = match ty.kind() {
            TyKind::Param(_, n) => d.note(format!("add the bound `{n}: {shown}`")),
            _ if t.args.is_empty() && matches!(name.as_str(), "Eq" | "Ord" | "Hash" | "Debug" | "Clone" | "Default") => self.suggest_derive(d, ty, t.def),
            TyKind::Adt(a, _) => d.note(format!("write `impl {shown} for {}`", self.cx.name(a))),
            _ => d,
        };
        self.diags.push(d);
    }
    pub fn settle(&mut self) {
        loop {
            let work = std::mem::take(&mut self.pending);
            if work.is_empty() {
                return;
            }
            let before = work.len();
            let mut solved = false;
            for o in work {
                let ty = self.zonk(o.ty);
                self.cause = o.span;
                match if matches!(ty.kind(), TyKind::Infer(_)) { Sel::Unknown } else { self.select(ty, o.trait_) } {
                    Sel::Unknown => self.pending.push(o),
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
