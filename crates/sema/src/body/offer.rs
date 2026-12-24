use super::path::Base;
use super::*;
use crate::choices::{Choice, EVERYWHERE, HERE, MODULE_WIDE, NEAR, Place};
use crate::uses::Meaning;

impl<'a> Fcx<'a> {
    fn trying<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let (diags, pending, callbacks, cause) = (self.diags.len(), self.pending.len(), self.callbacks.len(), self.cause);
        let snap = self.s.infer.snapshot();
        let out = f(self);
        self.s.infer.rollback(snap);
        self.diags.truncate(diags);
        self.pending.truncate(pending);
        self.callbacks.truncate(callbacks);
        self.cause = cause;
        out
    }
    fn may_use(&self, d: DefId) -> bool {
        let def = &self.cx.p.defs[d];
        self.cx.may_use(d, self.owner) && (def.is_pub || self.by_interface(d) || self.cx.module_of(d) == self.cx.scopes[self.scope].module)
    }
    fn by_interface(&self, d: DefId) -> bool {
        let parent = self.cx.p.defs[d].parent;
        matches!(self.cx.p.defs[parent].kind, DefKind::Trait | DefKind::Service) || self.cx.p.impls.get(&parent).is_some_and(|i| i.of != dream_thir::ImplOf::Inherent)
    }
    fn fields_of(&self, t: Ty, variant: u32) -> Vec<Choice> {
        match t.kind() {
            TyKind::Adt(d, args) if d == self.cx.lang.reference && !self.cx.in_std(self.owner) => self.fields_of(self.s.infer.shallow(args[0]), 0),
            TyKind::Adt(d, args) if self.cx.p.defs[d].is_pub || self.cx.package_of(d) == self.cx.package_of(self.owner) => {
                let Some(v) = self.cx.p.adts.get(&d).and_then(|a| a.variants.get(variant as usize)) else { return vec![] };
                let field = |(i, f): (usize, &dream_thir::Field)| Choice { ty: Some(self.show(f.ty.subst(args))), ..Choice::of(f.name, Meaning::Field(d, variant, i as u32), NEAR) };
                let secret = |f: &dream_thir::Field| f.name.as_str().starts_with('_') || matches!(f.ty.kind(), TyKind::Ptr(_));
                let sealed = !self.cx.unsealed_for(d, self.owner) || self.cx.in_std(d) && !self.cx.in_std(self.owner) && v.fields.iter().any(secret);
                v.fields.iter().enumerate().filter(|(_, f)| !sealed || f.name == sym::LEN).map(field).collect()
            }
            TyKind::Tuple(ts) => ts.iter().enumerate().map(|(i, t)| Choice { name: Symbol::intern(&i.to_string()), meaning: None, ty: Some(self.show(*t)), distance: NEAR }).collect(),
            _ => vec![],
        }
    }
    fn variants_of(&self, t: Ty, distance: u8) -> Vec<Choice> {
        let Some((d, a)) = t.as_adt().and_then(|(d, _)| Some((d, self.cx.p.adts.get(&d)?))) else { return vec![] };
        if !a.is_enum {
            return vec![];
        }
        a.variants.iter().enumerate().map(|(i, v)| Choice::of(v.name, Meaning::Variant(d, i as u32), distance)).collect()
    }
    fn member_names(&self) -> Vec<Symbol> {
        let mut names: Vec<Symbol> = self.cx.inherent.keys().chain(self.cx.handler_methods.keys()).map(|k| k.1).chain(self.cx.trait_methods.keys().copied()).collect();
        names.sort_unstable();
        names.dedup();
        names
    }

    pub fn offer_members(&mut self, recv: ExprId) {
        let mut t = self.shallow_ty(recv);
        if matches!(t.kind(), TyKind::Infer(_)) {
            self.settle();
            t = self.shallow_ty(recv);
        }
        let t = self.see_through(t);
        if t == Ty::ERROR {
            return;
        }
        let is_enum = t.as_adt().is_some_and(|(d, _)| self.cx.p.adts.get(&d).is_some_and(|a| a.is_enum));
        let mut all = if is_enum { vec![] } else { self.fields_of(t, 0) };
        if self.trying(|f| matches!(t.kind(), TyKind::Slice(_) | TyKind::Str | TyKind::Array(..)) || f.as_view(recv, t).is_some()) {
            all.push(Choice { name: sym::LEN, meaning: None, ty: Some("usize".to_owned()), distance: NEAR });
        }
        if let Some(n) = self.part_names(t) {
            let el = self.list_of(t).unwrap().0;
            let ty = Some(self.show(self.s.infer.zonk(el)));
            all.extend(["x", "y", "z", "w"][..n].iter().chain(&["r", "g", "b", "a"][..n]).map(|part| Choice { name: Symbol::intern(part), meaning: None, ty: ty.clone(), distance: NEAR }));
        }
        for name in self.member_names() {
            let found = self.trying(|f| f.find_method(recv, name, None, Span::NONE).map(|m| m.target.def));
            if let Some(d) = found.filter(|d| self.may_use(*d) && self.cx.p.fns.get(d).is_some_and(|s| s.has_self)) {
                all.push(Choice::of(name, Meaning::Def(d), if self.by_interface(d) { EVERYWHERE } else { HERE }));
            }
        }
        self.cx.offer(Place::Member, all);
    }

    pub fn offer_statics(&mut self, b: Base) {
        let all = match b {
            Base::Ty(t) => {
                let mut all = self.variants_of(self.s.infer.shallow(t), NEAR);
                for name in self.member_names() {
                    let found = self.trying(|f| f.find_static(t, name, Span::NONE).map(|m| m.def));
                    if let Some(d) = found.filter(|d| self.may_use(*d) && self.cx.p.fns.get(d).is_none_or(|s| !s.has_self)) {
                        all.push(Choice::of(name, Meaning::Def(d), if self.by_interface(d) { EVERYWHERE } else { HERE }));
                    }
                }
                all
            }
            Base::Service(s) => match s.kind() {
                TyKind::Service(d, _) => self.cx.p.services[&d].methods.iter().filter(|m| self.may_use(m.1)).map(|m| Choice::of(m.0, Meaning::Def(m.1), HERE)).collect(),
                _ => return,
            },
            Base::Trait(d) => self.cx.p.traits[&d].methods.iter().filter(|m| self.may_use(m.1)).map(|m| Choice::of(m.0, Meaning::Def(m.1), HERE)).collect(),
            Base::Module(_) | Base::Bad => return,
        };
        self.cx.offer(Place::Member, all);
    }

    pub fn offer_values(&mut self, want: Ty) {
        let want = if want == NO { want } else { self.see_through(self.s.infer.zonk(want)) };
        let mut all: Vec<Choice> = vec![];
        for (name, _) in self.undo.iter().rev() {
            let Some(l) = self.find_local(*name) else { continue };
            let ty = self.s.infer.zonk(self.body.locals[l].ty);
            let distance = if want != NO && self.see_through(ty) == want { NEAR } else { HERE };
            all.push(Choice { ty: Some(self.show(ty)), ..Choice::of(*name, self.local_meaning(l), distance) });
        }
        if want != NO {
            all.extend(self.variants_of(want, NEAR));
        }
        all.extend(self.generics.params.iter().filter(|g| matches!(g.kind, GenericKind::Const(_))).map(|g| Choice::of(g.name, Meaning::TypeParam, HERE)));
        all.extend(self.cx.names_around(self.scope, VAL | VARIANT | TY | MODULE));
        let home = self.cx.scopes[self.scope].module;
        let own = self.cx.own_variants.iter().filter(|((m, _), v)| *m == home && v.0.is_some());
        all.extend(own.map(|((_, name), v)| Choice::of(*name, Meaning::Variant(v.0, v.1), MODULE_WIDE)));
        for d in [self.cx.lang.option, self.cx.lang.result].into_iter().filter(|d| d.is_some()) {
            all.extend(self.variants_of(Ty::adt(d, &[]), EVERYWHERE));
        }
        all.extend(self.cx.primitives(self.self_ty.is_some()));
        self.cx.offer(Place::Value, all);
    }

    pub fn offer_patterns(&mut self, t: Ty) {
        let t = self.see_through(self.s.infer.zonk(t));
        let mut all = vec![];
        let of = match t.kind() {
            TyKind::ErrorSet(set) => set,
            _ => &[t][..],
        };
        for t in of {
            all.extend(self.variants_of(*t, NEAR));
            if let Some((d, _)) = t.as_adt().filter(|(d, _)| all.is_empty() || !self.cx.p.adts.get(d).is_some_and(|a| a.is_enum)) {
                all.push(Choice::of(self.cx.name(d), Meaning::Def(d), HERE));
            }
        }
        self.cx.offer(Place::Pattern, all);
    }

    pub fn offer_fields(&mut self, t: Ty, variant: u32, given: impl Iterator<Item = Symbol>) {
        let given: Vec<Symbol> = given.collect();
        let mut all = self.fields_of(self.see_through(self.s.infer.zonk(t)), variant);
        all.retain(|c| !given.contains(&c.name));
        self.cx.offer(Place::Field, all);
    }
}
