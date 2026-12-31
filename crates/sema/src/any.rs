use crate::associated::count_of_errors;
use crate::cx::{Cx, def_span};
use crate::types::{Sink, TyEnv};
use dream_ast::{self as ast, Ast};
use dream_base::{Diag, FxHashSet, List, Span, Symbol, sym};
use dream_base::walk::Walk;
use dream_thir::*;

pub fn me() -> Ty {
    Ty::new(TyKind::Service(DefId::NONE, &[]))
}
fn mentions_me(t: Ty) -> bool {
    let me = me();
    t.any(&mut |x| x == me)
}

pub fn parts(any: Tys) -> impl Iterator<Item = (DefId, Tys)> {
    any.iter().filter_map(|t| if let TyKind::Service(d, args) = t.kind() { Some((d, args)) } else { None })
}
pub fn of(t: Ty) -> Option<Tys> {
    if let TyKind::Any(any) = t.kind() { Some(any) } else { None }
}
pub fn widens(from: Ty, to: Ty) -> bool {
    matches!((from.kind(), to.kind()), (TyKind::Any(from), TyKind::Any(to)) if to.iter().all(|t| *t == Ty::UNIT || from.contains(t)))
}
fn count(p: &Program, trait_: DefId) -> usize {
    p.traits.get(&trait_).map_or(0, |t| t.generics.params.len() - 1)
}

pub fn args_of(p: &Program, any: Tys, trait_: DefId) -> Option<Tys> {
    let (_, args) = parts(any).find(|x| x.0 == trait_)?;
    Some(intern_tys(args.get(..count(p, trait_))?))
}
pub fn has(p: &Program, any: Tys, trait_: DefId, args: Tys) -> bool {
    args_of(p, any, trait_).is_some_and(|own| own == args)
}
pub fn assoc(p: &Program, any: Tys, trait_: DefId, args: Tys, name: Symbol) -> Option<Ty> {
    let (_, all) = parts(any).find(|x| x.0 == trait_)?;
    let n = count(p, trait_);
    if all.get(..n)? != args {
        return None;
    }
    all.get(n + p.traits.get(&trait_)?.assoc.iter().position(|a| *a == name)?).copied()
}
pub fn meets(p: &Program, any: Tys) -> impl Iterator<Item = (TraitRef, Vec<(Symbol, Ty)>)> {
    parts(any).map(|(def, all)| {
        let (args, is) = all.split_at(count(p, def).min(all.len()));
        let names = p.traits.get(&def).map_or(&[][..], |t| &t.assoc);
        (TraitRef { def, args: intern_tys(args) }, names.iter().copied().zip(is.iter().copied()).collect())
    })
}

pub fn why_not_called(p: &Program, method: DefId) -> Option<&'static str> {
    let s = p.fns.get(&method)?;
    let own = Ty::param(0, sym::SELF_TYPE);
    fn shows(t: Ty, own: Ty) -> bool {
        match t.kind() {
            TyKind::Assoc { of, args, .. } if of == own => args.iter().any(|a| shows(*a, own)),
            _ if t == own => true,
            _ => {
                let mut found = false;
                t.map(&mut |x| {
                    found |= shows(x, own);
                    x
                });
                found
            }
        }
    }
    if !s.has_self {
        return Some("it has no `self` that says which one to call");
    }
    if s.generator.is_some() || s.ret.has(flags::OPAQUE) {
        return Some("it returns an iterator, whose type is another one for each of them");
    }
    if s.params[1..].iter().any(|q| shows(q.ty, own)) || s.fails.iter().any(|t| shows(*t, own)) {
        return Some("it takes another value of the same type, and two values behind a trait may be of different ones");
    }
    let is_boxed = s.ret == own && s.needs.iter().any(|n| matches!(n.kind(), TyKind::Service(d, _) if p.lang.items.get(&sym::ALLOC) == Some(&d)));
    if shows(s.ret, own) && !is_boxed {
        return Some("it returns a value of the hidden type; with `needs Alloc` it could be put behind the trait again");
    }
    None
}

pub fn lacks(p: &Program, trait_: DefId) -> Option<(DefId, &'static str)> {
    let mut walk = Walk::from([trait_]);
    while let Some(d) = walk.next() {
        let Some(t) = p.traits.get(&d) else { continue };
        if let Some(found) = t.methods.iter().find_map(|m| Some((m.1, why_not_called(p, m.1)?))) {
            return Some(found);
        }
        if let Some((_, c)) = t.consts.first() {
            return Some((*c, "each type has its own value for it, and which type is behind the trait is known only when the program runs"));
        }
        for s in &t.supers {
            if s.args.iter().any(|a| a.any(&mut |x| matches!(x.kind(), TyKind::Param(0, _)))) {
                return Some((s.def, "it speaks of `Self`, and two values behind a trait may be of different types"));
            }
            walk.add(s.def);
        }
    }
    None
}

pub fn holds(p: &Program, any: Tys, t: TraitRef) -> bool {
    has(p, any, t.def, t.args) && lacks(p, t.def).is_none()
}

pub fn dispatches(p: &Program, method: DefId, args: Tys) -> bool {
    let parent = p.defs[method].parent;
    let Some(TyKind::Any(any)) = args.first().map(|t| t.kind()) else { return false };
    p.traits.contains_key(&parent) && parts(any).any(|x| x.0 == parent)
}

pub fn can_be(p: &Program, t: Ty, any: Tys) -> bool {
    meets(p, any).all(|(trait_, is)| {
        crate::resolve::holds(p, &[], t, trait_) && is.iter().all(|(name, want)| crate::resolve::normalize(p, Ty::new(TyKind::Assoc { of: t, trait_: trait_.def, args: trait_.args, name: *name })) == *want)
    })
}

impl Cx<'_> {
    fn leads_above_itself(&self, me: Ty, t: TraitRef) -> bool {
        let (mut left, mut seen) = (vec![t], FxHashSet::default());
        while let Some(x) = left.pop() {
            for above in self.bounds_above(me, x).into_iter().filter(|b| b.ty == me).map(|b| b.trait_) {
                if above.def == t.def {
                    return true;
                }
                left.extend(Some(above).filter(|a| seen.insert(a.def)));
            }
        }
        false
    }
    pub fn lower_any(&self, a: &Ast, env: TyEnv, l: List<ast::TyId>, span: Span, s: &mut Sink) -> Ty {
        let me = me();
        let mut bounds = vec![];
        let known = count_of_errors(s.diags);
        for b in &a.ty_lists[l] {
            self.lower_whole_bound(a, env, me, *b, s, &mut bounds);
        }
        if count_of_errors(s.diags) > known || bounds.is_empty() {
            return Ty::ERROR;
        }
        let mut k = 0;
        let mut went_above = FxHashSet::default();
        while k < bounds.len() {
            let b = bounds[k];
            k += 1;
            if b.ty == me && went_above.insert(b.trait_.def) {
                let more: Vec<Bound> = self.bounds_above(me, b.trait_).into_iter().filter(|m| !bounds.contains(m)).collect();
                bounds.extend(more);
            }
        }
        let is = self.lang.is;
        let mut all: Vec<(DefId, Vec<Ty>)> = vec![];
        for b in bounds.iter().filter(|b| b.ty == me && !b.trait_.args.iter().any(|t| mentions_me(*t))) {
            let d = b.trait_.def;
            if let Some(other) = all.iter().find(|x| x.0 == d) {
                if other.1[..b.trait_.args.len()] != *b.trait_.args {
                    if self.leads_above_itself(me, b.trait_) {
                        return Ty::ERROR;
                    }
                    s.diags.push(Diag::error("E0216", span, format!("`{}` is asked for twice, with different arguments", self.name(d))).note("which of the two a method belongs to could not be told apart: write a trait of your own that has what both do"));
                    return Ty::ERROR;
                }
                continue;
            }
            if d == self.lang.copy {
                s.diags.push(Diag::error("E0217", span, "a value behind a trait is not copyable: its size is known only when the program runs"));
                return Ty::ERROR;
            }
            let mut args = b.trait_.args.to_vec();
            for name in self.assoc_names(d) {
                let of = Ty::new(TyKind::Assoc { of: me, trait_: d, args: b.trait_.args, name });
                let said = bounds.iter().filter(|b| b.trait_.def == is && b.ty == of).map(|b| b.trait_.args[0]);
                let mut said = said.map(|t| if mentions_me(t) { crate::resolve::normalize_in(&self.p, &bounds, t) } else { t });
                let first = said.next();
                if let Some(other) = said.find(|t| Some(*t) != first) {
                    let (one, other) = (self.show(first.unwrap()), self.show(other));
                    s.diags.push(Diag::error("E0216", span, format!("`{name}` of `{}` is said to be `{one}` and `{other}` here", self.name(d))).note("one value has one type, and there `{name}` is one of the two"));
                    return Ty::ERROR;
                }
                match first {
                    Some(t) if !mentions_me(t) => args.push(t),
                    _ => {
                        let of = self.name(d);
                        let d = Diag::error("E0216", span, format!("`any {of}` has to say what `{name}` is: `any {of}<{name} = ..>`")).label(def_span(self, d), "declared here");
                        s.diags.push(d.note("each type may have another one, and who calls a method has to know what it gets"));
                        return Ty::ERROR;
                    }
                }
            }
            all.push((d, args));
        }
        all.sort_by_key(|x| x.0);
        let all: Vec<Ty> = all.into_iter().map(|(d, args)| Ty::new(TyKind::Service(d, intern_tys(&args)))).collect();
        Ty::new(TyKind::Any(intern_tys(&all)))
    }
}
