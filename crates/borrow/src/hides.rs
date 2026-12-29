use crate::check::Checker;
use crate::flow::{self, Flows};
use crate::props::{self, Props};
use dream_base::{Diag, FxHashSet, Span, sym};
use dream_sema::resolve::{find_impl_in, normalize_in, with_supers};
use dream_thir::reads::{Read, note, tracked};
use dream_thir::*;
use std::sync::Arc;

const CHOSEN_ELSEWHERE: Ty = Ty::ERROR;
const MOST_TYPES: usize = 256;
const MOST_FUNCTIONS: usize = 4096;
const MOST_STEPS: usize = 256;
const MOST_CHOICES: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Hidden {
    pub ty: Ty,
    pub any: Ty,
}

#[derive(Clone, Default, Debug)]
pub struct Hides {
    types: Vec<Hidden>,
    is_lost: Option<Ty>,
}

fn anything() -> Ty {
    Ty::param(u32::MAX, sym::SELF_TYPE)
}

fn is_open(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Assoc { .. }) && t.has(flags::PARAM)
}

fn open_parts(p: &Program, bounds: &[Bound], t: Ty) -> Vec<Ty> {
    let (mut all, mut next, mut found) = (vec![normalize_in(p, bounds, t)], 0, vec![]);
    while let Some(t) = all.get(next).copied() {
        next += 1;
        if is_open(t) || next > MOST_TYPES {
            found.push(t);
            if next > MOST_TYPES {
                break;
            }
            continue;
        }
        let mut add = |x: Ty| {
            let x = normalize_in(p, bounds, x);
            if x.has(flags::PARAM) && !all.contains(&x) {
                all.push(x);
            }
        };
        match t.kind() {
            TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) => add(x),
            TyKind::Adt(_, args) => {
                args.iter().for_each(|x| add(*x));
                flow::parts(p, t, &mut add);
            }
            _ => flow::parts(p, t, &mut add),
        }
    }
    found
}

pub fn hidden_by(p: &Program, from: Ty, to: Ty) -> Option<Hidden> {
    let ty = crate::shared::content(from);
    if matches!(ty.kind(), TyKind::Any(_)) {
        return None;
    }
    flow::shows_owned_any(p, vec![to]).map(|any| Hidden { ty, any })
}

fn has_types(p: &Program, trait_: DefId) -> bool {
    with_supers(p, Ty::UNIT, TraitRef { def: trait_, args: &[] }).iter().any(|t| p.traits.get(&t.def).is_some_and(|t| !t.assoc.is_empty()))
}

struct Search<'a> {
    p: &'a Program,
    bounds: &'a [Bound],
    seen: FxHashSet<(DefId, Ty, Tys)>,
    calls: Vec<(DefId, Tys)>,
    steps: usize,
    only_open: bool,
    not_followed: Vec<DefId>,
    of_each: Vec<(DefId, Tys)>,
}

impl<'a> Search<'a> {
    fn new(p: &'a Program, bounds: &'a [Bound]) -> Search<'a> {
        Search { p, bounds, seen: FxHashSet::default(), calls: vec![], steps: 0, only_open: false, not_followed: vec![], of_each: vec![] }
    }
    fn methods_not_followed(&self) -> Vec<DefId> {
        let p = self.p;
        let (mut traits, mut next, mut all) = (self.not_followed.clone(), 0, vec![]);
        while let Some(t) = traits.get(next).copied() {
            next += 1;
            if p.is_std(t) || traits[..next - 1].contains(&t) {
                continue;
            }
            note(Read::around(t));
            let Some(tr) = p.traits.get(&t) else { continue };
            traits.extend(tr.supers.iter().map(|s| s.def).chain(tr.promises.iter().map(|x| x.1.def)));
            all.extend(tr.methods.iter().map(|x| x.1));
            for im in p.impl_index.iter().filter(|(k, _)| k.0 == t).flat_map(|(_, all)| all) {
                let i = &p.impls[im];
                traits.extend(i.generics.bounds.iter().map(|b| b.trait_.def));
                if !i.generics.params.is_empty() {
                    all.extend(i.methods.iter().map(|x| *x.1));
                }
            }
        }
        all.sort();
        all.dedup();
        all
    }
    fn call(&mut self, callee: Callee) {
        let p = self.p;
        let (def, args) = match callee {
            Callee::Fn { def, args } => (def, args),
            Callee::Trait { method, self_ty, args } => {
                let trait_ = p.defs[method].parent;
                let count = p.traits.get(&trait_).map_or(1, |t| t.generics.params.len());
                if args.len() >= count {
                    self.method(trait_, method, self_ty, args, count);
                }
                (method, args)
            }
            Callee::Service { method, args, .. } => (method, args),
            Callee::Value(_) => return,
        };
        if args.is_empty() {
            return;
        }
        let Some(sig) = p.fns.get(&def) else { return };
        if !p.is_std(def) && matches!(callee, Callee::Fn { .. }) {
            self.calls.push((def, args));
        }
        self.of_bounds(&sig.generics.bounds, args);
    }
    fn method(&mut self, trait_: DefId, method: DefId, of: Ty, args: Tys, count: usize) {
        let p = self.p;
        if p.is_std(trait_) {
            return;
        }
        note(Read::around(trait_));
        let name = p.defs[method].name;
        let of = normalize_in(p, self.bounds, crate::shared::content(of));
        if let Some((im, own)) = find_impl_in(p, self.bounds, trait_, of, intern_tys(&args[1..count]), 0) {
            let all: Vec<Ty> = own.iter().chain(&args[count..]).copied().collect();
            match p.impls[&im].methods.get(&name) {
                Some(m) => self.calls.push((*m, intern_tys(&all))),
                None => self.calls.push((method, args)),
            }
            return;
        }
        if args.len() == count {
            return;
        }
        if !self.only_open {
            self.of_each.push((method, intern_tys(&args[count..])));
            return;
        }
        for m in methods_of_impls(p, method) {
            self.calls.push((m, with_what_is_chosen_elsewhere(p, m, &args[count..])));
        }
    }
    fn of_bounds(&mut self, bounds: &[Bound], args: Tys) {
        for b in bounds {
            self.of_trait(TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) }, b.ty.subst(args));
        }
    }
    pub fn of_trait(&mut self, t: TraitRef, of: Ty) {
        let p = self.p;
        let of = normalize_in(p, self.bounds, of);
        if matches!(of.kind(), TyKind::Param(..) | TyKind::Any(_) | TyKind::Error) || is_open(of) {
            return;
        }
        if self.only_open && !of.has(flags::PARAM) && !t.args.iter().any(|x| x.has(flags::PARAM)) {
            return;
        }
        if self.steps == MOST_CHOICES || self.seen.len() >= MOST_FUNCTIONS {
            self.not_followed.push(t.def);
            return;
        }
        self.steps += 1;
        self.of_impls(t, of);
        self.steps -= 1;
    }
    fn of_impls(&mut self, t: TraitRef, of: Ty) {
        let p = self.p;
        for t in with_supers(p, of, t) {
            if p.is_std(t.def) || !self.seen.insert((t.def, of, t.args)) {
                continue;
            }
            note(Read::around(t.def));
            let Some(tr) = p.traits.get(&t.def) else { continue };
            let Some((im, own)) = find_impl_in(p, self.bounds, t.def, of, t.args, 0) else { continue };
            let i = &p.impls[&im];
            for (name, m) in &tr.methods {
                match i.methods.get(name) {
                    Some(m) if !own.is_empty() => self.calls.push((*m, with_all_params(p, *m, own))),
                    Some(_) => {}
                    None => self.calls.push((*m, with_all_params(p, *m, &std::iter::once(of).chain(t.args.iter().copied()).collect::<Vec<_>>()))),
                }
            }
            self.of_bounds(&i.generics.bounds, own);
            let all: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
            for (name, promise) in &tr.promises {
                let made = Ty::new(TyKind::Assoc { of, trait_: t.def, args: t.args, name: *name });
                self.of_trait(TraitRef { def: promise.def, args: subst_tys(promise.args, &all) }, made);
            }
        }
    }
    fn step(&mut self, b: &Body, e: ExprId, hidden: &mut Vec<Hidden>) {
        match b.exprs[e].kind {
            ExprKind::Call { callee, .. } => self.call(callee),
            ExprKind::FnItem(def, args) => self.call(callee_of(self.p, def, args)),
            ExprKind::Coerce(Coercion::Boxed | Coercion::Behind, a) => {
                let (from, to) = (b.exprs[a].ty, b.exprs[e].ty);
                hidden.extend(hidden_by(self.p, from, to));
                self.coercion(from, to);
            }
            _ => {}
        }
    }
    fn coercion(&mut self, from: Ty, to: Ty) {
        if let TyKind::Any(ts) = to.kind() {
            let from = crate::shared::content(from);
            for (def, args) in dream_sema::any::parts(ts) {
                self.of_trait(TraitRef { def, args }, from);
            }
        }
    }
}

fn methods_of_impls(p: &Program, method: DefId) -> impl Iterator<Item = DefId> + '_ {
    let (parent, name) = (p.defs[method].parent, p.defs[method].name);
    p.impls_of_trait.get(&parent).into_iter().flatten().filter_map(move |i| p.impls[i].methods.get(&name).copied())
}
fn with_what_is_chosen_elsewhere(p: &Program, m: DefId, own: Tys) -> Tys {
    let of_the_impl = p.impls.get(&p.defs[m].parent).map_or(0, |i| i.generics.params.len());
    intern_tys(&std::iter::repeat_n(CHOSEN_ELSEWHERE, of_the_impl).chain(own.iter().copied()).collect::<Vec<_>>())
}
fn with_all_params(p: &Program, method: DefId, known: &[Ty]) -> Tys {
    filled(p, method, known, CHOSEN_ELSEWHERE)
}
fn filled(p: &Program, method: DefId, known: &[Ty], other: Ty) -> Tys {
    let count = p.fns.get(&method).map_or(0, |s| s.generics.params.len());
    let others = std::iter::repeat_n(other, count.saturating_sub(known.len()));
    intern_tys(&known.iter().copied().chain(others).collect::<Vec<_>>())
}
fn is_chosen_elsewhere(t: Ty, args: Tys) -> bool {
    !t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if args.get(i as usize).is_some_and(|a| *a != CHOSEN_ELSEWHERE)))
}
pub fn callee_of(p: &Program, def: DefId, args: Tys) -> Callee {
    if p.traits.contains_key(&p.defs[def].parent) && !args.is_empty() { Callee::Trait { method: def, self_ty: args[0], args } } else { Callee::Fn { def, args } }
}

impl Flows<'_> {
    pub fn hides(&self, p: &Program, def: DefId) -> Arc<Hides> {
        if let Some(known) = self.known_to_hide(def) {
            return known;
        }
        let (found, reads) = tracked(|| self.find_hidden(p, def));
        let found = Arc::new(found);
        self.set_hides(def, found.clone(), reads);
        found
    }
    fn that_hide(&self, p: &Program, method: DefId) -> Arc<[DefId]> {
        self.that_hide.ask(method, || {
            let hides = |m: &DefId| p.fns.get(m).is_some_and(|s| s.generics.bounds.iter().any(|b| has_types(p, b.trait_.def))) && {
                let found = self.hides(p, *m);
                found.is_lost.is_some() || !found.types.is_empty()
            };
            note(Read::around(p.defs[method].parent));
            methods_of_impls(p, method).filter(hides).collect()
        })
    }
    fn find_hidden(&self, p: &Program, root: DefId) -> Hides {
        let mut out = Hides::default();
        let Some(sig) = p.fns.get(&root).filter(|s| s.generics.bounds.iter().any(|b| has_types(p, b.trait_.def))) else { return out };
        let bounds = &sig.generics.bounds;
        let own: Vec<Ty> = sig.generics.params.iter().enumerate().map(|(i, q)| Ty::param(i as u32, q.name)).collect();
        let mut work = vec![(root, intern_tys(&own), 0)];
        let mut seen: FxHashSet<(DefId, Tys)> = work.iter().map(|x| (x.0, x.1)).collect();
        let mut next = 0;
        while let Some((def, args, steps)) = work.get(next).copied() {
            next += 1;
            let Some(b) = self.bodies.body(def) else { continue };
            let mut inner = Search { only_open: true, ..Search::new(p, p.bounds_of(def)) };
            let mut hidden = vec![];
            for (e, _) in b.exprs.iter_enumerated() {
                inner.step(b, e, &mut hidden);
            }
            for h in hidden {
                for ty in open_parts(p, bounds, h.ty.subst(args)) {
                    if ty.any(&mut |t| t == anything()) {
                        out.is_lost = own.first().copied();
                        return out;
                    }
                    if !out.types.iter().any(|x| x.ty == ty) {
                        out.types.push(Hidden { ty, any: h.any.subst(args) });
                    }
                }
            }
            let others: Vec<(DefId, Tys)> = inner.methods_not_followed().into_iter().map(|m| (m, filled(p, m, &[], anything()))).collect();
            for (g, given) in inner.calls {
                let given = intern_tys(&given.iter().map(|t| normalize_in(p, bounds, t.subst(args))).collect::<Vec<_>>());
                if given.iter().any(|t| t.has(flags::PARAM)) && seen.insert((g, given)) {
                    if work.len() == MOST_FUNCTIONS || steps == MOST_STEPS {
                        out.is_lost = own.first().copied();
                        return out;
                    }
                    work.push((g, given, steps + 1));
                }
            }
            work.extend(others.into_iter().filter(|x| seen.insert(*x)).map(|(g, given)| (g, given, steps + 1)));
        }
        out
    }
}

impl Checker<'_> {
    fn asks_its_callers(&self) -> bool {
        let parent = self.p.defs[self.def].parent;
        self.p.impls.get(&parent).is_none_or(|i| match i.of {
            ImplOf::Inherent => true,
            ImplOf::Trait(t) => !self.p.is_std(t.def),
            ImplOf::Service(..) => false,
        })
    }
    pub fn is_shared_with_others(&mut self, t: Ty) -> u32 {
        const SHARES: u32 = props::REFS | props::RAW | props::SHARED | props::CHANNELS;
        if t.has(flags::ERROR) {
            return SHARES;
        }
        if !t.has(flags::PARAM) {
            return self.props(t) & SHARES;
        }
        let bounds = self.p.bounds_of(self.def);
        if !self.asks_its_callers() && !open_parts(self.p, bounds, t).is_empty() {
            return SHARES;
        }
        self.hollow.get_or_insert_with(|| Props::hollow(bounds.to_vec())).of(self.p, t) & SHARES
    }
    pub fn check_what_a_call_hides(&mut self, callee: Callee, span: Span) {
        let mut search = Search::new(self.p, self.p.bounds_of(self.def));
        search.call(callee);
        self.check_hidden_types(search, span);
    }
    pub fn check_what_an_object_hides(&mut self, from: Ty, to: Ty, span: Span) {
        let mut search = Search::new(self.p, self.p.bounds_of(self.def));
        search.coercion(from, to);
        self.check_hidden_types(search, span);
    }
    fn check_hidden_types(&mut self, search: Search<'_>, span: Span) {
        if !self.reach {
            return;
        }
        for def in search.methods_not_followed() {
            let hides = self.flows.hides(self.p, def);
            if hides.is_lost.is_some() || !hides.types.is_empty() {
                let d = Diag::error("E0505", span, format!("what `{}` hides behind an object cannot be followed for all types that this leads to", self.p.defs[def].name));
                self.diags.push(d.note("an associated type leads to ever more types; give one that ends"));
                return;
            }
        }
        let of_each = search.of_each.iter().flat_map(|(method, own)| {
            let p = self.p;
            self.flows.that_hide(p, *method).to_vec().into_iter().map(move |m| (m, with_what_is_chosen_elsewhere(p, m, own)))
        });
        let calls: Vec<(DefId, Tys)> = search.calls.into_iter().chain(of_each).collect();
        for (def, args) in calls {
            if !self.may_choose_what_is_shared(def, args) {
                continue;
            }
            let hides = self.flows.hides(self.p, def);
            if let Some(t) = hides.is_lost {
                let d = Diag::error("E0505", span, format!("what `{}` hides behind an object cannot be followed for `{}`", self.p.defs[def].name, self.p.ty_str(t.subst(args))));
                self.diags.push(d.note("it leads to ever more functions or ever larger types"));
                return;
            }
            for h in hides.types.iter().filter(|h| !is_chosen_elsewhere(h.ty, args)) {
                let ty = normalize_in(self.p, self.p.bounds_of(self.def), h.ty.subst(args));
                let any = h.any.subst(args);
                if self.is_shared_with_others(ty) & !self.props(any) != 0 {
                    let d = Diag::error("E0505", span, format!("`{}` may put `{}` behind `{}`", self.p.defs[def].name, self.p.ty_str(ty), self.p.ty_str(any)));
                    self.diags.push(self.hides_nothing(d, any));
                    return;
                }
            }
        }
    }
    fn may_choose_what_is_shared(&mut self, def: DefId, args: Tys) -> bool {
        let p = self.p;
        let Some(sig) = p.fns.get(&def) else { return false };
        let env = p.bounds_of(self.def);
        let (mut work, mut next) = (vec![], 0);
        for b in &sig.generics.bounds {
            if has_types(p, b.trait_.def) {
                work.push((TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, args) }, b.ty.subst(args)));
            }
        }
        while let Some((t, of)) = work.get(next).copied() {
            next += 1;
            if next > MOST_TYPES {
                return true;
            }
            for t in with_supers(p, of, t) {
                let Some(tr) = p.traits.get(&t.def) else { continue };
                let all: Vec<Ty> = std::iter::once(of).chain(t.args.iter().copied()).collect();
                for name in &tr.assoc {
                    let made = normalize_in(p, env, Ty::new(TyKind::Assoc { of, trait_: t.def, args: t.args, name: *name }));
                    if self.is_shared_with_others(made) != 0 {
                        return true;
                    }
                    for (_, promise) in tr.promises.iter().filter(|x| x.0 == *name) {
                        let more = (TraitRef { def: promise.def, args: subst_tys(promise.args, &all) }, made);
                        if has_types(p, promise.def) && !work.contains(&more) {
                            work.push(more);
                        }
                    }
                }
            }
        }
        false
    }
}
