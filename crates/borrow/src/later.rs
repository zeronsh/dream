use crate::beside::{Walk, is_scope, starts_in_a_scope};
use crate::flow::{self, Flows};
use crate::props;
use crate::reach::{Found, Ways, reach};
use crate::unseen::{asks_every_body, bodies_of};
use dream_base::FxHashSet;
use dream_thir::reads::tracked;
use dream_thir::*;
use std::sync::Arc;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Later {
    No,
    InTheResult,
    WithAScope,
    Yes,
}

impl Later {
    pub fn may_be(self) -> bool {
        matches!(self, Later::Yes | Later::WithAScope)
    }
    pub fn or(self, other: Later) -> Later {
        match (self, other) {
            (Later::No, x) | (x, Later::No) => x,
            (a, b) if a == b => a,
            _ => Later::Yes,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Runs {
    By(DefId),
    ByEach(DefId),
}
impl Runs {
    pub fn place(self) -> (usize, usize) {
        match self {
            Runs::By(d) => (0, d.0 as usize),
            Runs::ByEach(d) => (1, d.0 as usize),
        }
    }
}

#[derive(Clone, Copy, Default)]
pub struct Reach {
    is_kept: bool,
    with_a_scope: bool,
}
impl Reach {
    const KEPT: Reach = Reach { is_kept: true, with_a_scope: false };
    fn and(self, other: Reach) -> Reach {
        Reach { is_kept: self.is_kept | other.is_kept, with_a_scope: self.with_a_scope | other.with_a_scope }
    }
}

#[derive(Default)]
pub struct Steps {
    own: Reach,
    to: Vec<Runs>,
}

pub(crate) fn bodies_behind(p: &Program, method: DefId, of: Option<Ty>) -> Vec<Runs> {
    match of {
        Some(t) if !asks_every_body(p, t) => bodies_of(p, method, of).into_iter().map(Runs::By).collect(),
        _ => vec![Runs::ByEach(method)],
    }
}

struct WhatRunsIt<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
}
impl Ways for WhatRunsIt<'_, '_> {
    type Node = Runs;
    type Value = Reach;
    fn known(&self, node: Runs) -> Option<Found<Reach>> {
        self.flows.known_reach(node)
    }
    fn keep(&self, node: Runs, found: Found<Reach>) {
        self.flows.set_reach(node, found);
    }
    fn steps(&mut self, node: Runs) -> (Reach, Vec<Runs>) {
        let steps = self.flows.steps(self.p, node);
        (steps.own, steps.to.clone())
    }
    fn with(one: Reach, other: Reach) -> Reach {
        one.and(other)
    }
    fn is_all(found: Reach) -> bool {
        found.is_kept
    }
}

impl Flows<'_> {
    pub fn when_over(&self, p: &Program, def: DefId, param: usize) -> Later {
        let of = p.sig(def);
        let is_in_the_result = hands_it_out(of);
        let Reach { is_kept, with_a_scope } = if is_in_the_result { self.reach_of_what_it_gives(p, def) } else { reach(&mut WhatRunsIt { p, flows: self }, Runs::By(def)) };
        if is_kept {
            return Later::Yes;
        }
        let is_shown = match of.params.get(param).map(|q| q.ty.erase_views().kind()) {
            Some(TyKind::Param(k, _)) => {
                let shows = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i == k));
                shows(of.ret) && !is_in_the_result || of.params.iter().enumerate().any(|(i, q)| i != param && shows(q.ty))
            }
            _ => !p.is_std(def),
        };
        match is_shown {
            true => Later::Yes,
            false if with_a_scope && !self.has_only_own_scopes(p, of) => if is_in_the_result { Later::Yes } else { Later::WithAScope },
            false if is_in_the_result => Later::InTheResult,
            false => Later::No,
        }
    }
    fn reach_of_what_it_gives(&self, p: &Program, def: DefId) -> Reach {
        let own = self.look_within(p, def);
        let mut found = own.own;
        let mut open = own.to.clone();
        let mut seen: FxHashSet<Runs> = open.iter().copied().chain([Runs::By(def)]).collect();
        while let Some(next) = open.pop().filter(|_| !found.is_kept) {
            let steps = self.steps(p, next);
            found = found.and(steps.own);
            open.extend(steps.to.iter().copied().filter(|n| seen.insert(*n)));
        }
        found
    }
    fn steps(&self, p: &Program, of: Runs) -> Arc<Steps> {
        if let Some(known) = self.known_steps(of) {
            return known;
        }
        let (steps, reads) = tracked(|| Arc::new(match of {
            Runs::By(d) if hands_it_out(p.sig(d)) && !starts_in_a_scope(p, d) => Steps { own: Reach::KEPT, to: vec![] },
            Runs::By(d) => self.look_within(p, d),
            Runs::ByEach(method) => Steps { own: Reach::default(), to: bodies_of(p, method, None).into_iter().map(Runs::By).collect() },
        }));
        self.set_steps(of, steps.clone(), reads);
        steps
    }
    fn look_within(&self, p: &Program, d: DefId) -> Steps {
        let kept = || Steps { own: Reach::KEPT, to: vec![] };
        if starts_in_a_scope(p, d) {
            return Steps { own: Reach { is_kept: false, with_a_scope: true }, to: vec![] };
        }
        let s = p.sig(d);
        let parent = p.defs[d].parent;
        let is_only_said = p.traits.contains_key(&parent) && self.bodies.body(d).is_none();
        if s.keeps || s.c.is_some() || p.defs[d].raw || p.services.contains_key(&parent) {
            return kept();
        }
        if p.is_std(d) || is_only_said {
            return Steps::default();
        }
        let body = self.bodies.body(d);
        if body.is_none() && p.left_out.contains(&d) {
            return Steps::default();
        }
        let Some(b) = body.filter(|_| !p.is_trusted(d)) else { return kept() };
        self.what_runs_it(p, d, b).map_or_else(kept, |to| Steps { own: Reach::default(), to })
    }
    fn what_runs_it(&self, p: &Program, def: DefId, b: &Body) -> Option<Vec<Runs>> {
        let sig = p.sig(def);
        let is_callback = |k: u32| flow::callback_type(Ty::param(k, sig.generics.params[k as usize].name), &sig.generics).is_some();
        let mut seen = FxHashSet::default();
        let mut out = vec![];
        for x in b.exprs.raw.iter() {
            let (args, method, of) = match x.kind {
                ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) => (args, Some(def), args.first().copied().filter(|_| p.traits.contains_key(&p.defs[def].parent))),
                ExprKind::Call { callee: Callee::Trait { method, self_ty, args }, .. } => (args, Some(method).filter(|m| !p.sig(*m).keeps), Some(self_ty)),
                ExprKind::Call { callee: Callee::Service { method, .. }, .. } if p.defs[p.defs[method].parent].sealed && p.is_std(method) && !self.is_announced(p, method) => continue,
                ExprKind::Call { callee: Callee::Service { args, .. }, .. } => (args, None, None),
                _ => continue,
            };
            let mut own = vec![];
            args.iter().for_each(|t| Walk::new(b, def).params_in(*t, &mut own));
            if !own.into_iter().any(is_callback) {
                continue;
            }
            let to = match of {
                Some(t) => bodies_behind(p, method?, Some(t)),
                None => vec![Runs::By(method?)],
            };
            if to.is_empty() {
                return None;
            }
            let ends_here = |n: &Runs| matches!(n, Runs::By(d) if starts_in_a_scope(p, *d)) && self.has_only_own_scopes(p, sig);
            out.extend(to.into_iter().filter(|n| seen.insert(*n) && !ends_here(n)));
        }
        Some(out)
    }
    fn has_only_own_scopes(&self, p: &Program, sig: &FnSig) -> bool {
        const NOT_KNOWN: u32 = props::TASKS | props::TASKS_BEHIND | props::MAY_BE_TASKS | props::CONFINED;
        let is_bound = |k: usize| sig.generics.bounds.iter().any(|b| b.ty.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i as usize == k)));
        let as_known = |(k, g): (usize, &GenericParam)| if g.kind == GenericKind::Type && !is_bound(k) { Ty::UNIT } else { Ty::param(k as u32, g.name) };
        let known: Vec<Ty> = sig.generics.params.iter().enumerate().map(as_known).collect();
        self.apart(|shared| {
            let mut brings_none = |t: Ty| shared.props.of(p, t) & NOT_KNOWN == 0 && !t.any(&mut |x| is_scope(p, x) || matches!(x.kind(), TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Fn(..)));
            let is_of_std = |t: &Ty| matches!(t.kind(), TyKind::Service(d, _) if p.is_std(d));
            sig.needs.iter().all(is_of_std)
                && sig.params.iter().all(|q| match flow::callback_type(q.ty, &sig.generics) {
                    Some(f) => brings_none(f.ret.subst(&known)) && f.fails.iter().all(|t| brings_none(t.subst(&known))) && f.needs.iter().all(is_of_std),
                    None => brings_none(q.ty.subst(&known)),
                })
        })
    }
}

fn hands_it_out(s: &FnSig) -> bool {
    s.generator.is_some() || s.ret.has(flags::OPAQUE)
}
