use crate::flow::{self, Flows};
use crate::later::{Later, Runs, bodies_behind};
use crate::reach::{Found, Ways, reach};
use crate::regions::Homes;
use crate::unseen::{asks_every_body, bodies_of};
use dream_base::{BitSet, FxHashMap, FxHashSet, sym};
use dream_sema::resolve;
use dream_thir::*;

pub fn may_run_later(p: &Program, flows: &Flows, callee: Callee, param: usize) -> Later {
    match callee {
        Callee::Fn { def, args } => {
            let is_dispatched = p.traits.contains_key(&p.defs[def].parent);
            match args.first().filter(|t| is_dispatched && !is_known(p, **t)) {
                Some(t) => by_its_bodies(p, flows, def, *t, param),
                None if is_dispatched && args.is_empty() => Later::Yes,
                None => of_a_function(p, flows, def, param),
            }
        }
        Callee::Trait { method, self_ty, .. } if is_known(p, self_ty) && p.is_std(method) => if p.sig(method).keeps { Later::Yes } else { Later::No },
        Callee::Trait { method, self_ty, .. } => by_its_bodies(p, flows, method, self_ty, param),
        Callee::Service { method, .. } if p.defs[p.defs[method].parent].sealed && p.is_std(method) && !flows.is_announced(p, method) => Later::No,
        Callee::Service { .. } | Callee::Value(_) => Later::Yes,
    }
}

fn of_a_function(p: &Program, flows: &Flows, def: DefId, param: usize) -> Later {
    let s = p.sig(def);
    let given = s.params.get(param).map(|q| q.ty);
    if given.is_some_and(|t| flow::callback_type(t, &s.generics).is_some() && (p.is_std(def) || matches!(t.erase_views().kind(), TyKind::Param(..)))) {
        return flows.later.ask((Runs::By(def), param as u32), || flows.when_over(p, def, param));
    }
    let as_told = |is_kept| if is_kept { Later::Yes } else { Later::No };
    if p.is_std(def) {
        return as_told(flows.is_announced(p, def));
    }
    as_told(reach(&mut WhatStartsIt { p, flows }, Runs::By(def)))
}

fn by_its_bodies(p: &Program, flows: &Flows, method: DefId, of: Ty, param: usize) -> Later {
    if flows.is_announced(p, method) {
        return Later::Yes;
    }
    let has_a_body = |d: &DefId| *d != method || flows.bodies.body(*d).is_some();
    let ask = || bodies_of(p, method, Some(of)).into_iter().filter(has_a_body).fold(Later::No, |all, d| all.or(of_a_function(p, flows, d, param)));
    if asks_every_body(p, of) { flows.later.ask((Runs::ByEach(method), param as u32), ask) } else { ask() }
}

fn is_known(p: &Program, t: Ty) -> bool {
    match t.erase_views().kind() {
        TyKind::Adt(d, _) => p.is_std(d),
        TyKind::Any(_) => false,
        _ => true,
    }
}

struct WhatStartsIt<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
}
impl Ways for WhatStartsIt<'_, '_> {
    type Node = Runs;
    type Value = bool;
    fn known(&self, node: Runs) -> Option<Found<bool>> {
        self.flows.known_to_start(node)
    }
    fn keep(&self, node: Runs, found: Found<bool>) {
        self.flows.set_to_start(node, found);
    }
    fn steps(&mut self, node: Runs) -> (bool, Vec<Runs>) {
        let to = match node {
            Runs::By(d) => hands_on(self.p, self.flows, d),
            Runs::ByEach(method) => Some(bodies_of(self.p, method, None).into_iter().map(Runs::By).collect()),
        };
        to.map_or_else(|| (true, vec![]), |to| (false, to))
    }
    fn with(one: bool, other: bool) -> bool {
        one | other
    }
    fn is_all(found: bool) -> bool {
        found
    }
}

fn hands_on(p: &Program, flows: &Flows, d: DefId) -> Option<Vec<Runs>> {
    let body = flows.bodies.body(d);
    let is_only_said = p.traits.contains_key(&p.defs[d].parent) && body.is_none();
    if p.is_std(d) || is_only_said {
        return (!flows.is_announced(p, d)).then(Vec::new);
    }
    let s = p.sig(d);
    if s.c.is_some() || s.keeps || p.defs[d].raw || p.is_trusted(d) {
        return None;
    }
    let Some(b) = body else { return p.left_out.contains(&d).then(Vec::new) };
    let within = Outlive { p, flows, def: d, b };
    let mut held = Held { of: &within, known: FxHashMap::default() };
    let (mut to, mut seen) = (vec![], FxHashSet::default());
    let behind = |def: DefId, args: Tys| match args.first() {
        Some(t) if p.traits.contains_key(&p.defs[def].parent) => bodies_behind(p, def, Some(*t)),
        _ => vec![Runs::By(def)],
    };
    for x in b.exprs.raw.iter() {
        let more = match x.kind {
            ExprKind::FnItem(def, args) => behind(def, args),
            ExprKind::Call { callee, args, .. } => {
                let mut may_hold = b.args[args].iter().enumerate().filter(|(_, a)| a.mode != Mode::Move && held.may_hold(b.exprs[a.value].ty)).map(|(i, _)| i);
                match callee {
                    Callee::Fn { def, args } if !p.is_std(def) => may_hold.next().map_or_else(Vec::new, |_| behind(def, args)),
                    Callee::Trait { method, self_ty, .. } if !is_known(p, self_ty) || !p.is_std(method) => match may_hold.next() {
                        Some(_) if p.sig(method).keeps => return None,
                        Some(_) => bodies_behind(p, method, Some(self_ty)),
                        None => vec![],
                    },
                    _ if may_hold.any(|i| may_run_later(p, flows, callee, i).may_be()) => return None,
                    _ => vec![],
                }
            }
            _ => continue,
        };
        to.extend(more.into_iter().filter(|n| seen.insert(*n)));
    }
    Some(to)
}

pub fn ends_with_a_scope(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    if matches!(callee, Callee::Service { method, .. } if p.lang.get("Io.spawn") == Some(method)) {
        return param == 0;
    }
    let Callee::Fn { def, .. } = callee else { return false };
    let s = p.sig(def);
    let is_run = |q: &Param| q.mode == Mode::Read && flow::callback_type(q.ty, &s.generics).is_some_and(|f| !f.kind.is_owned());
    let is_scope = |t: Ty| t.any(&mut |x| crate::beside::is_scope(p, x));
    let mut scopes = s.params.iter().filter(|q| is_scope(q.ty));
    let has_one = scopes.next().is_some_and(|q| q.mode == Mode::Mut && crate::beside::is_scope(p, q.ty.erase_views())) && scopes.next().is_none();
    has_one && s.params.get(param).is_some_and(is_run) && may_run_later(p, flows, callee, param) == crate::later::Later::WithAScope
}

struct Held<'o, 'a, 'f> {
    of: &'o Outlive<'a, 'f>,
    known: FxHashMap<Ty, Vec<Ty>>,
}

impl Held<'_, '_, '_> {
    fn within(&mut self, t: Ty) -> &[Ty] {
        let of = self.of;
        self.known.entry(t).or_insert_with(|| of.held_in(t))
    }
    fn may_hold(&mut self, t: Ty) -> bool {
        t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Opaque(..) | TyKind::Any(_))) || !self.within(t).is_empty()
    }
    fn handed_in(&mut self, t: Ty) -> Vec<Ty> {
        let all = self.within(t).to_vec();
        if all.is_empty() {
            return all;
        }
        match t.erase_views().kind() {
            TyKind::Adt(_, args) if crate::beside::is_scope(self.of.p, t.erase_views()) => args.iter().flat_map(|t| self.within(*t).to_vec()).collect(),
            _ => all,
        }
    }
    fn holds(&mut self, t: Ty, some: &[Ty]) -> bool {
        !some.is_empty() && self.within(t).iter().any(|h| some.contains(h))
    }
    fn takes_all(&mut self, e: ExprId) -> bool {
        let b = self.of.b;
        let ExprKind::Closure(c) = b.exprs[e].kind else { return false };
        b.closures[c].moves || b.closures[c].captures.iter().all(|q| q.mode == Mode::Move || self.within(b.locals[q.local].ty).is_empty())
    }
    fn later(&mut self, is_left_out: impl Fn(ExprId) -> bool) -> Vec<Ty> {
        let of = self.of;
        let mut later = vec![];
        for x in of.b.exprs.raw.iter() {
            let ExprKind::Call { callee, args, .. } = x.kind else { continue };
            for (i, a) in of.b.args[args].iter().enumerate().filter(|(_, a)| a.mode != Mode::Move && !is_left_out(a.value)) {
                let mut held = self.handed_in(of.b.exprs[a.value].ty);
                if held.is_empty() || self.takes_all(a.value) && ends_with_a_scope(of.p, of.flows, callee, i) {
                    continue;
                }
                of.root(a.value).into_iter().for_each(|l| held.extend(self.handed_in(of.b.locals[l].ty)));
                held.retain(|t| !later.contains(t));
                if !held.is_empty() && may_run_later(of.p, of.flows, callee, i).may_be() {
                    later.extend(held);
                }
            }
        }
        later
    }
}

pub fn runs_in_a_box(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Fn(f) if f.kind.is_owned())
}

pub struct Outlive<'a, 'f> {
    pub p: &'a Program,
    pub flows: &'a Flows<'f>,
    pub def: DefId,
    pub b: &'a Body,
}

impl Outlive<'_, '_> {
    pub fn given_to_a_scope(&self) -> Vec<ExprId> {
        let mut given = vec![];
        if !self.b.closures.iter().any(|c| self.is_a_whole(c)) && !self.b.locals.iter().any(|l| runs_in_a_box(l.ty)) {
            return given;
        }
        for x in self.b.exprs.raw.iter() {
            let ExprKind::Call { callee, args, .. } = x.kind else { continue };
            for (i, a) in self.b.args[args].iter().enumerate().filter(|(_, a)| a.mode == Mode::Read && self.is_named_whole(a.value)) {
                if ends_with_a_scope(self.p, self.flows, callee, i) {
                    given.push(a.value);
                }
            }
        }
        self.without_what_another_gets(given)
    }
    pub fn over_where_they_begin(&self) -> BitSet {
        let mut over = BitSet::default();
        if !self.b.closures.iter().any(|c| self.is_a_whole(c)) {
            return over;
        }
        let mut walked = BitSet::default();
        for x in self.b.exprs.raw.iter() {
            match x.kind {
                ExprKind::For { iter, .. } => self.walk_to_its_begin(iter, &mut over, &mut walked),
                ExprKind::Call { callee, args, .. } if !x.ty.any(&mut |t| matches!(t.kind(), TyKind::Opaque(..) | TyKind::Closure(..))) && self.is_of_iterators(callee) => {
                    self.b.args[args].iter().for_each(|a| self.walk_to_its_begin(a.value, &mut over, &mut walked));
                }
                _ => {}
            }
        }
        let lets = self.b.stmts.raw.iter().rev().filter_map(|s| match s.kind {
            StmtKind::Let { pat, init, .. } if init.is_some() => Some((pat, init)),
            _ => None,
        });
        for (pat, init) in lets {
            if let PatKind::Bind { local, sub: PatId::NONE } = self.b.pats[pat].kind
                && matches!(self.b.exprs[init].ty.kind(), TyKind::Opaque(..))
                && self.b.exprs.iter_enumerated().all(|(e, x)| !matches!(x.kind, ExprKind::Local(l) if l == local) || walked.contains(e.0 as usize))
            {
                self.walk_to_its_begin(init, &mut over, &mut walked);
            }
        }
        over
    }
    fn is_of_iterators(&self, callee: Callee) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return false };
        self.p.is_std(def) && self.p.lang.items.get(&sym::ITER) == Some(&self.p.defs[def].parent)
    }
    fn walk_to_its_begin(&self, e: ExprId, over: &mut BitSet, walked: &mut BitSet) {
        match self.b.exprs[e].kind {
            ExprKind::Local(_) => _ = walked.insert(e.0 as usize),
            ExprKind::Coerce(_, x) => self.walk_to_its_begin(x, over, walked),
            ExprKind::Call { callee, args, .. } if matches!(self.b.exprs[e].ty.kind(), TyKind::Opaque(..)) => {
                for (i, a) in self.b.args[args].iter().enumerate() {
                    if let ExprKind::Closure(c) = self.b.exprs[a.value].kind
                        && a.mode == Mode::Read
                        && may_run_later(self.p, self.flows, callee, i) == Later::InTheResult
                    {
                        over.insert(c.0 as usize);
                    } else if a.mode == Mode::Move && self.is_of_iterators(callee) {
                        self.walk_to_its_begin(a.value, over, walked);
                    }
                }
            }
            _ => {}
        }
    }
    fn is_a_whole(&self, c: &Closure) -> bool {
        c.moves && c.captures.iter().any(|q| q.mode == Mode::Move && !q.ghost && !resolve::is_copy_in(self.p, self.p.bounds_of(self.def), self.b.locals[q.local].ty))
    }
    fn is_named_whole(&self, mut e: ExprId) -> bool {
        if runs_in_a_box(self.b.exprs[e].ty) {
            return self.is_an_owner(e);
        }
        let TyKind::Closure(d, c, _) = self.b.exprs[e].ty.kind() else { return false };
        if d != self.def || !self.b.closures.raw.get(c as usize).is_some_and(|c| self.is_a_whole(c)) {
            return false;
        }
        while let ExprKind::Field(x, _) = self.b.exprs[e].kind {
            e = x;
        }
        self.is_an_owner(e)
    }
    fn is_an_owner(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].kind, ExprKind::Local(l) if matches!(self.b.locals[l].kind, LocalKind::Var | LocalKind::Param(Mode::Move)))
    }
    pub fn keep_in(&self, homes: &mut Homes) {
        let mut held = Held { of: self, known: FxHashMap::default() };
        let later = held.later(|e| homes.goes_with_a_task(e) || matches!(self.b.exprs[e].kind, ExprKind::Closure(c) if homes.is_over_where_it_begins(c)));
        if later.is_empty() {
            return;
        }
        self.b.locals.iter_enumerated().filter(|(_, l)| held.holds(l.ty, &later)).for_each(|(l, _)| homes.stays(l));
        self.b.exprs.iter_enumerated().filter(|(_, x)| held.holds(x.ty, &later)).for_each(|(e, _)| homes.stays_unnamed(e));
    }
    pub fn without_what_another_gets(&self, mut given: Vec<ExprId>) -> Vec<ExprId> {
        let mut held = Held { of: self, known: FxHashMap::default() };
        let mut before = 0;
        while before != given.len() {
            before = given.len();
            let later = held.later(|e| given.contains(&e));
            given.retain(|e| !held.holds(self.b.exprs[*e].ty, &later));
        }
        given
    }
    fn held_in(&self, t: Ty) -> Vec<Ty> {
        let mut held = self.functions_in(t).to_vec();
        let mut next = 0;
        while let Some(t) = held.get(next).copied() {
            next += 1;
            if let TyKind::Closure(of, c, _) = t.kind()
                && of == self.def
                && let Some(c) = self.b.closures.raw.get(c as usize)
            {
                for q in c.captures.iter().filter(|q| q.mode == Mode::Move) {
                    let more: Vec<Ty> = self.functions_in(self.b.locals[q.local].ty).iter().copied().filter(|t| !held.contains(t)).collect();
                    held.extend(more);
                }
            }
        }
        held.retain(|t| !matches!(t.kind(), TyKind::Param(..)) || self.p.fns.get(&self.def).is_none_or(|s| flow::callback_type(*t, &s.generics).is_some()));
        held
    }
    fn functions_in(&self, t: Ty) -> Tys {
        if t.has_no_parts() {
            return &[];
        }
        reach(&mut FunctionsIn { p: self.p, flows: self.flows }, t)
    }
    fn root(&self, mut e: ExprId) -> Option<LocalId> {
        loop {
            e = match self.b.exprs[e].kind {
                ExprKind::Local(l) => return Some(l),
                ExprKind::Field(x, _) | ExprKind::Coerce(_, x) => x,
                ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => x,
                _ => return None,
            }
        }
    }
}

struct FunctionsIn<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
}
impl Ways for FunctionsIn<'_, '_> {
    type Node = Ty;
    type Value = Tys;
    fn known(&self, node: Ty) -> Option<Found<Tys>> {
        self.flows.known_functions_in(node)
    }
    fn keep(&self, node: Ty, found: Found<Tys>) {
        self.flows.set_functions_in(node, found);
    }
    fn steps(&mut self, t: Ty) -> (Tys, Vec<Ty>) {
        let is_one = match t.kind() {
            TyKind::Closure(..) | TyKind::Param(..) => true,
            TyKind::Fn(f) => f.kind.is_owned(),
            _ => false,
        };
        if is_one {
            return (intern_tys(&[t]), vec![]);
        }
        let mut to = vec![];
        let mut seen = FxHashSet::default();
        let mut add = |t: Ty| if seen.insert(t) { to.push(t) };
        t.any_part(&mut |x| {
            add(x);
            false
        });
        if let TyKind::Adt(d, args) = t.kind() {
            let fields = self.p.adts.get(&d).into_iter().flat_map(|a| a.variants.iter().flat_map(|v| &v.fields));
            fields.for_each(|f| add(resolve::normalize(self.p, f.ty.subst(args))));
        }
        (&[], to)
    }
    fn with(one: Tys, other: Tys) -> Tys {
        if other.iter().all(|t| one.contains(t)) {
            return one;
        }
        let mut all: Vec<Ty> = one.iter().chain(other).copied().collect();
        all.sort_unstable();
        all.dedup();
        intern_tys(&all)
    }
    fn is_all(_: Tys) -> bool {
        false
    }
}
