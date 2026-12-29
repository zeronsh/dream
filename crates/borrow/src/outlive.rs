use crate::beside::{Later, bodies_behind};
use crate::flow::{self, Flows};
use crate::regions::Homes;
use crate::unseen::bodies_of;
use dream_base::{BitSet, FxHashMap};
use dream_base::sym;
use dream_sema::resolve;
use dream_thir::*;

const MOST_TYPES: usize = 256;

const MOST_FUNCTIONS: usize = 64;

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
        return flows.when_over(p, def, param);
    }
    if if p.is_std(def) { flows.is_announced(p, def) } else { starts_what_it_gets(p, flows, def, param) } { Later::Yes } else { Later::No }
}

fn by_its_bodies(p: &Program, flows: &Flows, method: DefId, of: Ty, param: usize) -> Later {
    if flows.is_announced(p, method) {
        return Later::Yes;
    }
    let has_a_body = |d: &DefId| *d != method || flows.bodies.body(*d).is_some();
    bodies_of(p, method, Some(of)).into_iter().filter(has_a_body).fold(Later::No, |all, d| all.or(of_a_function(p, flows, d, param)))
}

fn is_known(p: &Program, t: Ty) -> bool {
    match t.erase_views().kind() {
        TyKind::Adt(d, _) => p.is_std(d),
        TyKind::Any(_) => false,
        _ => true,
    }
}

fn starts_what_it_gets(p: &Program, flows: &Flows, def: DefId, param: usize) -> bool {
    let mut open = vec![(def, param)];
    let mut next = 0;
    while let Some((d, param)) = open.get(next).copied() {
        next += 1;
        let s = p.sig(d);
        if next > MOST_FUNCTIONS || s.c.is_some() || s.keeps || p.defs[d].raw || p.is_trusted(d) {
            return true;
        }
        let (Some(b), Some(of)) = (flows.bodies.body(d), s.params.get(param)) else { return true };
        let within = Outlive { p, flows, def: d, b };
        let brought = within.runs_from(of.ty);
        if brought == Runs::default() {
            continue;
        }
        for x in b.exprs.raw.iter() {
            let (callee, args) = match x.kind {
                ExprKind::Call { callee, args, .. } => (callee, &b.args[args]),
                ExprKind::FnItem(def, args) => {
                    if !hand_on(p, flows, bodies_behind(p, def, args), None, &mut open) {
                        return true;
                    }
                    continue;
                }
                _ => continue,
            };
            for (i, _) in args.iter().enumerate().filter(|(_, a)| a.mode != Mode::Move && within.may_carry(b.exprs[a.value].ty, &brought)) {
                let is_handed_on = match callee {
                    Callee::Fn { def, args } if !p.is_std(def) => hand_on(p, flows, bodies_behind(p, def, args), Some(i), &mut open),
                    Callee::Trait { method, self_ty, .. } if !is_known(p, self_ty) || !p.is_std(method) => !p.sig(method).keeps && hand_on(p, flows, bodies_of(p, method, Some(self_ty)), Some(i), &mut open),
                    _ => !may_run_later(p, flows, callee, i).may_be(),
                };
                if !is_handed_on {
                    return true;
                }
            }
        }
    }
    false
}

fn hand_on(p: &Program, flows: &Flows, to: Vec<DefId>, param: Option<usize>, open: &mut Vec<(DefId, usize)>) -> bool {
    for d in to {
        let is_only_said = p.traits.contains_key(&p.defs[d].parent) && flows.bodies.body(d).is_none();
        if p.is_std(d) || is_only_said {
            if flows.is_announced(p, d) {
                return false;
            }
            continue;
        }
        for i in param.map_or(0..p.sig(d).params.len(), |i| i..i + 1) {
            if !open.contains(&(d, i)) {
                open.push((d, i));
            }
        }
    }
    true
}

#[derive(Default, PartialEq)]
struct Runs {
    named: Vec<Ty>,
    holds: bool,
    gives_all: bool,
}
impl Runs {
    fn may_be_all(&mut self) {
        (self.holds, self.gives_all) = (true, true);
    }
}

pub fn ends_with_a_scope(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    if matches!(callee, Callee::Service { method, .. } if p.lang.get("Io.spawn") == Some(method)) {
        return param == 0;
    }
    let Callee::Fn { def, .. } = callee else { return false };
    let s = p.sig(def);
    let is_run = |q: &Param| q.mode == Mode::Read && flow::callback_type(q.ty, &s.generics).is_some_and(|f| f.kind != FnKind::Owned);
    let is_scope = |t: Ty| t.any(&mut |x| crate::beside::is_scope(p, x));
    let mut scopes = s.params.iter().filter(|q| is_scope(q.ty));
    let has_one = scopes.next().is_some_and(|q| q.mode == Mode::Mut && crate::beside::is_scope(p, q.ty.erase_views())) && scopes.next().is_none();
    has_one && s.params.get(param).is_some_and(is_run) && may_run_later(p, flows, callee, param) == crate::beside::Later::WithAScope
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
    fn holds(&mut self, t: Ty, some: &[Ty]) -> bool {
        !some.is_empty() && self.within(t).iter().any(|h| some.contains(h))
    }
    fn later(&mut self, is_left_out: impl Fn(ExprId) -> bool) -> Vec<Ty> {
        let of = self.of;
        let mut later = vec![];
        for x in of.b.exprs.raw.iter() {
            let ExprKind::Call { callee, args, .. } = x.kind else { continue };
            for (i, a) in of.b.args[args].iter().enumerate().filter(|(_, a)| a.mode != Mode::Move && !is_left_out(a.value)) {
                let mut held = self.within(of.b.exprs[a.value].ty).to_vec();
                let takes_all = |e: ExprId| matches!(of.b.exprs[e].kind, ExprKind::Closure(c) if of.b.closures[c].moves);
                if held.is_empty() || takes_all(a.value) && ends_with_a_scope(of.p, of.flows, callee, i) {
                    continue;
                }
                of.root(a.value).into_iter().for_each(|l| held.extend(self.within(of.b.locals[l].ty)));
                held.retain(|t| !later.contains(t));
                if !held.is_empty() && may_run_later(of.p, of.flows, callee, i).may_be() {
                    later.extend(held);
                }
            }
        }
        later
    }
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
        if !self.b.closures.iter().any(|c| self.is_a_whole(c)) {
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
        let TyKind::Closure(d, c, _) = self.b.exprs[e].ty.kind() else { return false };
        if d != self.def || !self.b.closures.raw.get(c as usize).is_some_and(|c| self.is_a_whole(c)) {
            return false;
        }
        while let ExprKind::Field(x, _) = self.b.exprs[e].kind {
            e = x;
        }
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
        let mut held = vec![];
        self.runs_in(t, &mut held, &mut vec![]);
        held
    }
    fn runs_from(&self, t: Ty) -> Runs {
        let mut runs = Runs::default();
        self.walk_runs(t, &mut runs, &mut vec![]);
        runs
    }
    fn may_carry(&self, t: Ty, brought: &Runs) -> bool {
        let runs = self.runs_from(t);
        runs.holds || runs.gives_all || brought.gives_all && !runs.named.is_empty() || runs.named.iter().any(|t| brought.named.contains(t))
    }
    fn walk_runs(&self, t: Ty, out: &mut Runs, open: &mut Vec<Ty>) {
        if open.contains(&t) {
            return;
        }
        open.push(t);
        if open.len() > MOST_TYPES {
            return out.may_be_all();
        }
        let sig = self.p.sig(self.def);
        let has_methods = |b: &Bound| self.p.traits.get(&b.trait_.def).is_none_or(|t| !t.methods.is_empty() || !t.supers.is_empty());
        if t.is_address() {
            return;
        }
        if let Some(ft) = flow::callback_type(t, &sig.generics) {
            out.holds = true;
            ft.fails.iter().for_each(|t| self.walk_runs(*t, out, open));
            let by_a_name = |t: Ty| matches!(t.erase_views().kind(), TyKind::Param(..)) && flow::callback_type(t, &sig.generics).is_none();
            ft.params.iter().filter(|q| q.0 != Mode::Read || !by_a_name(q.1)).for_each(|q| self.walk_runs(q.1, out, open));
            return self.walk_runs(ft.ret, out, open);
        }
        match t.kind() {
            TyKind::Closure(of, c, _) if of == self.def && let Some(c) = self.b.closures.raw.get(c as usize) => {
                c.captures.iter().for_each(|q| self.walk_runs(self.b.locals[q.local].ty, out, open));
            }
            TyKind::Param(i, _) => {
                out.named.push(t);
                out.gives_all |= !matches!(sig.generics.params.get(i as usize).map(|q| q.kind), Some(GenericKind::Type | GenericKind::Errors)) || self.p.bounds_of(self.def).iter().any(|b| b.ty == t && has_methods(b));
            }
            TyKind::Adt(d, args) => {
                if self.p.is_std(d) || self.p.is_trusted(d) {
                    args.iter().for_each(|t| self.walk_runs(*t, out, open));
                }
                let fields = self.p.adts.get(&d).into_iter().flat_map(|a| a.variants.iter().flat_map(|v| &v.fields));
                fields.for_each(|f| self.walk_runs(resolve::normalize(self.p, f.ty.subst(args)), out, open));
            }
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Array(x, _) | TyKind::Slice(x) | TyKind::Ptr(x) => self.walk_runs(x, out, open),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|t| self.walk_runs(*t, out, open)),
            TyKind::Never | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Str | TyKind::Simd(..) | TyKind::ConstInt(_) => {}
            _ => out.may_be_all(),
        }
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
    fn runs_in(&self, t: Ty, out: &mut Vec<Ty>, open: &mut Vec<Ty>) {
        if open.contains(&t) {
            return;
        }
        open.push(t);
        if open.len() > MOST_TYPES {
            out.push(t);
            return;
        }
        match t.kind() {
            TyKind::Closure(of, c, _) => {
                out.push(t);
                if of == self.def
                    && let Some(c) = self.b.closures.raw.get(c as usize)
                {
                    c.captures.iter().filter(|q| q.mode == Mode::Move).for_each(|q| self.runs_in(self.b.locals[q.local].ty, out, open));
                }
            }
            TyKind::Fn(f) if f.kind == FnKind::Owned => out.push(t),
            TyKind::Param(..) if flow::callback_type(t, &self.p.sig(self.def).generics).is_some() => out.push(t),
            TyKind::Adt(d, args) => {
                args.iter().for_each(|t| self.runs_in(*t, out, open));
                let fields = self.p.adts.get(&d).into_iter().flat_map(|a| a.variants.iter().flat_map(|v| &v.fields));
                fields.for_each(|f| self.runs_in(resolve::normalize(self.p, f.ty.subst(args)), out, open));
            }
            TyKind::View(x) | TyKind::MutRef(x) | TyKind::Array(x, _) | TyKind::Slice(x) => self.runs_in(x, out, open),
            TyKind::Tuple(ts) => ts.iter().for_each(|t| self.runs_in(*t, out, open)),
            _ => {
                t.any(&mut |x| {
                    if x != t {
                        self.runs_in(x, out, open);
                    }
                    false
                });
            }
        }
    }
}
