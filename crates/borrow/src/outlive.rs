use crate::beside::{Later, bodies_behind};
use crate::flow::{self, Flows};
use crate::regions::Homes;
use crate::unseen::bodies_of;
use dream_base::FxHashMap;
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
    if if p.is_std(def) { flows.is_announced(p, def) } else { starts_what_it_gets(p, flows, def) } { Later::Yes } else { Later::No }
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

fn starts_what_it_gets(p: &Program, flows: &Flows, def: DefId) -> bool {
    let mut open = vec![def];
    let mut next = 0;
    while let Some(d) = open.get(next).copied() {
        next += 1;
        let s = p.sig(d);
        if next > MOST_FUNCTIONS || s.c.is_some() || s.keeps || p.defs[d].raw || p.is_trusted(d) {
            return true;
        }
        let Some(b) = flows.bodies.body(d) else { return true };
        let within = Outlive { p, flows, def: d, b };
        for x in b.exprs.raw.iter() {
            let (callee, args) = match x.kind {
                ExprKind::Call { callee, args, .. } => (callee, &b.args[args]),
                ExprKind::FnItem(def, args) => {
                    if !hand_on(p, flows, bodies_behind(p, def, args), &mut open) {
                        return true;
                    }
                    continue;
                }
                _ => continue,
            };
            for (i, _) in args.iter().enumerate().filter(|(_, a)| a.mode != Mode::Move && within.may_hold(b.exprs[a.value].ty)) {
                let is_handed_on = match callee {
                    Callee::Fn { def, args } if !p.is_std(def) => hand_on(p, flows, bodies_behind(p, def, args), &mut open),
                    Callee::Trait { method, self_ty, .. } if !is_known(p, self_ty) || !p.is_std(method) => !p.sig(method).keeps && hand_on(p, flows, bodies_of(p, method, Some(self_ty)), &mut open),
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

fn hand_on(p: &Program, flows: &Flows, to: Vec<DefId>, open: &mut Vec<DefId>) -> bool {
    for d in to {
        let is_only_said = p.traits.contains_key(&p.defs[d].parent) && flows.bodies.body(d).is_none();
        if p.is_std(d) || is_only_said {
            if flows.is_announced(p, d) {
                return false;
            }
        } else if !open.contains(&d) {
            open.push(d);
        }
    }
    true
}

pub struct Outlive<'a, 'f> {
    pub p: &'a Program,
    pub flows: &'a Flows<'f>,
    pub def: DefId,
    pub b: &'a Body,
}

impl Outlive<'_, '_> {
    pub fn keep_in(&self, homes: &mut Homes) {
        let mut later = vec![];
        let mut known: FxHashMap<Ty, Vec<Ty>> = FxHashMap::default();
        let mut held_in = |t: Ty| known.entry(t).or_insert_with(|| self.held_in(t)).clone();
        for x in self.b.exprs.raw.iter() {
            let ExprKind::Call { callee, args, .. } = x.kind else { continue };
            for (i, a) in self.b.args[args].iter().enumerate().filter(|(_, a)| a.mode != Mode::Move) {
                let mut held = held_in(self.b.exprs[a.value].ty);
                if held.is_empty() {
                    continue;
                }
                self.root(a.value).into_iter().for_each(|l| held.extend(held_in(self.b.locals[l].ty)));
                held.retain(|t| !later.contains(t));
                if !held.is_empty() && may_run_later(self.p, self.flows, callee, i).may_be() {
                    later.extend(held);
                }
            }
        }
        if later.is_empty() {
            return;
        }
        let mut holds = |t: Ty| held_in(t).iter().any(|h| later.contains(h));
        self.b.locals.iter_enumerated().filter(|(_, l)| holds(l.ty)).for_each(|(l, _)| homes.stays(l));
        self.b.exprs.iter_enumerated().filter(|(_, x)| holds(x.ty)).for_each(|(e, _)| homes.stays_unnamed(e));
    }
    fn held_in(&self, t: Ty) -> Vec<Ty> {
        let mut held = vec![];
        self.runs_in(t, &mut held, &mut vec![]);
        held
    }
    fn may_hold(&self, t: Ty) -> bool {
        t.any(&mut |x| matches!(x.kind(), TyKind::Param(..) | TyKind::Opaque(..) | TyKind::Any(_))) || !self.held_in(t).is_empty()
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
