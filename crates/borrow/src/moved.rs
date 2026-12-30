use crate::flow::{self, Flows};
use crate::goes_on::{bound_by, place_of};
use crate::later::{Runs, bodies_behind};
use dream_base::{FxHashMap, FxHashSet};
use dream_thir::*;

pub fn ends_in_a_place(p: &Program, flows: &Flows, callee: Callee, param: usize) -> bool {
    behind(p, callee).into_iter().any(|of| flows.ends_in_a_place.ask((of, param as u32), || {
        let mut search = Search { p, flows, seen: FxHashSet::default() };
        search.within(of, param)
    }))
}

struct Search<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
    seen: FxHashSet<(Runs, usize)>,
}

impl Search<'_, '_> {
    fn within(&mut self, of: Runs, param: usize) -> bool {
        if !self.seen.insert((of, param)) {
            return false;
        }
        match of {
            Runs::By(d) => self.by(d, param),
            Runs::ByEach(method) => crate::unseen::bodies_of(self.p, method, None).into_iter().any(|d| self.within(Runs::By(d), param)),
        }
    }
    fn by(&mut self, d: DefId, param: usize) -> bool {
        let sig = self.p.sig(d);
        let Some(q) = sig.params.get(param).filter(|q| q.mode != Mode::Read) else { return false };
        let of: Vec<Ty> = params_in(q.ty).into_iter().filter(|t| flow::callback_type(*t, &sig.generics).is_some()).collect();
        if of.is_empty() {
            return false;
        }
        if q.mode == Mode::Move && of.iter().any(|f| lies_behind(self.p, q.ty, *f, &mut vec![])) {
            return true;
        }
        let Some(b) = self.flows.bodies.body(d) else { return false };
        let Some(first) = b.params.get(param) else { return false };
        self.is_put_away(b, &names_of(b, *first), &of)
    }
    fn is_put_away(&mut self, b: &Body, names: &[LocalId], of: &[Ty]) -> bool {
        if b.closures.iter().any(|c| c.captures.iter().any(|q| !q.ghost && names.contains(&q.local) && (c.moves || q.mode == Mode::Move))) {
            return true;
        }
        let uses = uses_of(b, names, |t| t.any(&mut |x| of.contains(&x)));
        let mut left = uses.len();
        for x in b.exprs.raw.iter() {
            match x.kind {
                ExprKind::Call { callee, args, .. } => {
                    left -= matches!(callee, Callee::Value(f) if uses.contains(&f)) as usize;
                    for (i, a) in b.args[args].iter().enumerate().filter(|x| uses.contains(&x.1.value)) {
                        if a.mode != Mode::Read && self.is_put_away_by(callee, i) {
                            return true;
                        }
                        left -= 1;
                    }
                }
                _ => named_anew(b, &x.kind, &mut |from, _| left -= uses.contains(&from) as usize),
            }
        }
        left > 0
    }
    fn is_put_away_by(&mut self, callee: Callee, param: usize) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. }) = callee else { return true };
        let sig = self.p.sig(def);
        let Some(of) = sig.params.get(param).map(|q| params_in(q.ty)).filter(|of| !of.is_empty()) else { return true };
        let carries = |t: Ty| t.any(&mut |x| of.contains(&x));
        let is_carried = carries(sig.ret) || sig.params.iter().enumerate().any(|(i, q)| i != param && carries(q.ty));
        let shows = |t: Ty| may_show(self.p, t, &mut |t| !of.contains(&t), &mut vec![]);
        let is_shown = || ways_out(sig, param).any(shows) || sig.params.iter().enumerate().any(|(i, q)| i != param && flow::callback_type(q.ty, &sig.generics).is_some_and(|f| !f.params.is_empty()));
        is_carried || is_shown() && ends_in(self, callee, param)
    }
}

pub fn callbacks_given_by(sig: &FnSig, param: usize) -> Vec<u32> {
    let mut found: Vec<u32> = vec![];
    let given_by = |ft: &FnTy| params_in(ft.ret).into_iter().chain(ft.fails.iter().flat_map(|t| params_in(*t)));
    let mut open: Vec<&FnTy> = sig.params.get(param).and_then(|q| flow::callback_type(q.ty, &sig.generics)).into_iter().collect();
    while let Some(ft) = open.pop() {
        for t in given_by(ft) {
            if let (TyKind::Param(i, _), Some(next)) = (t.kind(), flow::callback_type(t, &sig.generics))
                && !found.contains(&i)
            {
                found.push(i);
                open.push(next);
            }
        }
    }
    found
}
pub fn ways_out(sig: &FnSig, param: usize) -> impl Iterator<Item = Ty> + '_ {
    let filled = sig.params.iter().enumerate().filter(move |(i, q)| *i != param && q.mode == Mode::Mut && flow::callback_type(q.ty, &sig.generics).is_none()).map(|x| x.1.ty);
    let services = sig.needs.iter().filter_map(|s| if let TyKind::Service(_, args) = s.kind() { Some(args) } else { None }).flatten();
    sig.fails.iter().chain(services).copied().chain([sig.ret]).chain(filled)
}
pub fn may_show(p: &Program, t: Ty, unknown: &mut dyn FnMut(Ty) -> bool, seen: &mut Vec<Ty>) -> bool {
    match t.kind() {
        TyKind::Str | TyKind::Slice(_) | TyKind::View(_) | TyKind::MutRef(_) | TyKind::Any(_) | TyKind::Fn(_) => true,
        TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Closure(..) => unknown(t),
        TyKind::Array(x, _) | TyKind::Ptr(x) => may_show(p, x, unknown, seen),
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| may_show(p, *t, unknown, seen)),
        TyKind::Adt(d, args) if !seen.contains(&t) => {
            seen.push(t);
            p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| may_show(p, f.ty.subst(args), unknown, seen)))
        }
        _ => false,
    }
}
fn lies_behind(p: &Program, t: Ty, what: Ty, seen: &mut Vec<Ty>) -> bool {
    match t.kind() {
        TyKind::Ptr(x) => x.any(&mut |x| x == what),
        TyKind::Array(x, _) => lies_behind(p, x, what, seen),
        TyKind::Tuple(ts) => ts.iter().any(|t| lies_behind(p, *t, what, seen)),
        TyKind::Adt(d, args) if !seen.contains(&t) => {
            seen.push(t);
            p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| lies_behind(p, f.ty.subst(args), what, seen)))
        }
        _ => false,
    }
}
fn ends_in(search: &mut Search, callee: Callee, param: usize) -> bool {
    behind(search.p, callee).into_iter().any(|of| search.within(of, param))
}
fn behind(p: &Program, callee: Callee) -> Vec<Runs> {
    match callee {
        Callee::Fn { def, args } if p.traits.contains_key(&p.defs[def].parent) => bodies_behind(p, def, args.first().copied()),
        Callee::Fn { def, .. } => vec![Runs::By(def)],
        Callee::Trait { method, self_ty, .. } => bodies_behind(p, method, Some(self_ty)),
        Callee::Service { .. } | Callee::Value(_) => vec![],
    }
}
fn params_in(t: Ty) -> Vec<Ty> {
    let mut found = vec![];
    t.any(&mut |t| {
        if matches!(t.kind(), TyKind::Param(..)) && !found.contains(&t) {
            found.push(t);
        }
        false
    });
    found
}
fn uses_of(b: &Body, names: &[LocalId], holds: impl Fn(Ty) -> bool) -> FxHashSet<ExprId> {
    let part_of: FxHashMap<ExprId, ExprId> = b.exprs.iter_enumerated().filter_map(|(e, x)| if let ExprKind::Field(of, _) | ExprKind::Index(of, _) = x.kind { Some((of, e)) } else { None }).collect();
    let named = b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(l) if names.contains(&l)));
    let whole = named.map(|(e, _)| std::iter::successors(Some(e), |e| part_of.get(e).copied()).last().unwrap_or(e));
    whole.filter(|e| holds(b.exprs[*e].ty)).collect()
}
fn named_anew(b: &Body, e: &ExprKind, each: &mut dyn FnMut(ExprId, &[PatId])) {
    match *e {
        ExprKind::Block { stmts, .. } => {
            for s in b.stmts[stmts].iter() {
                if let StmtKind::Let { pat, init, .. } = s.kind
                    && init.is_some()
                {
                    each(init, &[pat]);
                }
            }
        }
        ExprKind::Match { scrut, arms, .. } => each(scrut, &b.arms[arms].iter().map(|a| a.pat).collect::<Vec<_>>()),
        ExprKind::Is(of, _, pat) | ExprKind::For { iter: of, pat, source: IterSource::Array, .. } => each(of, &[pat]),
        _ => {}
    }
}
fn names_of(b: &Body, first: LocalId) -> Vec<LocalId> {
    let mut names = vec![first];
    let mut known = 0;
    while known < names.len() {
        known = names.len();
        for x in b.exprs.raw.iter() {
            named_anew(b, &x.kind, &mut |from, pats| {
                if matches!(b.exprs[place_of(b, from)].kind, ExprKind::Local(l) if names.contains(&l)) {
                    for pat in pats {
                        bound_by(b, *pat, &mut |l| if !names.contains(&l) { names.push(l) });
                    }
                }
            });
        }
    }
    names
}
