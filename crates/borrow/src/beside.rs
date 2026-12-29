use crate::unseen::bodies_of;
use crate::flow::{self, Flows};
use crate::props;
use dream_thir::reads::tracked;
use dream_thir::*;
use std::sync::Arc;

pub type Beside = Arc<[Callbacks]>;

#[derive(Clone, Copy, PartialEq, Eq)]
struct Handed {
    to: DefId,
    generic: u32,
    own: u32,
    is_once: bool,
}

#[derive(Default)]
pub struct Hands {
    known: Vec<(u32, Callbacks)>,
    on: Vec<Handed>,
}

fn is_once(sig: &FnSig, k: usize) -> bool {
    matches!(sig.generics.params.get(k), Some(GenericParam { kind: GenericKind::Implicit(t), .. }) if matches!(t.kind(), TyKind::Fn(FnTy { kind: FnKind::Once, .. })))
}

pub fn tells_by_its_body(p: &Program, def: DefId) -> bool {
    let parent = p.defs[def].parent;
    let is_declared = p.traits.contains_key(&parent) || p.services.contains_key(&parent) || Flows::contract(p, def).0 != def;
    !p.is_std(def) && !is_declared && p.fns.get(&def).is_some_and(|s| s.flavor == FnFlavor::Normal && s.has_body && !s.generics.params.is_empty())
}

pub struct Given {
    declared: Callbacks,
    found: Option<Beside>,
}

impl Given {
    pub const NOTHING: Given = Given { declared: Callbacks::IN_TURN, found: None };
    pub fn of_generic(&self, sig: &FnSig, k: usize) -> Callbacks {
        let all = self.found.as_ref().and_then(|f| f.get(k)).map_or(self.declared, |c| c.and(self.declared));
        if is_once(sig, k) { all.of_one_run() } else { all }
    }
    pub fn of_param(&self, sig: Option<&FnSig>, i: usize) -> Callbacks {
        let Some(sig) = sig.filter(|_| !self.is_nothing()) else { return Callbacks::IN_TURN };
        match sig.params.get(i).map(|q| q.ty.erase_views().kind()) {
            Some(TyKind::Param(k, _)) => self.of_generic(sig, k as usize),
            _ => self.declared,
        }
    }
    pub fn crosses(&self) -> bool {
        self.declared.crosses() || self.found.iter().any(|f| f.iter().any(|c| c.crosses()))
    }
    pub fn all_cross(&self) -> bool {
        self.declared.crosses()
    }
    fn is_nothing(&self) -> bool {
        self.found.is_none() && self.declared == Callbacks::IN_TURN
    }
    pub fn is_found(&self) -> bool {
        self.found.is_some()
    }
}

struct Walk<'a> {
    b: &'a Body,
    def: DefId,
    seen: Vec<u32>,
}

impl Walk<'_> {
    fn params_in(&mut self, t: Ty, out: &mut Vec<u32>) {
        match t.kind() {
            TyKind::Param(k, _) => {
                if !out.contains(&k) {
                    out.push(k);
                }
            }
            TyKind::Closure(d, i, _) if d == self.def => {
                if !self.seen.contains(&i) {
                    self.seen.push(i);
                    let b = self.b;
                    let captures = b.closures.raw.get(i as usize).map_or(&[][..], |c| &c.captures);
                    captures.iter().for_each(|q| self.params_in(b.locals[q.local].ty, out));
                }
            }
            _ => {
                t.any_part(&mut |x| {
                    self.params_in(x, out);
                    false
                });
            }
        }
    }
}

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

impl Flows<'_> {
    pub fn given(&self, p: &Program, callee: Callee) -> Given {
        let (d, is_known) = match callee {
            Callee::Fn { def, .. } => (def, true),
            Callee::Trait { method, .. } | Callee::Service { method, .. } => (method, false),
            Callee::Value(_) => return Given::NOTHING,
        };
        let sig = p.sig(d);
        if sig.generics.params.is_empty() && sig.callbacks == Callbacks::IN_TURN {
            return Given::NOTHING;
        }
        let found = is_known.then(|| self.found_beside(p, d)).flatten();
        Given { declared: declared(p, d), found }
    }
    pub fn found_beside(&self, p: &Program, def: DefId) -> Option<Beside> {
        if !tells_by_its_body(p, def) {
            return None;
        }
        if let Some(known) = self.known_beside(def) {
            return known;
        }
        let (found, reads) = tracked(|| self.settle_beside(p, def));
        self.set_beside(def, found.clone(), reads);
        found
    }
    fn settle_beside(&self, p: &Program, def: DefId) -> Option<Beside> {
        let blank = |d: DefId| vec![Callbacks::IN_TURN; p.sig(d).generics.params.len()];
        let mut met: Vec<(DefId, Arc<Hands>, Vec<Callbacks>)> = vec![(def, self.hands_of(p, def), blank(def))];
        let mut next = 0;
        while let Some((_, hands, _)) = met.get(next) {
            next += 1;
            for h in hands.clone().on.iter() {
                if !met.iter().any(|m| m.0 == h.to) {
                    met.push((h.to, self.hands_of(p, h.to), blank(h.to)));
                }
            }
        }
        let all: Vec<DefId> = met.iter().map(|m| m.0).collect();
        for (_, hands, out) in &mut met {
            hands.known.iter().for_each(|(k, how)| out[*k as usize] = out[*k as usize].and(*how));
        }
        loop {
            let mut grew = false;
            for i in 0..met.len() {
                for h in met[i].1.clone().on.iter() {
                    let from = all.iter().position(|d| *d == h.to).unwrap();
                    let how = met[from].2[h.generic as usize];
                    let how = if h.is_once { how.of_one_run() } else { how };
                    let own = &mut met[i].2[h.own as usize];
                    grew |= !own.covers(how);
                    *own = own.and(how);
                }
            }
            if !grew {
                break;
            }
        }
        let found = met.swap_remove(0).2;
        found.iter().any(|c| *c != Callbacks::IN_TURN).then(|| found.into())
    }
    pub fn is_announced(&self, p: &Program, def: DefId) -> bool {
        p.sig(def).keeps || p.sig(def).c.is_some()
    }
    pub fn when_over(&self, p: &Program, def: DefId, param: usize) -> Later {
        let of = p.sig(def);
        let is_in_the_result = of.generator.is_some() || of.ret.has(flags::OPAQUE);
        let mut with_a_scope = false;
        let mut open = vec![def];
        let mut next = 0;
        while let Some(d) = open.get(next).copied() {
            next += 1;
            if starts_in_a_scope(p, d) {
                with_a_scope = true;
                continue;
            }
            let s = p.sig(d);
            let parent = p.defs[d].parent;
            let is_only_said = p.traits.contains_key(&parent) && self.bodies.body(d).is_none();
            let hands_out = d != def && (s.generator.is_some() || s.ret.has(flags::OPAQUE));
            if s.keeps || s.c.is_some() || hands_out || p.defs[d].raw || p.services.contains_key(&parent) {
                return Later::Yes;
            }
            if p.is_std(d) || is_only_said {
                continue;
            }
            let body = self.bodies.body(d);
            if body.is_none() && p.left_out.contains(&d) {
                continue;
            }
            let Some(b) = body.filter(|_| !p.is_trusted(d)) else { return Later::Yes };
            if !self.hands_on_what_it_runs(p, d, b, &mut open) {
                return Later::Yes;
            }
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
    fn hands_on_what_it_runs(&self, p: &Program, def: DefId, b: &Body, open: &mut Vec<DefId>) -> bool {
        let sig = p.sig(def);
        let is_callback = |k: u32| flow::callback_type(Ty::param(k, sig.generics.params[k as usize].name), &sig.generics).is_some();
        for x in b.exprs.raw.iter() {
            let (args, to) = match x.kind {
                ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) => (args, bodies_behind(p, def, args)),
                ExprKind::Call { callee: Callee::Trait { method, self_ty, args }, .. } if !p.sig(method).keeps => (args, bodies_of(p, method, Some(self_ty))),
                ExprKind::Call { callee: Callee::Service { method, .. }, .. } if p.defs[p.defs[method].parent].sealed && p.is_std(method) && !self.is_announced(p, method) => continue,
                ExprKind::Call { callee: Callee::Trait { args, .. } | Callee::Service { args, .. }, .. } => (args, vec![]),
                _ => continue,
            };
            let mut own = vec![];
            args.iter().for_each(|t| Walk { b, def, seen: vec![] }.params_in(*t, &mut own));
            if !own.into_iter().any(is_callback) {
                continue;
            }
            if to.is_empty() {
                return false;
            }
            for to in to {
                if !open.contains(&to) && !(starts_in_a_scope(p, to) && self.has_only_own_scopes(p, sig)) {
                    open.push(to);
                }
            }
        }
        true
    }
    fn hands_of(&self, p: &Program, def: DefId) -> Arc<Hands> {
        if let Some(known) = self.known_hands(def) {
            return known;
        }
        let (found, reads) = tracked(|| Arc::new(self.look_for_hands(p, def)));
        self.set_hands(def, found.clone(), reads);
        found
    }
    fn look_for_hands(&self, p: &Program, def: DefId) -> Hands {
        let mut out = Hands::default();
        let Some(b) = self.bodies.body(def) else { return out };
        for x in b.exprs.raw.iter() {
            let (d, args, is_known) = match x.kind {
                ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) => (def, args, true),
                ExprKind::Call { callee: Callee::Trait { method, args, .. } | Callee::Service { method, args, .. }, .. } => (method, args, false),
                _ => continue,
            };
            if args.is_empty() {
                continue;
            }
            let how = declared(p, d);
            let is_open = is_known && tells_by_its_body(p, d);
            if how == Callbacks::IN_TURN && !is_open {
                continue;
            }
            let sig = p.sig(d);
            for (k, t) in args.iter().enumerate().take(sig.generics.params.len()) {
                let mut own = vec![];
                Walk { b, def, seen: vec![] }.params_in(*t, &mut own);
                for own in own {
                    if how != Callbacks::IN_TURN {
                        out.known.push((own, how.of_one_run()));
                    }
                    let handed = Handed { to: d, generic: k as u32, own, is_once: is_once(sig, k) };
                    if is_open && !out.on.contains(&handed) {
                        out.on.push(handed);
                    }
                }
            }
        }
        out.known.sort_unstable_by_key(|x| (x.0, x.1.0));
        out.known.dedup();
        out
    }
}

pub fn bodies_behind(p: &Program, def: DefId, args: Tys) -> Vec<DefId> {
    match args.first() {
        Some(t) if p.traits.contains_key(&p.defs[def].parent) => bodies_of(p, def, Some(*t)),
        _ => vec![def],
    }
}
pub fn is_scope(p: &Program, t: Ty) -> bool {
    t.as_adt().is_some_and(|(d, _)| ["Threads", "Tasks"].iter().any(|name| p.lang.get(name) == Some(d)))
}
fn starts_in_a_scope(p: &Program, d: DefId) -> bool {
    ["Threads.start", "Tasks.spawn"].iter().any(|name| p.lang.get(name) == Some(d))
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RunsBeside {
    pub closure: ClosureId,
    pub stays: bool,
    pub is_named: bool,
}
fn note_beside(out: &mut Vec<RunsBeside>, def: DefId, t: Ty, stays: bool, is_named: bool) {
    t.any(&mut |x| {
        if let TyKind::Closure(d, i, _) = x.kind()
            && d == def
        {
            match out.iter_mut().find(|r| r.closure == ClosureId(i)) {
                Some(r) => (r.stays, r.is_named) = (r.stays && stays, r.is_named || is_named),
                None => out.push(RunsBeside { closure: ClosureId(i), stays, is_named }),
            }
        }
        false
    });
}
pub fn closures_that_run_beside(p: &Program, flows: &Flows, def: DefId) -> Vec<RunsBeside> {
    let Some(b) = flows.bodies.body(def).filter(|b| !b.closures.is_empty()) else { return vec![] };
    let mut out: Vec<RunsBeside> = vec![];
    for x in b.exprs.raw.iter() {
        let ExprKind::Call { callee, args, .. } = x.kind else { continue };
        let given = flows.given(p, callee);
        let (Callee::Fn { def: d, .. } | Callee::Trait { method: d, .. } | Callee::Service { method: d, .. }) = callee else { continue };
        for (i, a) in b.args[args].iter().enumerate() {
            let is_one_of_ours = |x: Ty| matches!(x.kind(), TyKind::Closure(d, ..) if d == def);
            if a.value.is_none() || !b.exprs[a.value].ty.any(&mut |x| is_one_of_ours(x)) {
                continue;
            }
            let how = given.of_param(Some(p.sig(d)), i);
            if how != Callbacks::IN_TURN || a.mode != Mode::Move && crate::outlive::may_run_later(p, flows, callee, i).may_be() {
                let stays = how != Callbacks::IN_TURN && !how.crosses() && p.is_std(d);
                note_beside(&mut out, def, b.exprs[a.value].ty, stays, !matches!(b.exprs[a.value].kind, ExprKind::Closure(_)));
            }
        }
    }
    let mut k = 0;
    while let Some(r) = out.get(k).copied() {
        k += 1;
        let before = out.clone();
        b.closures[r.closure].captures.iter().for_each(|q| note_beside(&mut out, def, b.locals[q.local].ty, r.stays, true));
        if before.iter().zip(&out).take(k).any(|(a, b)| a != b) {
            k = 0;
        }
    }
    out
}

fn declared(p: &Program, d: DefId) -> Callbacks {
    let contract = Flows::contract(p, d).0;
    p.sig(d).callbacks.and(p.fns.get(&contract).map_or(Callbacks::IN_TURN, |s| s.callbacks))
}

pub fn raises_more(p: &Program, sig: &FnSig, i: usize, targs: Tys, raised: &[Ty]) -> Option<Ty> {
    let ft = flow::callback_type(sig.params.get(i)?.ty, &sig.generics)?;
    let each = |t: Ty| if let TyKind::ErrorSet(ts) = t.kind() { ts.to_vec() } else { vec![t] };
    let of = |ts: &[Ty]| ts.iter().flat_map(|t| each(dream_sema::resolve::normalize(p, *t))).collect::<Vec<Ty>>();
    let listed = of(&ft.fails.iter().map(|t| t.subst(targs)).collect::<Vec<Ty>>());
    of(raised).into_iter().find(|t| *t != Ty::NEVER && !listed.contains(t))
}
