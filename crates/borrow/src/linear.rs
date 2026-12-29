use crate::check::{Checker, Shared};
use crate::flow::Flows;
use crate::reach::{Found, Ways, reach};
use crate::shown::without_open_answers;
use dream_base::{FxHashMap, Span};
use dream_thir::reads::{Read, note, tracked};
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
    static SEEN: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
    static STEPPING: RefCell<Vec<(DefId, u32)>> = const { RefCell::new(vec![]) };
}

const RUNS_TO_ITS_END: u32 = 1 << 31;

#[derive(Clone)]
pub struct Lost {
    pub at: Option<(Span, String)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Given {
    To(DefId, u32),
    ToEach { method: DefId, of: Option<DefId>, home: Option<u32> },
}

struct WhatIsLost<'a, 'p> {
    p: &'a Program,
    flows: &'a Flows<'p>,
    is_sure: bool,
    met: RefCell<FxHashMap<Given, Found<bool>>>,
}
impl Ways for WhatIsLost<'_, '_> {
    type Node = Given;
    type Value = bool;
    fn known(&self, node: Given) -> Option<Found<bool>> {
        self.met.borrow().get(&node).cloned().or_else(|| self.flows.known_loss(node))
    }
    fn keep(&self, node: Given, found: Found<bool>) {
        if self.is_sure {
            self.flows.keep_loss(node, found);
        } else {
            self.met.borrow_mut().insert(node, found);
        }
    }
    fn steps(&mut self, node: Given) -> (bool, Vec<Given>) {
        let (f, key) = match node {
            Given::To(f, key) => (f, key),
            Given::ToEach { method, of, home } => return (false, given_to_each(self.p, method, of, home)),
        };
        let body = match looked_at(self.p, self.flows, f, key & !RUNS_TO_ITS_END) {
            Ok(body) => body,
            Err(lost) => return (lost.is_some(), vec![]),
        };
        if STEPPING.with_borrow(|s| s.contains(&(f, key))) {
            self.is_sure = false;
            return (false, vec![]);
        }
        STEPPING.with_borrow_mut(|s| s.push((f, key)));
        let mut shared = with_a_linear(key);
        shared.given = Some(vec![]);
        let (diags, is_sure) = without_open_answers(|| crate::check_body(self.p, self.flows, &mut shared, f, body).diags);
        STEPPING.with_borrow_mut(Vec::pop);
        self.is_sure &= is_sure;
        (diags.iter().any(|d| LOST.contains(&d.code)), shared.given.take().unwrap_or_default())
    }
    fn with(one: bool, other: bool) -> bool {
        one | other
    }
    fn is_all(found: bool) -> bool {
        found
    }
}

const LOST: [&str; 4] = ["E0508", "E0509", "E0511", "E0521"];

fn may_be_lost(p: &Program, flows: &Flows<'_>, given: Given) -> bool {
    reach(&mut WhatIsLost { p, flows, is_sure: true, met: RefCell::default() }, given)
}

fn with_a_linear(key: u32) -> Shared {
    let mut shared = Shared::default();
    shared.props.linear_param = Some(key & !RUNS_TO_ITS_END);
    shared.props.linear_runs_to_its_end = key & RUNS_TO_ITS_END != 0;
    shared
}

pub fn is_by_hand(p: &Program, f: DefId, body: &Body) -> bool {
    (p.is_trusted(f) || p.is_std(f)) && body.exprs.raw.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_)) || matches!(x.kind, ExprKind::Field(b, _) if keeps_memory(p, p.is_std(f), body.exprs[b].ty)))
}

fn looked_at<'f>(p: &Program, flows: &'f Flows<'_>, f: DefId, param: u32) -> Result<&'f Body, Option<Lost>> {
    let body = flows.bodies.body(f).ok_or(None)?;
    let sig = p.sig(f);
    if dream_sema::resolve::is_copy_in(p, &sig.generics.bounds, Ty::new(TyKind::Param(param, sig.generics.params.get(param as usize).map_or(dream_base::sym::EMPTY, |q| q.name)))) {
        return Err(None);
    }
    let keeps = |i: u32| sig.never_loses >> i.min(63) & 1 != 0;
    if keeps(param) && p.is_std(f) {
        return Err(None);
    }
    if is_by_hand(p, f, body) {
        let kept = match sig.generics.params.get(param as usize).map(|q| q.kind) {
            Some(GenericKind::Implicit(t)) => !t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i != param && !keeps(i))),
            _ => keeps(param),
        };
        return Err((!kept && is_handed(sig, param)).then_some(Lost { at: None }));
    }
    Ok(body)
}

fn may_lose(p: &Program, flows: &Flows<'_>, f: DefId, key: u32) -> Option<Lost> {
    let body = match looked_at(p, flows, f, key & !RUNS_TO_ITS_END) {
        Ok(body) => body,
        Err(lost) => return lost,
    };
    if !may_be_lost(p, flows, Given::To(f, key)) {
        return None;
    }
    let key = (f, key);
    if let Some(known) = flows.loses(key) {
        return known;
    }
    if OPEN.with_borrow(|o| o.contains(&key)) || SEEN.with_borrow(|s| s.contains(&key)) {
        return None;
    }
    OPEN.with_borrow_mut(|o| o.push(key));
    let mut shared = with_a_linear(key.1);
    let ((found, reads), rests_on_known) = without_open_answers(|| tracked(|| {
        flows.bodies.body(f);
        crate::check_body(p, flows, &mut shared, f, body).diags
    }));
    let loses = found.iter().find(|d| LOST.contains(&d.code)).map(|d| Lost { at: (!p.is_std(f)).then(|| (d.span, d.msg.clone())) });
    let outermost = OPEN.with_borrow_mut(|o| {
        o.pop();
        o.is_empty()
    });
    if outermost {
        SEEN.with_borrow_mut(Vec::clear);
    } else if loses.is_none() && rests_on_known {
        SEEN.with_borrow_mut(|s| s.push(key));
    }
    if rests_on_known && (loses.is_some() || outermost) {
        flows.set_loses(key, loses.clone(), reads);
    }
    loses
}

fn keeps_memory(p: &Program, is_std: bool, mut t: Ty) -> bool {
    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
        t = x;
    }
    matches!(t.kind(), TyKind::Adt(d, _) if (is_std || !p.is_std(d)) && p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| matches!(f.ty.kind(), TyKind::Ptr(_)))))
}

fn is_handed(sig: &FnSig, param: u32) -> bool {
    let named = |t: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(i, _) if i == param));
    let by_callbacks = sig.generics.params.iter().any(|q| matches!(q.kind, GenericKind::Implicit(t) if named(t)));
    by_callbacks || sig.params.iter().any(|q| named(q.ty) && (q.mode != Mode::Read || q.ty.any(&mut |x| matches!(x.kind(), TyKind::Fn(_)))))
}

impl Checker<'_> {
    pub fn runs_to_its_end(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Opaque(..) => true,
            TyKind::Param(i, _) => self.s.props.linear_param == Some(i) && self.s.props.linear_runs_to_its_end,
            _ => false,
        }
    }
    pub fn check_linear_arguments(&mut self, callee: Callee, span: Span) {
        let (def, targs, self_ty) = match callee {
            Callee::Fn { def, args } => (def, args, None),
            Callee::Trait { method, args, self_ty } => (method, args, Some(self_ty)),
            Callee::Service { method, args, .. } => (method, args, None),
            Callee::Value(_) => return,
        };
        if !self.reach {
            return;
        }
        let Some(i) = (0..targs.len()).find(|i| self.is_linear(targs[*i])) else { return };
        let linear: Vec<usize> = (i..targs.len()).filter(|i| self.is_linear(targs[*i])).collect();
        let key = |i: usize| if self.runs_to_its_end(targs[i]) { i as u32 | RUNS_TO_ITS_END } else { i as u32 };
        let of = self_ty.and_then(|s| if let TyKind::Adt(a, _) = s.kind() { Some(a) } else { None });
        let each = (!matches!(callee, Callee::Fn { .. })).then(|| Given::ToEach { method: def, of, home: self.p.home_of(self.def) });
        if self.s.given.is_some() {
            let to: Vec<Given> = linear.into_iter().map(|i| Given::To(def, key(i))).chain(each).collect();
            self.s.given.as_mut().unwrap().extend(to);
            return;
        }
        let mut lost = linear.into_iter().find_map(|i| Some((i, may_lose(self.p, self.flows, def, key(i))?)));
        if each.is_some_and(|e| lost.is_none() && may_be_lost(self.p, self.flows, e)) {
            let to = given_to_each(self.p, def, of, self.p.home_of(self.def));
            lost = to.into_iter().find_map(|x| if let Given::To(m, key) = x { may_lose(self.p, self.flows, m, key) } else { None }).map(|x| (i, x));
        }
        if let Some((i, x)) = lost {
            self.report_lost_in_call(def, targs[i], x, span);
        }
    }
    pub fn starts_task(&self, callee: Callee) -> bool {
        let Some(owner) = (match callee {
            Callee::Fn { def, .. } => self.p.impls.get(&self.p.defs[def].parent).and_then(|i| if let TyKind::Adt(d, _) = i.ty.kind() { Some((def, d)) } else { None }),
            Callee::Service { service, method, .. } => if let TyKind::Service(d, _) = service.kind() { Some((method, d)) } else { None },
            _ => None,
        }) else {
            return false;
        };
        self.p.defs[owner.1].sealed && self.p.sig(owner.0).callbacks == Callbacks::OVERLAPPING
    }
}

fn given_to_each(p: &Program, method: DefId, of: Option<DefId>, home: Option<u32>) -> Vec<Given> {
    let (owner, name) = (p.defs[method].parent, p.defs[method].name);
    note(Read::around(owner));
    let impls = p.impls_of_trait.get(&owner).or_else(|| p.impls_of_service.get(&owner));
    let fits = |t: Ty| match (of, t.kind()) {
        (Some(a), TyKind::Adt(b, _)) => a == b,
        _ => true,
    };
    let mut to = vec![];
    for i in impls.into_iter().flatten().filter(|d| p.meets_home(home, **d)).filter_map(|d| p.impls.get(d)).filter(|i| fits(i.ty)) {
        let Some((m, g)) = i.methods.get(&name).and_then(|m| Some((*m, &p.fns.get(m)?.generics))) else { continue };
        let can_be_linear = |j: usize| g.params[j].kind == GenericKind::Type && !dream_sema::resolve::is_copy_in(p, &g.bounds, Ty::param(j as u32, g.params[j].name));
        to.extend((0..g.params.len()).filter(|j| can_be_linear(*j)).map(|j| Given::To(m, j as u32)));
    }
    to
}
