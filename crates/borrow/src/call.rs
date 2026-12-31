use crate::beside::Given;
use crate::check::{Access, Checker, Lasting, Operand, Place, Reach, Run};
use crate::flow::{self, ALLOC, ANYWHERE, Builder, Viewed, CALLEE, Callback, DEEP, Flow, Flows, MAX_PARAMS, OWNED, PLACE, PRODUCED, PARAMETRIC, SERVICES, Sink, Sources, TOP, source};
use crate::path::Path;
use crate::place::{content_of, is_view};
use crate::props::{self, is_scalar};
use crate::sets::Set;
use crate::shown::{Lent, aside};
use crate::state::{Cell, Val};
use crate::through::Into;
use crate::token::{Death, Event, NOWHERE, Tie, Token};
use dream_base::{FxHashMap, List, Span, Symbol, sym};
use dream_sema::resolve;
use dream_thir::reads::{Read, note};
use dream_thir::*;
use std::sync::Arc;

const NAMES: u32 = props::V0 | props::V1 | props::VIEWS_OWNED | props::COPIED_OWNERS | props::ITERATOR | props::EXCLUSIVE;

pub enum Contract<'a> {
    Declared(&'a Flow),
    Callback(Arc<Flow>),
}
impl std::ops::Deref for Contract<'_> {
    type Target = Flow;
    fn deref(&self) -> &Flow {
        match self {
            Contract::Declared(f) => f,
            Contract::Callback(f) => f,
        }
    }
}

fn without_views(t: Ty, contents: &[Ty]) -> Ty {
    match t.kind() {
        TyKind::View(content) if contents.contains(&content) => content,
        _ => t.map(&mut |x| without_views(x, contents)),
    }
}

fn named(callee: Callee) -> DefId {
    match callee {
        Callee::Fn { def, .. } => def,
        Callee::Trait { method, .. } | Callee::Service { method, .. } => method,
        Callee::Value(_) => DefId::NONE,
    }
}

type GivenClosure = (usize, ClosureId, bool, Option<Callback>);

fn is_written_for(callee: Callee, sig: Option<&FnSig>, contract: &Flow, first: usize, i: usize) -> bool {
    let is_asked_of_the_impl = i == first && matches!(callee, Callee::Trait { .. }) && sig.is_some_and(|s| s.has_self);
    !is_asked_of_the_impl && contract.sources((i - first) as u32).is_some()
}

#[derive(Clone, Copy)]
enum Shows {
    Given(ExprId),
    Inside(ClosureId),
}

#[derive(Default)]
pub struct Keepers {
    by_move: FxHashMap<u32, Vec<u32>>,
    around: Vec<u32>,
}
impl Keepers {
    pub fn of(b: &Body) -> Keepers {
        let mut all = Keepers::default();
        for (c, closure) in b.closures.iter_enumerated() {
            for q in closure.captures.iter().filter(|q| !q.ghost && (closure.moves || q.mode == Mode::Move)) {
                all.by_move.entry(q.local.0).or_default().push(c.0);
            }
        }
        if !all.by_move.is_empty() {
            all.around = vec![NOWHERE; b.closures.len()];
            b.closures.iter_enumerated().for_each(|(c, closure)| all.note_inside(b, c.0, closure.body));
        }
        all
    }
    fn note_inside(&mut self, b: &Body, c: u32, e: ExprId) {
        match b.exprs[e].kind {
            ExprKind::Closure(inner) => self.around[inner.0 as usize] = c,
            _ => order::children(b, e, &mut |x| self.note_inside(b, c, x)),
        }
    }
    fn has_any(&self) -> bool {
        !self.by_move.is_empty()
    }
    fn nearest(&self, root: u32, within: u32) -> Option<u32> {
        let keep = self.by_move.get(&root)?;
        self.outwards(within).find(|c| keep.contains(c))
    }
    fn outwards(&self, within: u32) -> impl Iterator<Item = u32> + '_ {
        let is_one = |c: u32| (c != NOWHERE).then_some(c);
        std::iter::successors(is_one(within), move |c| is_one(self.around[*c as usize]))
    }
}

impl<'a> Checker<'a> {
    pub fn handed_over<'s>(&self, callee: Callee, sig: Option<&'s FnSig>) -> &'s [Ty] {
        let Callee::Value(f) = callee else { return sig.map_or(&[], |s| &s.needs) };
        let none = Generics::default();
        flow::callback_type(self.called_type(f), self.sig.map_or(&none, |s| &s.generics)).map_or(&[], |ft| ft.needs)
    }
    pub fn called_type(&self, f: ExprId) -> Ty {
        match self.ty(f).kind() {
            TyKind::View(t) => t,
            _ => self.ty(f),
        }
    }
    pub fn callee_contract(&mut self, callee: Callee) -> (Contract<'a>, Option<&'a FnSig>, Tys) {
        let (d, args) = match callee {
            Callee::Fn { def, args } => (def, args),
            Callee::Trait { method, args, .. } | Callee::Service { method, args, .. } => (method, args),
            Callee::Value(f) => {
                let contract = self.value_contract(f);
                let told = contract.told_to_callers().map(Arc::new);
                return (Contract::Callback(told.unwrap_or(contract)), None, &[]);
            }
        };
        let sig = self.p.sig(d);
        if self.cloned_by(callee).is_some_and(|t| self.clone_is_itself(t)) {
            return (Contract::Callback(self.contract_of_a_copy(d, sig)), Some(sig), args);
        }
        let contract = match self.copied_views(d, sig, args) {
            0 => Contract::Declared(self.flows.told_to_callers(self.p, &mut self.s.props, d)),
            copied => {
                let contract = self.contract_with_copies(d, sig, copied);
                let told = Builder { p: self.p, props: &mut self.s.props }.told_to_callers(sig, &contract).map(Arc::new);
                Contract::Callback(told.unwrap_or(contract))
            }
        };
        (contract, Some(sig), args)
    }
    fn cloned_by(&self, callee: Callee) -> Option<Ty> {
        let clone = self.p.lang.items.get(&sym::CLONE)?;
        match callee {
            Callee::Trait { method, self_ty, .. } => (self.p.defs[method].parent == *clone).then_some(self_ty),
            Callee::Fn { def, args } => {
                let i = self.p.impls.get(&self.p.defs[def].parent)?;
                matches!(i.of, ImplOf::Trait(t) if t.def == *clone).then(|| i.ty.subst(args))
            }
            _ => None,
        }
    }
    fn clone_is_itself(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Str | TyKind::Slice(_) => true,
            TyKind::Adt(d, &[x]) => self.p.lang.items.get(&sym::OPTION) == Some(&d) && self.clone_is_itself(x),
            TyKind::Tuple(ts) => ts.iter().all(|t| self.clone_is_itself(*t)),
            TyKind::Array(x, _) => self.clone_is_itself(x),
            _ => crate::props::is_scalar(t) && !matches!(t.kind(), TyKind::Ptr(_)),
        }
    }
    fn contract_of_a_copy(&mut self, d: DefId, sig: &FnSig) -> Arc<Flow> {
        const COPY: u64 = u64::MAX;
        if let Some(known) = self.s.with_copies.get(&(d, COPY)) {
            return known.clone();
        }
        let mut b = Builder { p: self.p, props: &mut self.s.props };
        let tells = b.tells(d);
        let made = Arc::new(b.of_fn(sig, &[Origin { into: Origin::RESULT, from: 1 }], None, (false, false), tells));
        self.s.with_copies.insert((d, COPY), made.clone());
        made
    }
    fn copied_views(&self, d: DefId, sig: &FnSig, args: Tys) -> u64 {
        if args.is_empty() || Flows::contract(self.p, d) != (d, false) {
            return 0;
        }
        let bounds = self.p.bounds_of(self.def);
        let (mut copied, mut index) = (0, 0);
        for t in [Some(sig.ret), sig.generator].into_iter().flatten().filter(|t| flow::has_view(*t)) {
            t.any(&mut |x| {
                if let TyKind::View(content) = x.kind() {
                    let is_copy = index < 64 && matches!(content.kind(), TyKind::Param(..)) && dream_sema::resolve::is_copy_in(self.p, bounds, content.subst(args));
                    copied |= (is_copy as u64) << (index & 63);
                    index += 1;
                }
                false
            });
        }
        copied
    }
    fn contract_with_copies(&mut self, d: DefId, sig: &FnSig, copied: u64) -> Arc<Flow> {
        if let Some(known) = self.s.with_copies.get(&(d, copied)) {
            return known.clone();
        }
        let mut contents = vec![];
        let mut index = 0;
        for t in [Some(sig.ret), sig.generator].into_iter().flatten().filter(|t| flow::has_view(*t)) {
            t.any(&mut |x| {
                if let TyKind::View(content) = x.kind() {
                    if index < 64 && copied >> index & 1 != 0 {
                        contents.push(content);
                    }
                    index += 1;
                }
                false
            });
        }
        let mut settled = sig.clone();
        settled.ret = without_views(sig.ret, &contents);
        settled.generator = sig.generator.map(|t| without_views(t, &contents));
        let mut b = Builder { p: self.p, props: &mut self.s.props };
        let tells = b.tells(d);
        let made = Arc::new(b.of_fn(&settled, &sig.from, None, (false, false), tells));
        self.s.with_copies.insert((d, copied), made.clone());
        made
    }
    fn value_contract(&mut self, f: ExprId) -> Arc<Flow> {
        let t = self.called_type(f);
        let is_param = matches!(self.b.exprs[f].kind, ExprKind::Local(l) if self.param_index(l).is_some() && self.kind_of(l.0) != Some(LocalKind::Param(Mode::Mut)));
        let is_kept = !is_param && matches!(t.kind(), TyKind::Fn(ft) if ft.kind == FnKind::Owned);
        if let Some(c) = self.s.callbacks.get(&(t, is_kept)).filter(|_| !matches!(t.kind(), TyKind::Param(..))) {
            return c.clone();
        }
        let none = Generics::default();
        let generics = self.sig.map_or(&none, |s| &s.generics);
        let made = match (flow::callback_type(t, generics), t.kind()) {
            (Some(ft), _) => Builder { p: self.p, props: &mut self.s.props }.of_kept_callback(ft, generics, is_kept),
            (None, TyKind::Closure(_, i, _)) if (i as usize) < self.b.closures.len() => self.closure_contract(ClosureId(i)),
            _ => return Arc::new(Flow { result: [!0; 3], error: [!0; 3], item: [!0; 3], params: vec![], callbacks: vec![], wraps: 0, are_views: 0, fresh: !0, built: !0, shown: 0, hands_out: false, places_as_views: true, held: 0, refs: !0, reads: 0, unnamed: 0, from: vec![], filled: 0, sealed: vec![], tells: flow::Tells::ALL }),
        };
        let made = Arc::new(made);
        self.s.callbacks.insert((t, is_kept), made.clone());
        made
    }
    pub fn contract_of_an_address(&mut self, ft: &FnTy) -> Flow {
        let none = Generics::default();
        Builder { p: self.p, props: &mut self.s.props }.of_callback(ft, self.sig.map_or(&none, |s| &s.generics))
    }
    fn closure_contract(&mut self, c: ClosureId) -> Flow {
        let c = &self.b.closures[c];
        let params: Vec<(Mode, Ty)> = c.params.iter().map(|q| (q.mode, self.b.locals[q.local].ty)).collect();
        let given: Vec<Ty> = c.given.iter().map(|g| g.0).collect();
        let TyKind::Fn(ft) = Ty::func_from(if c.moves { FnKind::Owned } else { FnKind::Many }, &params, c.ret, &given, &c.fails, &c.from).kind() else { unreachable!() };
        let none = Generics::default();
        Builder { p: self.p, props: &mut self.s.props }.of_callback(ft, self.sig.map_or(&none, |s| &s.generics))
    }

    pub fn fallible(&mut self, e: ExprId) -> (Val, Val) {
        match self.b.exprs[e].kind {
            ExprKind::Call { callee, args, .. } => self.call(e, callee, args),
            ExprKind::Coerce(Coercion::Reveal | Coercion::Subset, a) => self.fallible(a),
            _ => {
                let v = self.expr(e);
                self.raised = self.reach;
                (v, v)
            }
        }
    }

    pub fn call(&mut self, e: ExprId, callee: Callee, args: List<Arg>) -> (Val, Val) {
        let list = &self.b.args[args];
        let (contract, sig, targs) = self.callee_contract(callee);
        let contract = self.with_functions_inside(contract, sig, list);
        let (base, parts) = (self.pending.len(), self.parts.count());
        let keeps_order = sig.is_none_or(|s| s.intrinsic.is_none());
        let mut closures = false;
        if let Callee::Value(f) = callee {
            self.called_here = if let ExprKind::Closure(c) = self.b.exprs[f].kind { Some(c) } else { None };
            if self.called_type(f) != self.ty(f) {
                self.argument(&Arg { mode: Mode::Read, value: f }, self.called_type(f));
                self.ran.push(self.span(f));
            } else {
                let v = self.callee_value(f);
                self.ran.push(self.span(f));
                self.hold(v, f);
            }
            let called = self.is_place(f) && self.is_stateful(self.ty(f)) && !self.runs_once(self.ty(f)) && matches!(self.ty(f).kind(), TyKind::Closure(..));
            let op = self.pending.last_mut().unwrap();
            (op.linear, op.called) = (false, called);
        }
        let idle = targs.iter().any(|t| t.has(flags::PARAM | flags::OPAQUE)) && self.never_starts(callee);
        let first = self.pending.len();
        let expected = self.expected_types(callee, sig, targs);
        let given_on = self.flows.given(self.p, callee);
        let entered = if sig.is_some_and(|s| s.params.iter().any(|q| flow::callback_type(q.ty, &s.generics).is_some())) { self.entered_by(callee) } else { None };
        if let Some(sig) = sig
            && !sig.needs.is_empty()
        {
            self.check_declared_needs(callee, sig, targs, self.span(e));
        }
        for s in sig.map_or(&[][..], |s| &s.shared) {
            self.check_shared_need(named(callee), s.subst(targs), self.span(e));
        }
        if !self.runs.is_empty() {
            self.services_used(callee, sig, targs, self.span(e));
        }
        self.check_linear_arguments(callee, self.span(e));
        self.check_shared_arguments(callee, self.span(e));
        if let Some(sig) = sig {
            self.check_slices_kept(callee, sig, targs, self.span(e));
        }
        if let Some(sig) = sig
            && given_on.crosses()
        {
            self.check_shared_by_threads(sig, &given_on, targs, self.span(e));
        }
        if sig.is_some_and(|s| s.empties) {
            self.empty(list[0].value);
        }
        let around = std::mem::replace(&mut self.handed, args);
        order::arguments(list, &mut |i, _, _| {
            let a = &list[i];
            let wanted = sig.and_then(|s| flow::callback_type(s.params.get(i)?.ty, &s.generics)).map(|ft| ft.kind);
            let overlap = given_on.of_param(sig, i);
            if wanted.is_some() && given_on.is_found() && overlap != Callbacks::IN_TURN {
                self.check_errors_beside(a.value, sig, i, targs, callee);
            }
            self.check_places_of_a_named_closure(a.value, callee, i, wanted == Some(FnKind::Once) && overlap != Callbacks::IN_TURN);
            if let Some((c, _)) = self.closure_in(a.value) {
                closures = true;
                self.take_copies(c);
                self.hold(Val::NONE, a.value);
            } else if wanted == Some(FnKind::Once) {
                self.check_given_callback(a.value, false, overlap, entered);
                if let Some(cb) = contract.callbacks.get(i).and_then(|c| c.as_ref()) {
                    self.check_given_origins(a.value, &cb.body, cb.open());
                }
                let v = self.callee_value(a.value);
                if self.once_params != 0 && self.always_runs(callee, i) {
                    self.ran.push(self.span(a.value));
                }
                self.note_given_up(a.value, callee, i);
                self.hold(v, a.value);
                self.callback_runs(a.value);
            } else {
                if wanted.is_some() {
                    self.callback_runs(a.value);
                    self.check_given_callback(a.value, wanted == Some(FnKind::Many), overlap, entered);
                }
                if let Some(cb) = contract.callbacks.get(i).and_then(|c| c.as_ref()) {
                    self.check_given_origins(a.value, &cb.body, cb.open());
                }
                self.idle = idle;
                if a.mode == Mode::Read && keeps_order {
                    self.asks_for_a_part(a.value);
                }
                self.hands_on = self.callback_named_by(a.value).filter(|_| contract.callbacks.get(i).is_some_and(|c| c.is_some()));
                self.argument(a, expected.map_or(Ty::ERROR, |x| x.get(i)));
                let op = self.pending.last_mut().unwrap();
                if wanted.is_some() && op.place.is_some() && op.mode == Mode::Read && self.is_stateful(self.ty(a.value)) {
                    self.pending.last_mut().unwrap().mode = Mode::Mut;
                }
                wanted.into_iter().for_each(|kind| self.check_reuse(a.value, kind));
            }
        });
        if self.reach && self.places_shown.iter().any(|x| x.is_some()) {
            for (i, a) in list.iter().enumerate().filter(|x| x.1.mode == Mode::Move) {
                if !matches!(self.ty(a.value).kind(), TyKind::Closure(..)) {
                    self.check_places_of_closures_inside(a.value, callee, i);
                }
            }
            if let Some(sig) = sig {
                for (i, a) in list.iter().enumerate() {
                    self.check_places_of_closures_given_by(a.value, sig, callee, i, targs);
                }
            }
        }
        if !matches!(callee, Callee::Fn { def, .. } if self.p.fns.get(&def).is_some_and(|f| f.intrinsic.is_some())) {
            self.acts += 1;
            list.iter().filter(|a| a.mode == Mode::Read).for_each(|a| self.copy_without_origin(a.value));
        }
        let of_the_call_around = self.lent.begin();
        let mut thrown = Val::NONE;
        let mut named_ones: Vec<(usize, Shows, Callback)> = vec![];
        for (i, a) in list.iter().enumerate() {
            if let Some(cb) = contract.callbacks.get(i).and_then(|c| c.as_ref())
                && self.closure_in(a.value).is_none()
                && !self.is_reported_at(a.value)
            {
                let shown = self.shown_of_arguments(Shows::Given(a.value), &cb.body);
                if shown != [0; 2] {
                    let lends = |c: &mut Self| c.lends_of_its_own(callee, i, first);
                    self.check_shown_of_arguments(a.value, cb, shown, &lends);
                    named_ones.push((i, Shows::Given(a.value), cb.clone()));
                }
            }
        }
        if self.reach && let Some(sig) = sig {
            self.closures_inside((callee, sig, targs), list, first, &mut named_ones);
        }
        let handed_by = if closures || !named_ones.is_empty() {
            let needs = self.handed_over(callee, sig);
            let site = self.site(callee, &contract, needs, targs, first, false, true, false);
            (self.union(site.services, site.ties), site.services)
        } else {
            (Set::EMPTY, Set::EMPTY)
        };
        self.pass_through_values((callee, sig, &contract), &named_ones, first, handed_by);
        if closures {
            let (services, own) = handed_by;
            let given: Vec<GivenClosure> = list.iter().enumerate().filter_map(|(i, a)| self.closure_in(a.value).map(|(c, owned)| (i, c, owned, contract.callbacks.get(i).and_then(|c| c.clone())))).collect();
            let homes = |c: &mut Self, wide: bool| c.homes_given(callee, &contract, sig, targs, list, first, wide);
            self.asked.retain(|a| a.0 != e);
            if let Some(t) = self.awaits(sig, targs)
                && self.makes_the_answer(callee, sig, first)
            {
                let asking: Vec<ClosureId> = given.iter().map(|g| g.1).collect();
                let known = self.known_to_asker(&asking, t);
                self.asked.push((e, known));
            }
            let mut made = vec![Val::NONE; given.len()];
            let mut seen: Vec<Vec<Val>> = vec![vec![]; given.len()];
            loop {
                let m = self.s.state.mark();
                let mut handed = vec![];
                for (k, (i, c, owned, cb)) in given.iter().enumerate() {
                    let call = e;
                    let e = list[*i].value;
                    let mut now = self.handed_to_closure((callee, sig, &contract), &given, &made, k, first, (services, own), &homes);
                    self.told_by_asker(call, *c, &mut now);
                    for (now, seen) in now.iter_mut().zip(&seen[k]) {
                        *now = self.join(*now, *seen);
                    }
                    self.keeps_alloc = owned.then_some(*c);
                    let (mut v, err) = self.closure(e, *c, cb.clone().map(|cb| (cb, now.clone(), services)), (given_on.of_param(sig, *i), entered), Some((callee, *i)));
                    if sig.is_none_or(|s| s.params.get(*i).is_none_or(|q| flow::callback_type(q.ty, &s.generics).is_none())) {
                        self.check_reuse_in_a_box(e);
                    }
                    handed.push(now);
                    let hands_errors_on = sig.and_then(|s| flow::callback_type(s.params.get(*i)?.ty, &s.generics)).is_none_or(|ft| !ft.fails.is_empty());
                    if hands_errors_on {
                        v = self.with_errors(v, err);
                    }
                    if *owned && !(v.is_none() && self.takes_no_memory(*c)) {
                        let mut region = self.allocate(self.span(e));
                        if let Some(end) = self.end_of_a_box(e) {
                            region = self.union(region, end);
                        }
                        v.owned = self.union(v.owned, region);
                        if !self.shows_what_it_took[c.0 as usize].is_empty() {
                            v.deep = self.union(v.deep, region);
                        }
                        if self.homes.is_some() {
                            v.home = self.union(v.home, region);
                        } else {
                            v.home = self.union(v.home, self.held_by[c.0 as usize]);
                        }
                    } else if let Some(end) = self.end_of_a_box(e) {
                        (v.owned, v.deep) = (self.union(v.owned, end), self.union(v.deep, end));
                    }
                    made[k] = self.join(made[k], v);
                    self.pending[first + i].val = made[k];
                    thrown = self.join(thrown, err);
                }
                if self.reach && let Some(sig) = sig {
                    self.closures_inside((callee, sig, targs), list, first, &mut named_ones);
                }
                self.pass_through_values((callee, sig, &contract), &named_ones, first, handed_by);
                let mut is_known = true;
                for (k, before) in handed.into_iter().enumerate() {
                    let mut now = self.handed_to_closure((callee, sig, &contract), &given, &made, k, first, (services, own), &homes);
                    self.told_by_asker(e, given[k].1, &mut now);
                    seen[k] = now.into_iter().zip(&before).map(|(now, before)| self.join(*before, now)).collect();
                    is_known &= seen[k] == before;
                }
                if !is_known {
                    self.s.state.undo(m);
                    given.iter().for_each(|g| self.pending[first + g.0].val = Val::NONE);
                }
                self.s.state.unmark();
                if is_known {
                    if self.homes.is_some() && self.reach {
                        given.iter().zip(&made).filter(|(g, _)| g.2).for_each(|(g, v)| self.note_made(list[g.0].value, v.home));
                    }
                    break;
                }
            }
        }
        self.handed = around;
        self.callee = named(callee);
        for i in first..self.pending.len() {
            let op = self.pending[i];
            if op.mode != Mode::Read {
                self.runs_within(op.val, op.ty, op.expr);
            }
        }
        self.check_asked(callee, sig, first);
        self.check_given_to_handler(callee, first);
        self.check_arguments_beyond_the_last(first);
        if let Some(sig) = sig {
            let running = (0..self.pending.len() - first).filter(|i| *i < 63 && self.pending[first + i].running).fold(0, |a, i| a | 1u64 << i);
            if !self.check_starts(callee, running, self.span(e)) {
                self.check_running_arguments(sig, targs, first);
            }
        }
        if let Callee::Value(f) = callee
            && self.is_place(f)
            && self.is_stateful(self.ty(f))
            && !self.runs_once(self.ty(f))
        {
            let pl = self.place(f);
            self.siblings = first;
            self.access(&pl, Access::Borrow, self.span(f));
            self.siblings = usize::MAX;
        }
        let reported = self.diags.len();
        self.activate(e, callee, first);
        if first > base && self.diags.len() == reported {
            let op = self.pending[base];
            self.check_operand(&op);
        }
        if matches!(self.b.exprs[e].kind, ExprKind::Call { jumps: true, .. }) {
            self.check_jump(e, first);
        }
        let wide = self.props(self.ty(e)) & props::HOLDS_RUNS != 0 || (first..self.pending.len()).any(|i| self.pending[i].mode != Mode::Read && self.props(self.pending[i].ty) & props::HOLDS_RUNS != 0);
        let homes = self.homes_given(callee, &contract, sig, targs, list, first, wide);
        let known = self.diags.len();
        let of_arguments = if matches!(callee, Callee::Fn { .. }) && !homes.is_empty() { self.homes_of_arguments(callee, sig, list, first, wide) } else { homes };
        let shared = if of_arguments != homes && self.fills_cells_on_its_own(callee) { of_arguments } else { homes };
        self.check_what_its_callbacks_keep(callee, targs, Some(first), self.span(e));
        let before = std::mem::replace(&mut self.fills_by_a_value, matches!(callee, Callee::Value(_)) && contract.says_nothing_of_what_it_fills());
        if self.homes.is_some() && self.reach && self.starts_task(callee) {
            self.note_jobs(list, first);
        }
        let mut out = self.finish_call(e, callee, &contract, sig, targs, first, thrown, (homes, shared));
        out.0 = self.shown_behind(callee, first, out.0, self.ty(e), Into::Result);
        self.fills_by_a_value = before;
        let given = self.places_given_back(callee, first, self.ty(e));
        out.0.top = self.union(out.0.top, given);
        if let Some(places) = self.known_places_behind(e, callee, sig, out.0) {
            out.0 = Val { top: places, ..out.0 };
            self.lent.takes_all();
        }
        self.note_whether_lent(e, callee, sig, list, first);
        let span = self.span(e);
        if self.diags[known..].iter().any(|d| d.code == "E0504") && self.pending[first..].iter().any(|op| op.ty.has(flags::PARAM)) {
            self.check_homes(callee, sig, list, first);
        }
        if self.diags.len() == known && !self.reported.iter().any(|r| r.1 == span) {
            self.check_homes(callee, sig, list, first);
            self.give_to_services(callee, sig, targs, first, self.span(e));
        }
        self.callee = DefId::NONE;
        self.note_what_is_only_lent(e, list, first);
        self.lent.end(of_the_call_around);
        self.parts_of_a_call(e, parts, first);
        self.watch_what_a_part_is_of(e, first);
        self.pending.truncate(base);
        self.raised = self.reach;
        if self.ty(e) == Ty::NEVER {
            self.reach = false;
        }
        out
    }

    fn origins_of(&self, callee: Callee, sig: Option<&FnSig>) -> Vec<Origin> {
        let Callee::Value(f) = callee else { return sig.map_or(vec![], |s| s.from.to_vec()) };
        let none = Generics::default();
        let t = self.called_type(f);
        match t.kind() {
            TyKind::Closure(d, i, _) if d == self.def => self.b.closures[ClosureId(i)].from.clone(),
            _ => flow::callback_type(t, self.sig.map_or(&none, |s| &s.generics)).map_or(vec![], |ft| ft.from.to_vec()),
        }
    }
    fn check_asked(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize) {
        if !self.reach || self.lasts_forever || self.runs_while_compiling() {
            return;
        }
        for o in self.origins_of(callee, sig).into_iter().filter(|o| o.is_asked()) {
            let Some(op) = self.pending.get(first + o.into as usize).copied() else { continue };
            let held = [OWNED, TOP, DEEP].map(|slot| self.slot(&op, slot, false, false)).into_iter().fold(Set::EMPTY, |all, s| self.union(all, s));
            if let Some(t) = self.s.sets.get(held).first().copied() {
                let of = named(callee);
                self.report_too_short(t, Lasting::Param { of, index: o.into as usize, ty: op.ty }, op.expr);
            }
        }
    }
    fn empty(&mut self, e: ExprId) {
        let ExprKind::Local(l) = self.b.exprs[e].kind else { return };
        let i = l.0 as usize;
        let c = self.s.state.cells[i];
        let is_here = self.runs.last().is_none_or(|r| self.s.state.born[i] > r.born);
        let is_whole = c.gone.is_empty() && !self.is_sliced(l) && (c.poison == 0 || self.events[c.poison as usize].in_content);
        if self.reach && is_here && is_whole && matches!(self.b.locals[l].kind, LocalKind::Var | LocalKind::Param(Mode::Mut | Mode::Move)) {
            self.s.state.set(i, Cell { poison: 0, val: Val { top: Set::EMPTY, deep: Set::EMPTY, ..c.val }, ..c });
        }
    }
    fn services_used(&mut self, callee: Callee, sig: Option<&FnSig>, targs: Tys, span: Span) {
        if let Callee::Service { service, .. } = callee {
            self.use_service(service, span);
        }
        for s in self.handed_over(callee, sig) {
            self.use_service(s.subst(targs), span);
        }
        if let Callee::Value(f) = callee {
            self.callback_runs(f);
        }
    }
    pub fn is_closure_made_since(&self, f: ExprId, begun: u32) -> bool {
        let ExprKind::Local(l) = self.b.exprs[f].kind else { return false };
        matches!(self.ty(f).kind(), TyKind::Closure(..)) && self.s.state.born[l.0 as usize] > begun
    }
    pub fn own_runs(&self, t: Ty) -> Callbacks {
        match (self.sig, t.erase_views().kind()) {
            (Some(sig), TyKind::Param(k, _)) => self.own.of_generic(sig, k as usize),
            _ => Callbacks::IN_TURN,
        }
    }
    fn callers_know_it_crosses(&self, t: Ty) -> bool {
        let Some(sig) = self.sig.filter(|_| self.own.crosses()) else { return false };
        !t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if !self.own.of_generic(sig, k as usize).crosses()))
    }
    fn check_errors_beside(&mut self, f: ExprId, sig: Option<&FnSig>, i: usize, targs: Tys, callee: Callee) {
        let (Some(sig), Callee::Fn { def, .. }) = (sig, callee) else { return };
        let raised = match self.called_type(f).kind() {
            TyKind::Closure(d, c, _) if d == self.def => self.b.closures[ClosureId(c)].fails.clone(),
            _ => flow::callback_type(self.ty(f), self.sig.map_or(&Generics::default(), |s| &s.generics)).map_or(vec![], |ft| ft.fails.to_vec()),
        };
        if let Some(t) = crate::beside::raises_more(self.p, sig, i, targs, &raised) {
            self.report_error_beside(t, def, self.span(f));
        }
    }
    pub fn check_shared_by_threads(&mut self, sig: &FnSig, given: &Given, targs: Tys, span: Span) {
        let mut seen = vec![];
        let crossing: Vec<bool> = (0..sig.generics.params.len()).map(|k| given.of_generic(sig, k).crosses()).collect();
        let (reached, endless) = self.reached_through(sig, targs, &|t| given.all_cross() || t.any(&mut |x| matches!(x.kind(), TyKind::Param(k, _) if crossing.get(k as usize) == Some(&true))));
        if let Some(t) = endless {
            return self.report_confined(t, LocalId::NONE, true, span);
        }
        let given_away = targs.iter().enumerate().filter(|(k, _)| crossing.get(*k) != Some(&false)).map(|x| *x.1);
        let mut work: Vec<(Ty, LocalId)> = given_away.chain(reached).map(|t| (t, LocalId::NONE)).collect();
        while let Some((t, holder)) = work.pop() {
            t.any(&mut |x| {
                if let TyKind::Closure(_, i, _) = x.kind()
                    && !seen.contains(&i)
                    && let Some(c) = self.b.closures.raw.get(i as usize)
                {
                    seen.push(i);
                    work.extend(c.captures.iter().map(|q| (self.b.locals[q.local].ty, q.local)));
                }
                false
            });
            if matches!(t.kind(), TyKind::Closure(..)) {
                continue;
            }
            if self.is_callback(t) && !matches!(t.kind(), TyKind::Fn(_)) {
                continue;
            }
            let k = self.props(t);
            if k & props::CONFINED != 0 || k & props::GENERIC != 0 && !self.callers_know_it_crosses(t) {
                return self.report_confined(t, holder, k & props::CONFINED != 0, span);
            }
        }
    }
    fn reached_through(&self, sig: &FnSig, targs: Tys, crosses: &dyn Fn(Ty) -> bool) -> (Vec<Ty>, Option<Ty>) {
        let p = self.p;
        let env = self.sig.map_or(&[][..], |s| &s.generics.bounds);
        let mut known: Vec<(Ty, TraitRef, u32, Ty)> = sig.generics.bounds.iter().filter(|b| crosses(b.ty)).map(|b| (b.ty.subst(targs), TraitRef { def: b.trait_.def, args: subst_tys(b.trait_.args, targs) }, 0, b.ty.subst(targs))).collect();
        let mut out = vec![];
        let mut next = 0;
        while let Some((of, t, depth, whose)) = known.get(next).copied() {
            next += 1;
            for t in resolve::with_supers(p, of, t) {
                for name in p.traits.get(&t.def).map_or(&[][..], |t| &t.assoc) {
                    let asked = Ty::new(TyKind::Assoc { of, trait_: t.def, args: t.args, name: *name });
                    let found = resolve::normalize_in(p, env, asked);
                    if !out.contains(&found) {
                        out.push(found);
                    }
                    for more in resolve::promised(p, asked) {
                        if known.iter().any(|k| (k.0, k.1) == (found, more)) {
                            continue;
                        }
                        if resolve::too_far(found, depth + 1) {
                            return (out, Some(whose));
                        }
                        known.push((found, more, depth + 1, whose));
                    }
                }
            }
        }
        (out, None)
    }
    pub fn check_given_callback(&mut self, f: ExprId, repeated: bool, overlap: Callbacks, entered: Option<Entered>) {
        match self.called_type(f).kind() {
            TyKind::Closure(_, i, _) => {
                if repeated && overlap.meets_itself() && self.stateful.contains(i as usize) {
                    return self.report_overlap_state(f, overlap);
                }
                for k in 0..self.served.len() {
                    let (c, service) = self.served[k];
                    if c.0 == i && service == Ty::ERROR {
                        if let Some(running) = entered.filter(|r| r.at == 0) {
                            return self.report_callback_reentry(f, running.service);
                        }
                    } else if c.0 == i {
                        self.check_shared_service(service, self.provided_at(service), overlap, entered, self.span(f));
                    }
                }
            }
            TyKind::Fn(FnTy { kind: FnKind::Owned | FnKind::Address, .. }) => {}
            _ if !self.is_callback(self.ty(f)) => {}
            _ => {
                let asked = if repeated { overlap } else { overlap.of_one_run() };
                if !self.own_runs(self.ty(f)).covers(asked) {
                    self.report_overlap_state(f, asked);
                }
                if let Some(running) = entered.filter(|r| r.at == 0) {
                    self.report_callback_reentry(f, running.service);
                }
            }
        }
    }
    pub fn check_owned_origins(&mut self, given: ExprId, wanted: &FnTy) {
        let none = Generics::default();
        let wanted = Builder { p: self.p, props: &mut self.s.props }.of_callback(wanted, self.sig.map_or(&none, |s| &s.generics));
        self.check_given_origins(given, &wanted, 0);
    }
    pub fn closure_given_by(&self, given: ExprId) -> Option<ClosureId> {
        if let ExprKind::Coerce(Coercion::Closure, x) = self.b.exprs[given].kind {
            return self.closure_given_by(x);
        }
        if let TyKind::Closure(d, i, _) = self.called_type(given).kind() {
            return (d == self.def).then_some(ClosureId(i));
        }
        let ExprKind::Local(l) = self.b.exprs[given].kind else { return None };
        let is_fixed = !self.b.locals[l].may_change() && self.param_index(l).is_none();
        self.first_value_of(l).filter(|e| is_fixed && *e != given).and_then(|e| self.closure_given_by(e))
    }
    fn shown_by_its_closure(&self, callee: Callee, contract: &Flow, sink: Sink, which: usize) -> Sink {
        let Callee::Value(f) = callee else { return sink };
        let Some(c) = self.closure_given_by(f).filter(|_| contract.from.is_empty()) else { return sink };
        let hidden = flow::sources_of(!0) & !self.shows[c.0 as usize][which];
        [sink[OWNED], sink[TOP] & !hidden, sink[DEEP] & !hidden]
    }
    fn closures_inside(&mut self, (callee, sig, targs): (Callee, &FnSig, Tys), list: &[Arg], first: usize, named: &mut Vec<(usize, Shows, Callback)>) {
        for (g, q) in sig.generics.params.iter().enumerate() {
            let Some(TyKind::Closure(d, c, _)) = targs.get(g).map(|t| t.kind()) else { continue };
            if d != self.def || self.shows[c as usize] == [0; 2] {
                continue;
            }
            let own = Ty::param(g as u32, q.name);
            let Some(ft) = flow::callback_type(own, &sig.generics) else { continue };
            if sig.params.iter().any(|q| q.ty.erase_views() == own) {
                continue;
            }
            let cb = Builder { p: self.p, props: &mut self.s.props }.callback_inside(ft, sig);
            let of = Shows::Inside(ClosureId(c));
            let shown = self.shown_of_arguments(of, &cb.body);
            if shown == [0; 2] {
                continue;
            }
            for (i, a) in list.iter().enumerate().filter(|(i, _)| sig.params.get(*i).is_some_and(|q| flow::leads_to_callback(q.ty, own, &sig.generics))) {
                let is_known = named.iter().any(|x| x.0 == i && matches!(x.1, Shows::Inside(k) if k.0 == c));
                if !is_known && !self.is_reported_at(a.value) {
                    let lends = |c: &mut Self| c.lends_of_its_own(callee, i, first);
                    self.check_shown_of_arguments(a.value, &cb, shown, &lends);
                    named.push((i, of, cb.clone()));
                }
            }
        }
    }
    fn shown_of_arguments(&mut self, given: Shows, wanted: &Flow) -> [Sources; 2] {
        let shown = match given {
            Shows::Inside(c) => self.shows[c.0 as usize],
            Shows::Given(e) => match self.closure_given_by(e) {
                Some(c) => self.shows[c.0 as usize],
                None => {
                    let has = self.value_contract(e);
                    [has.result, has.error].map(|s| s[OWNED] | s[TOP] | s[DEEP])
                }
            },
        };
        let known = [wanted.result, wanted.error].map(|s| s[OWNED] | s[TOP] | s[DEEP]);
        [0, 1].map(|i| shown[i] & !known[i] & flow::sources_of(!0) & !flow::PLACES)
    }
    fn is_reported_at(&self, e: ExprId) -> bool {
        let span = self.span(e);
        self.reported.iter().any(|r| r.1 == span)
    }
    fn check_shown_of_arguments(&mut self, given: ExprId, cb: &Callback, shown: [Sources; 2], lends: &dyn Fn(&mut Self) -> bool) {
        for (into, shown) in [Origin::RESULT, Origin::ERROR].into_iter().zip(shown) {
            let is_lent = |(i, a): &(usize, &flow::Argument)| [TOP, DEEP].iter().any(|slot| a.explicit >> slot & 1 != 0 && shown & source(*i, *slot) != 0);
            let more = cb.params.iter().enumerate().take(MAX_PARAMS).filter(is_lent).fold(0, |a, (i, _)| a | 1u32 << i);
            if more != 0 && self.reach && !self.is_reported_at(given) && lends(self) {
                return self.report_lent_callback(given, into, more);
            }
        }
    }
    fn pass_through_values(&mut self, (callee, sig, contract): (Callee, Option<&FnSig>, &Flow), named: &[(usize, Shows, Callback)], first: usize, (services, own): (Set, Set)) {
        loop {
            let mut grew = false;
            for (at, given, cb) in named {
                let [result, error] = self.shown_of_arguments(*given, &cb.body);
                let shown = result | error;
                if shown == 0 {
                    continue;
                }
                let params = self.params_of_callback(*given);
                for (j, (t, a)) in params.into_iter().zip(&cb.params).enumerate().filter(|(j, _)| shown & flow::sources_of(1 << j) != 0) {
                    let handed = self.handed_on((callee, sig, contract), (*at, j), (t, a), first, (services, own));
                    let slot = |slot: usize, s: Set| if shown & source(j, slot) != 0 { s } else { Set::EMPTY };
                    let mut views = Val { owned: Set::EMPTY, top: slot(TOP, handed.top), deep: slot(DEEP, handed.deep), home: Set::EMPTY, beside: Set::EMPTY }.views(&mut self.s.sets);
                    if [TOP, DEEP].iter().any(|slot| a.explicit >> slot & 1 != 0 && shown & source(j, *slot) != 0) {
                        let lenders: Vec<Operand> = self.pending[first..].iter().filter(|op| !self.is_callback_operand(op)).copied().collect();
                        for op in lenders {
                            let lent = [TOP, DEEP, PLACE].map(|slot| self.slot(&op, slot, false, false));
                            views = lent.into_iter().fold(views, |a, s| self.union(a, s));
                        }
                    }
                    let more = Val { owned: slot(OWNED, handed.owned), top: views, deep: views, home: Set::EMPTY, beside: handed.beside };
                    let was = self.pending[first + at].val;
                    let now = self.join(was, more);
                    grew |= now != was;
                    self.pending[first + at].val = now;
                    if matches!(given, Shows::Inside(_)) && let Some(pl) = self.pending[first + at].place {
                        let val = self.join(pl.val, more);
                        self.pending[first + at].place = Some(Place { val, ..pl });
                    }
                }
            }
            if !grew {
                break;
            }
        }
    }
    fn params_of_callback(&self, given: Shows) -> Vec<Ty> {
        let (closure, given) = match given {
            Shows::Inside(c) => (Some(c), ExprId::NONE),
            Shows::Given(e) => (self.closure_given_by(e), e),
        };
        if let Some(c) = closure {
            return self.b.closures[c].params.iter().map(|q| self.b.locals[q.local].ty).collect();
        }
        let t = self.called_type(given);
        flow::callback_type(t, self.sig.map_or(&Generics::default(), |s| &s.generics)).map_or(vec![], |ft| ft.params.iter().map(|q| q.1).collect())
    }
    fn check_given_origins(&mut self, given: ExprId, wanted: &Flow, open: u32) {
        let is_known = matches!(self.ty(given).kind(), TyKind::Closure(d, ..) if d == self.def) || self.is_callback(self.ty(given));
        if !self.reach || !is_known && !self.called_type(given).is_address() {
            return;
        }
        let has = self.value_contract(given);
        if has.params.len() != wanted.params.len() {
            return;
        }
        let shows = self.closure_given_by(given).filter(|_| self.closure_in(given).is_none()).map_or([!0; 2], |c| self.shows[c.0 as usize]);
        let shown = |into: u32, i: u32| into < Origin::ERROR || i as usize >= flow::MAX_PARAMS || shows[(into == Origin::ERROR) as usize] & flow::sources_of(1 << i) != 0;
        for (into, has, wanted) in [(Origin::RESULT, has.result, wanted.result), (Origin::ERROR, has.error, wanted.error)] {
            let more = (0..flow::MAX_PARAMS).filter(|i| shown(into, *i as u32) && (has[TOP] | has[DEEP]) & !(wanted[TOP] | wanted[DEEP]) & source(*i, PLACE) != 0).fold(0, |a, i| a | 1u32 << i);
            if more != 0 {
                return self.report_wide_callback(given, into, more);
            }
        }
        if !is_known {
            return;
        }
        if let Some(i) = (0..has.params.len() as u32).find(|i| has.shows_captured(*i) && !wanted.shows_captured(*i)) {
            return self.report_kept_capture(given, i);
        }
        if has.from.is_empty() && wanted.from.is_empty() {
            return;
        }
        for into in (0..has.params.len() as u32).chain([Origin::RESULT]) {
            let (stated, asked) = (has.sources(into), wanted.sources(into));
            let allowed = match asked {
                Some(_) => wanted.views_from(into),
                None if into == Origin::RESULT || stated.is_none() => continue,
                None => wanted.views_from(into) | open,
            };
            let own = if into == Origin::RESULT { 0 } else { 1u32 << into };
            let more = flow::bits((has.views_from(into) & !allowed & !own) as u64).filter(|i| shown(into, *i as u32)).fold(0, |a, i| a | 1u32 << i);
            if more != 0 {
                return self.report_wide_callback(given, into, more);
            }
        }
    }
    pub fn is_callback(&self, t: Ty) -> bool {
        !t.is_address() && flow::callback_type(t, self.sig.map_or(&Generics::default(), |s| &s.generics)).is_some()
    }
    fn check_running_arguments(&mut self, sig: &FnSig, targs: Tys, first: usize) {
        for (i, q) in sig.params.iter().enumerate() {
            let Some(op) = self.pending.get(first + i).copied() else { continue };
            let (Some(pl), Mode::Mut) = (op.place, op.mode) else { continue };
            if !op.running || !self.reach || self.can_move_running(op.ty) || self.leaves_in_place(&sig.generics, q.ty, targs) {
                continue;
            }
            self.report_started(&pl, self.span(op.expr));
        }
    }
    fn leaves_in_place(&self, g: &Generics, t: Ty, targs: Tys) -> bool {
        !t.any(&mut |x| {
            let TyKind::Param(i, _) = x.kind() else { return false };
            let given = targs.get(i as usize).copied().unwrap_or(Ty::ERROR);
            given == Ty::ERROR || !self.can_move_running(given) && !(self.is_iterator(g, x) && self.runs_in_place(given))
        })
    }
    pub fn is_iterator(&self, g: &Generics, t: Ty) -> bool {
        is_iterator(self.p, g, t)
    }
    fn runs_in_place(&self, t: Ty) -> bool {
        let TyKind::Adt(d, args) = t.kind() else { return matches!(t.kind(), TyKind::Opaque(..) | TyKind::Param(..) | TyKind::Assoc { .. }) };
        let Some(iter) = self.p.lang.items.get(&sym::ITER).copied() else { return true };
        note(Read::around(iter));
        resolve::candidates(self.p, iter, t).map(|i| &self.p.impls[&i]).all(|im| match im.ty.kind() {
            TyKind::Adt(of, pattern) if of == d => pattern.iter().zip(args).all(|(p, a)| self.can_move_running(*a) || self.is_iterator(&im.generics, *p) && self.runs_in_place(*a)),
            _ => true,
        })
    }

    pub fn takes_no_memory(&self, c: ClosureId) -> bool {
        self.b.closures[c].captures.is_empty() && self.b.closures[c].needs.is_empty()
    }
    pub fn took_nothing_to_give_back(&mut self, t: Ty) -> bool {
        const OWNERS: u32 = props::O | props::GROWS | props::GENERIC | props::RAW | props::HOLDS_RUNS | props::SHARED | props::REFS;
        let TyKind::Closure(d, c, _) = t.kind() else { return self.props(t) & OWNERS == 0 };
        let b = self.b;
        d == self.def && b.closures[ClosureId(c)].needs.is_empty() && b.closures[ClosureId(c)].captures.iter().all(|q| q.ghost || self.took_nothing_to_give_back(b.locals[q.local].ty))
    }
    pub fn boxes_nothing(&self, e: ExprId) -> bool {
        match self.ty(e).kind() {
            TyKind::Closure(d, c, _) => d == self.def && self.takes_no_memory(ClosureId(c)),
            _ => self.closure_in(e).is_none_or(|(c, _)| self.takes_no_memory(c)),
        }
    }
    pub fn home_of_what_it_gives(&self, op: &Operand) -> Set {
        match self.closure_in(op.expr).map(|(c, _)| self.made_by[c.0 as usize]) {
            Some(home) if !home.is_empty() => home,
            _ => op.val.home,
        }
    }
    pub fn closure_in(&self, e: ExprId) -> Option<(ClosureId, bool)> {
        match self.b.exprs[e].kind {
            ExprKind::Closure(c) => Some((c, false)),
            ExprKind::Coerce(Coercion::Closure, x) => self.closure_in(x).map(|c| (c.0, true)),
            _ => None,
        }
    }
    pub fn callee_value(&mut self, f: ExprId) -> Val {
        if !self.is_place(f) {
            return self.expr(f);
        }
        let pl = self.place(f);
        let declared = flow::callback_type(self.ty(f), self.sig.map_or(&Generics::default(), |s| &s.generics)).map(|ft| ft.kind == FnKind::Once);
        let goes_with_a_task = self.homes.as_ref().is_some_and(|h| h.goes_with_a_task(f));
        if declared.unwrap_or_else(|| self.runs_once(self.ty(f))) || goes_with_a_task {
            let callback = Place { reach: Reach::Owned, ..pl };
            let taken = if declared.is_some() && matches!(self.b.exprs[f].kind, ExprKind::Local(l) if matches!(self.b.locals[l].kind, LocalKind::Param(_))) { &callback } else { &pl };
            self.note_moving(taken, f);
            let v = self.move_out(taken, self.ty(f), self.span(f));
            if let Some(homes) = self.homes.as_mut() {
                homes.moving = false;
            }
            if goes_with_a_task {
                self.note_handed_from(f, v.home);
            }
            return v;
        }
        self.access(&pl, if self.is_stateful(self.ty(f)) { Access::Borrow } else { Access::Read }, self.span(f));
        self.load(&pl, f)
    }
    pub fn is_stateful(&self, t: Ty) -> bool {
        match t.kind() {
            TyKind::Closure(_, i, _) => self.stateful.contains(i as usize),
            _ => !self.own_runs(t).meets_itself() && flow::callback_type(t, self.sig.map_or(&Generics::default(), |s| &s.generics)).is_some_and(|ft| ft.kind == FnKind::Many),
        }
    }

    pub fn runs_once(&self, t: Ty) -> bool {
        matches!(t.kind(), TyKind::Closure(_, i, _) if self.single_use.contains(i as usize) || self.b.closures.raw.get(i as usize).is_some_and(|c| c.kind == FnKind::Once))
    }
    fn check_reuse_in_a_box(&mut self, e: ExprId) {
        if let (ExprKind::Coerce(Coercion::Closure, x), TyKind::Fn(ft)) = (self.b.exprs[e].kind, self.ty(e).kind())
            && ft.kind != FnKind::Once
            && self.runs_once(self.ty(x))
            && self.reach
        {
            self.report_single_use_of_a_kept(x);
        }
    }
    pub fn check_reuse(&mut self, e: ExprId, kind: FnKind) {
        if kind != FnKind::Once && self.runs_once(self.ty(e)) && self.reach {
            self.report_single_use(e);
        }
    }
    fn expected_types(&self, callee: Callee, sig: Option<&'a FnSig>, targs: Tys) -> Option<Expected<'a>> {
        if let Callee::Value(f) = callee {
            let none = Generics::default();
            return flow::callback_type(self.called_type(f), self.sig.map_or(&none, |s| &s.generics)).map(Expected::Callback);
        }
        sig.map(|s| Expected::Declared(&s.params, targs))
    }
    fn argument(&mut self, a: &Arg, wanted: Ty) {
        let idle = std::mem::take(&mut self.idle);
        let (e, t) = (a.value, self.ty(a.value));
        if a.mode == Mode::Read
            && let TyKind::View(content) = t.kind()
            && wanted == content
        {
            let pl = self.place_or_temp(e);
            let pl = self.through_view(pl, e);
            self.access(&pl, Access::Read, self.span(e));
            self.hold_place(pl, Mode::Read, e);
            self.pending.last_mut().unwrap().ty = content;
            return;
        }
        if let (Mode::Read, ExprKind::Local(l)) = (a.mode, self.b.exprs[e].kind)
            && self.is_fixed_closure(l)
        {
            let pl = self.place(e);
            self.access(&pl, Access::Read, self.span(e));
            let v = self.load(&pl, e);
            self.hold(v, e);
            return;
        }
        let sliced = matches!(t.kind(), TyKind::Slice(_) | TyKind::Str);
        match a.mode {
            Mode::Mut => {
                let lends = sliced && (t != Ty::STR || matches!(self.b.exprs[e].kind, ExprKind::Coerce(..)));
                let pl = self.element_or_place(e);
                self.require_mutable(&pl, e);
                let running = self.is_running(&pl);
                if !idle {
                    self.start_iterator(&pl, e);
                }
                self.hold_address(pl, Mode::Mut, e);
                let op = self.pending.last_mut().unwrap();
                (op.sliced, op.running) = (lends, running);
            }
            Mode::Read if !is_scalar(t) && (!t.always_copy() || matches!(t.kind(), TyKind::Array(..) | TyKind::Tuple(_))) => {
                let pl = self.place_or_temp(e);
                self.access(&pl, Access::Read, self.span(e));
                self.hold_place(pl, Mode::Read, e);
            }
            Mode::Read if matches!(self.b.exprs[e].kind, ExprKind::Coerce(c, b) if self.reborrows(c, e, b)) || self.exclusive_slice(e) => {
                let pl = if sliced { self.elements(e) } else { self.place(e) };
                self.access(&pl, Access::Read, self.span(e));
                self.hold_place(pl, Mode::Read, e);
                self.pending.last_mut().unwrap().sliced = true;
            }
            _ => self.operand_value(e),
        }
    }

    fn activate(&mut self, e: ExprId, callee: Callee, first: usize) {
        let n = self.pending.len();
        for i in first..n {
            let op = self.pending[i];
            let (Some(pl), Mode::Mut, 0) = (op.place, op.mode, op.poison) else { continue };
            for j in first..n {
                let other = self.pending[j];
                if i == j || other.poison != 0 || other.mode == Mode::Mut && j < i {
                    continue;
                }
                if let Some(q) = other.place
                    && pl.root != NOWHERE
                    && pl.root == q.root
                    && pl.path.overlaps(q.path)
                    && !self.provably_disjoint(op.expr, other.expr)
                {
                    if other.mode == Mode::Read && !other.sliced && self.is_copy(other.ty) && self.b.is_inside(op.expr, other.expr) {
                        let v = self.load(&q, other.expr);
                        let copied = self.temp_place(other.expr, v);
                        (self.pending[j].place, self.pending[j].val) = (Some(copied), v);
                        continue;
                    }
                    self.report_overlap(&op, &other, self.span(e));
                    return;
                }
            }
            self.siblings = first;
            self.access(&pl, Access::Borrow, self.span(op.expr));
            self.siblings = usize::MAX;
        }
        self.mark_pointers(first, self.span(e));
        self.given_back_behind(callee, first, self.span(e));
        self.writes_behind_arguments(e, callee, first);
        for i in first..n {
            let op = self.pending[i];
            self.check_operand(&op);
        }
    }
    fn provably_disjoint(&self, a: ExprId, b: ExprId) -> bool {
        match (self.b.exprs[a].kind, self.b.exprs[b].kind) {
            (ExprKind::Field(x, i), ExprKind::Field(y, j)) => i == j && self.provably_disjoint(x, y),
            (ExprKind::Coerce(_, x), _) => self.provably_disjoint(x, b),
            (_, ExprKind::Coerce(_, y)) => self.provably_disjoint(a, y),
            (ExprKind::Index(x, i), ExprKind::Index(y, j)) => self.same_place(x, y) && self.apart(i, j),
            (ExprKind::Slice { base: x, lo, hi, inclusive }, ExprKind::Slice { base: y, lo: lo2, hi: hi2, inclusive: inclusive2 }) => {
                self.same_place(x, y) && (hi.is_some() && lo2.is_some() && self.less(hi, lo2, inclusive) || hi2.is_some() && lo.is_some() && self.less(hi2, lo, inclusive2))
            }
            (ExprKind::Index(x, i), ExprKind::Slice { base: y, lo, hi, inclusive }) | (ExprKind::Slice { base: y, lo, hi, inclusive }, ExprKind::Index(x, i)) => {
                self.same_place(x, y) && (lo.is_some() && self.less(i, lo, true) || hi.is_some() && self.less(hi, i, inclusive))
            }
            _ => false,
        }
    }
    fn same_place(&self, a: ExprId, b: ExprId) -> bool {
        match (self.b.exprs[a].kind, self.b.exprs[b].kind) {
            (ExprKind::Local(x), ExprKind::Local(y)) => x == y,
            (ExprKind::Field(x, i), ExprKind::Field(y, j)) => i == j && self.same_place(x, y),
            (ExprKind::Coerce(c, x), ExprKind::Coerce(d, y)) => c == d && self.same_place(x, y),
            _ => false,
        }
    }
    pub fn slot_of(&mut self, op: &Operand, slot: usize) -> Set {
        self.slot(op, slot, true, false)
    }
    pub fn slot(&mut self, op: &Operand, slot: usize, wraps: bool, exclusive: bool) -> Set {
        let views = |c: &mut Self, v: Val| v.views(&mut c.s.sets);
        let exclusive = exclusive && op.mode == Mode::Mut;
        if slot == OWNED && (op.sliced || is_view(op.ty) || matches!(op.ty.kind(), TyKind::Slice(_))) && self.gives_memory(op.ty) {
            let v = op.place.map_or(op.val, |pl| pl.val);
            let held = v.all(&mut self.s.sets);
            return self.regions(held);
        }
        match (op.place, slot) {
            (Some(pl), PLACE) => {
                let s = self.borrow(&pl, exclusive);
                self.union(s, pl.val.owned)
            }
            (Some(pl), TOP) if op.sliced => self.borrow(&pl, exclusive),
            (Some(pl), DEEP) if op.sliced => self.kept_behind(pl.val, content_of(op.ty)),
            (Some(_), OWNED) if op.sliced => Set::EMPTY,
            (_, OWNED) => op.val.owned,
            (_, TOP) => op.val.top,
            (_, DEEP) if wraps && !matches!(op.ty.kind(), TyKind::Opaque(..) | TyKind::Param(..)) => views(self, op.val),
            (_, DEEP) if crate::shared::content(op.ty) != op.ty => {
                let owners = self.owners_of_what_is_hidden(op.val.top, op.ty);
                self.union(op.val.deep, owners)
            }
            (_, DEEP) => op.val.deep,
            _ => Set::EMPTY,
        }
    }
    fn views_owned_memory(&mut self, t: Ty) -> bool {
        let body = self.b;
        match t.kind() {
            TyKind::Closure(_, i, _) if let Some(c) = body.closures.raw.get(i as usize) => {
                let changed = c.params.iter().filter(|q| q.mode == Mode::Mut).map(|q| body.locals[q.local].ty);
                changed.chain([c.ret]).chain(c.fails.iter().copied()).any(|t| self.props(t) & (props::O | props::VIEWS_OWNED) != 0)
            }
            _ => self.props(t) & props::VIEWS_OWNED != 0,
        }
    }
    pub fn item_of(&self, t: Ty) -> Option<Ty> {
        let TyKind::Opaque(f, args) = t.kind() else { return None };
        Some(dream_sema::resolve::normalize(self.p, self.p.opaque.get(&f)?.item.subst(args)))
    }
    pub fn gives_memory_by_a_function(&mut self, t: Ty) -> bool {
        Builder { p: self.p, props: &mut self.s.props }.holds_what_gives_memory(t)
    }
    fn gives_memory(&mut self, t: Ty) -> bool {
        if self.gives_memory_by_a_function(t) {
            return true;
        }
        let body = self.b;
        let inside = self.own_closures_in(t);
        inside.into_iter().filter_map(|c| body.closures.raw.get(c as usize)).any(|c| [c.ret].iter().chain(c.fails.iter()).any(|t| self.props(*t) & props::O != 0))
    }
    fn only_reads(&mut self, op: &Operand, slot: usize, lent: bool) -> bool {
        if let Some(item) = self.item_of(op.ty) {
            let item = item.subst(&self.copied);
            return self.props(item) & (props::O | props::SHARED_OWNERS) == 0;
        }
        let k = self.props(op.ty);
        let through_views = slot != OWNED && (lent || !op.sliced && !matches!(op.ty.kind(), TyKind::Slice(_))) && k & props::EXCLUSIVE == 0;
        k & (props::SHARED_OWNERS | props::SHARED) == 0 && (op.mode == Mode::Read || through_views) && !self.gives_memory(op.ty)
    }
    fn gather(&mut self, from: Sources, into: usize, shares: bool, cx: &Site, places: bool, seen: Option<&Viewed>) -> Set {
        let mut out = Set::EMPTY;
        if from & PRODUCED != 0 && cx.has_callee {
            let op = self.pending[cx.first - 1];
            let none = Generics::default();
            let keeps_its_own = into == OWNED && !shares && flow::callback_type(op.ty, self.sig.map_or(&none, |s| &s.generics)).is_some_and(|ft| ft.kind == FnKind::Owned);
            for slot in [OWNED, DEEP] {
                if from & PRODUCED & source(CALLEE, slot) != 0 && !keeps_its_own {
                    let s = self.slot(&op, slot, false, false);
                    let s = self.only_what_may_be_seen(&op, (s, slot), seen);
                    let s = if into == OWNED && slot == DEEP && !shares && self.closure_given_by(op.expr).is_some() { self.without_what_is_viewed(s) } else { s };
                    out = self.union(out, s);
                }
            }
        }
        let anywhere = from & ANYWHERE != 0;
        let given = self.pending.len() - cx.first;
        for (i, slot) in (0..if anywhere { given } else { given.min(MAX_PARAMS) }).flat_map(|i| (OWNED..=PLACE).map(move |slot| (i, slot))) {
            if !anywhere && from & source(i, slot) == 0 {
                continue;
            }
            let op = self.pending[cx.first + i];
            if slot == PLACE && !(places || self.lends(op.ty)) || into == OWNED && slot != OWNED && (!self.views_owned_memory(op.ty) || self.holds_what_gives_no_cell(op.ty)) {
                continue;
            }
            if matches!(slot, OWNED | PLACE) && !op.sliced && seen.is_some_and(|v| v.never_looks_into(self.p, op.ty)) {
                continue;
            }
            if into == OWNED && !shares && (self.only_reads(&op, slot, cx.reads.checked_shr(i as u32).is_some_and(|r| r & 1 != 0)) || slot == DEEP && self.is_callback_operand(&op)) {
                continue;
            }
            if slot == PLACE && cx.texts && self.lends_nothing_of_its_own(&op) {
                continue;
            }
            let s = self.slot(&op, slot, cx.wraps.checked_shr(i as u32).is_some_and(|w| w & 1 != 0), cx.exclusive);
            let s = if into == OWNED && slot != OWNED { self.without_who_owns_nothing(s) } else { s };
            let s = self.only_what_may_be_seen(&op, (s, slot), seen);
            self.lent.takes(i, s);
            out = self.union(out, s);
        }
        if from & ALLOC != 0 {
            out = self.union(out, cx.alloc);
        }
        if from & SERVICES != 0 {
            out = self.union(out, cx.services);
        }
        out
    }
    fn without_what_is_viewed(&mut self, s: Set) -> Set {
        let tokens = &self.s.tokens;
        self.s.sets.filter(s, |t| !matches!(tokens.all[t as usize], Token::Loan { .. }) && !matches!(tokens.all[t as usize], Token::Param { slot, .. } if slot as usize != OWNED))
    }
    fn only_what_may_be_seen(&mut self, op: &Operand, (held, slot): (Set, usize), seen: Option<&Viewed>) -> Set {
        let Some(seen) = seen.filter(|v| v.knows_no_callback()) else { return held };
        let Some(id) = self.closure_given_by(op.expr) else { return held };
        if slot != OWNED {
            let items = self.items_by[id.0 as usize].filter(|_| slot != PLACE && self.closure_in(op.expr).is_some());
            return items.unwrap_or(held);
        }
        let c = &self.b.closures[id];
        let changed = c.params.iter().filter(|q| q.mode == Mode::Mut).map(|q| self.b.locals[q.local].ty);
        let given: Vec<Ty> = changed.chain([c.ret]).chain(c.fails.iter().copied()).collect();
        let is_out_of_sight = |c: &mut Self, t: Ty| {
            let owns_nothing = |c: &mut Self, item: Ty| c.props(item) & (props::O | props::SHARED_OWNERS) == 0;
            t == Ty::NEVER || seen.never_looks_into(c.p, t) || c.item_of(t).is_some_and(|item| owns_nothing(c, item) || seen.never_looks_into(c.p, item))
        };
        if given.into_iter().all(|t| is_out_of_sight(self, t)) {
            return Set::EMPTY;
        }
        let is_known = self.closure_in(op.expr).is_some() || self.shows[id.0 as usize] == [0; 2];
        if is_known { self.owned_by[id.0 as usize] } else { held }
    }
    fn puts_what_it_gets_in(&mut self, callee: Callee, sig: Option<&FnSig>, contract: &Flow, first: usize, i: usize) -> bool {
        if !self.reach || contract.params.get(i - first).is_none_or(|s| *s == [0; 3]) {
            return false;
        }
        let is_written = is_written_for(callee, sig, contract, first, i);
        let cells = self.cells_handed_out_by(self.pending[i].ty);
        cells.iter().any(|t| is_written || !crate::shared::is_generic(*t)) && self.may_fill_cells(callee)
    }
    fn put_in_by_what_it_is_bound_to(&mut self, callee: Callee, sig: &FnSig, contract: &Flow, i: usize) -> Option<Sink> {
        let q = sig.params.get(i)?;
        let def = match callee {
            Callee::Fn { def, .. } | Callee::Trait { method: def, .. } => def,
            _ => DefId::NONE,
        };
        if sig.has_self && i == 0 && def != DefId::NONE && self.p.traits.contains_key(&self.p.defs[Flows::contract(self.p, def).0].parent) {
            contract.params.first().copied()
        } else if self.props(q.ty) & (props::CHANNELS | props::REFS) != 0 || self.props(q.ty) & props::GENERIC == 0 {
            None
        } else {
            let mut b = Builder { p: self.p, props: &mut self.s.props };
            let is_only_looked_at = q.mode == Mode::Read && !b.hands_itself_out(q.ty, &sig.generics);
            Some(if is_only_looked_at { [0; 3] } else { b.put_in_by_bounds(q.ty, &sig.generics).unwrap_or([!0; 3]) })
        }
    }
    fn note_cells_filled(&mut self, callee: Callee, sig: Option<&FnSig>, contract: &Flow, first: usize, links: bool, given_out: bool) {
        let bound = |c: &mut Self, i: usize| c.props(c.pending[i].ty) & (props::REFS | props::CHANNELS | props::GENERIC) != 0 && sig.is_some_and(|sig| c.put_in_by_what_it_is_bound_to(callee, sig, contract, i - first).is_some_and(|put| put.iter().any(|s| s & !PARAMETRIC != 0)));
        if links || (first..self.pending.len()).any(|i| bound(self, i) || self.may_be_taken_out(contract, i, first, given_out)) {
            self.shown.fills_cells = self.may_fill_cells_by_its_bodies(callee);
        } else if (first..self.pending.len()).any(|i| self.shows_cells_to(contract, i, first)) {
            self.shown.fills_cells = self.fills_cells_on_its_own(callee);
        }
    }
    fn is_made_from_views(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize) -> bool {
        let none = Generics::default();
        let own = self.sig.map_or(&none, |s| &s.generics);
        let only_looks = |ft: &FnTy| ft.params.iter().all(|q| q.0 == Mode::Read);
        self.callbacks_that_make_the_result(callee, sig, first).is_some_and(|all| {
            all.iter().all(|op| match op.ty.kind() {
                TyKind::Closure(_, i, _) => self.b.closures.raw.get(i as usize).is_some_and(|c| c.params.iter().all(|q| q.mode == Mode::Read)),
                _ => flow::callback_type(op.ty, own).is_some_and(only_looks),
            })
        })
    }
    fn may_be_taken_out(&mut self, contract: &Flow, i: usize, first: usize, given_out: bool) -> bool {
        let of_it = (OWNED..=PLACE).fold(0, |a, slot| a | source((i - first).min(flow::MAX_PARAMS - 1), slot)) | ANYWHERE;
        given_out && self.props(self.pending[i].ty) & props::CHANNELS != 0 && (contract.result[OWNED] | contract.error[OWNED]) & of_it != 0
    }
    fn shows_cells_to(&mut self, contract: &Flow, i: usize, first: usize) -> bool {
        let k = self.props(self.pending[i].ty);
        k & props::CHANNELS != 0 || k & props::REFS != 0 && contract.refs.checked_shr((i - first) as u32).is_some_and(|r| r & 1 != 0)
    }
    fn put_in_what_is_generic(&mut self, callee: Callee, sig: &FnSig, contract: &Flow, i: usize, first: usize) -> Option<Sink> {
        let put = self.put_in_by_what_it_is_bound_to(callee, sig, contract, i)?;
        let given = (0..self.pending.len() - first).filter(|j| *j != i && *j < flow::MAX_PARAMS && self.props(self.pending[first + j].ty) & props::REFS != 0);
        let given = given.collect::<Vec<_>>().into_iter().fold(0, |a, j| a | source(j, OWNED) | source(j, TOP) | source(j, DEEP));
        let sink = put.map(|s| s & (ALLOC | SERVICES) | if s & !(ALLOC | SERVICES | PARAMETRIC) != 0 { given } else { 0 });
        Some(sink)
    }
    fn without_who_owns_nothing(&mut self, s: Set) -> Set {
        let lends_owners = |c: &mut Self, services: &[Ty]| services.iter().any(|s| Builder { p: c.p, props: &mut c.s.props }.lends_owners(*s));
        let is_owner = |c: &mut Self, t: u32| match c.s.tokens.all[t as usize] {
            _ if c.s.tokens.is_without_cells(t) => false,
            Token::Caller { alloc: false } => lends_owners(c, c.sig.map_or(&[], |s| &s.needs)),
            Token::Region { handler } if !c.is_alloc_handler(handler) => c.provides.iter().find(|x| x.1 == handler).copied().is_none_or(|x| lends_owners(c, &[x.0])),
            _ => true,
        };
        let others: Vec<u32> = self.s.sets.get(s).to_vec().into_iter().filter(|t| !is_owner(self, *t)).collect();
        if others.is_empty() { s } else { self.s.sets.filter(s, |t| !others.contains(&t)) }
    }
    pub fn viewed(&mut self, t: Ty) -> Arc<Viewed> {
        let p = self.p;
        self.s.viewed.entry(t).or_insert_with(|| Arc::new(Viewed::of(p, t))).clone()
    }
    fn all_it_views(&mut self, t: Ty) -> Option<Arc<Viewed>> {
        let k = self.props(t);
        (k & (props::V0 | props::V1) != 0 && k & props::COPIED_OWNERS == 0).then(|| self.viewed(t)).filter(|v| !self.may_view_anything(&v.open.concat()))
    }
    fn gather_all(&mut self, sink: &Sink, t: Ty, cx: &Site, places: bool) -> Val {
        let k = self.props(t);
        let seen = self.all_it_views(t);
        let cx = &Site { texts: shows_only_what_it_holds(t), ..*cx };
        let has_cells = k & (props::REFS | props::CHANNELS) != 0;
        let mut slot = |i: usize, bit: u32| if k & bit != 0 { self.gather(sink[i], i, k & props::SHARED_OWNERS != 0, cx, places, seen.as_deref().filter(|_| i != OWNED)) } else { Set::EMPTY };
        let v = Val { owned: slot(OWNED, props::O), top: slot(TOP, props::V0), deep: slot(DEEP, props::V1), home: Set::EMPTY, beside: Set::EMPTY };
        let v = if k & props::REFS != 0 { self.out_of_cells(v, sink[OWNED], t, cx.first) } else { v };
        let v = if has_cells { self.beside_cells_of_arguments(v, sink, cx.first) } else { v };
        let v = if k & props::VIEWS_BEHIND == 0 { Val { deep: self.regions(v.deep), ..v } } else { v };
        let v = if v.top.is_empty() && v.deep.is_empty() || flow::holds_callable(self.p, self.sig.map_or(&Generics::default(), |s| &s.generics), t) { v } else { self.without_callables(v) };
        let v = if self.s.tokens.has_ties() { self.without_ties(v, k) } else { v };
        let owned = self.regions(v.owned);
        let owned = if k & props::REFS != 0 && !owned.is_empty() { self.only_homes_of_cells(owned, t) } else { owned };
        let unnamed = self.flow.map_or(0, |f| f.unnamed);
        if unnamed == 0 || k & NAMES != 0 {
            return Val { owned, ..v };
        }
        let (tokens, params) = (&self.s.tokens, &self.params);
        let stays = |t: u32| match tokens.all[t as usize] {
            Token::Param { local, .. } => unnamed.checked_shr(params[local.0 as usize] as u32).is_none_or(|u| u & 1 == 0),
            _ => true,
        };
        Val { owned: self.s.sets.filter(owned, stays), ..v }
    }
    fn with_functions_inside(&mut self, contract: Contract<'a>, sig: Option<&FnSig>, list: &[Arg]) -> Contract<'a> {
        let Some(sig) = sig.filter(|s| s.intrinsic.is_none() && s.params.iter().any(|q| q.mode == Mode::Read && q.ty.has(flags::PARAM | flags::ASSOC))) else { return contract };
        if !list.iter().any(|a| a.mode == Mode::Read && self.gives_memory_by_a_function(self.ty(a.value))) {
            return contract;
        }
        let given: Vec<(Mode, Ty)> = list.iter().map(|a| (a.mode, self.ty(a.value))).collect();
        let more = Builder { p: self.p, props: &mut self.s.props }.with_functions_inside(&contract, sig, &given);
        more.map_or(contract, |more| Contract::Callback(Arc::new(more)))
    }
    fn note_jobs(&mut self, list: &[Arg], first: usize) {
        for (i, a) in list.iter().enumerate() {
            let op = self.pending[first + i];
            let is_job = match op.ty.erase_views().kind() {
                TyKind::Fn(ft) => ft.kind == FnKind::Owned,
                TyKind::Closure(..) => true,
                _ => false,
            };
            if is_job {
                let home = self.regions(op.val.owned);
                self.note_failing_job(a.value, home);
            }
        }
    }
    fn memory_of_a_kept_function(&mut self, callee: Callee, first: usize) -> Set {
        let Callee::Value(f) = callee else { return Set::EMPTY };
        match self.called_type(f).erase_views().kind() {
            TyKind::Fn(ft) if ft.kind == FnKind::Owned => self.regions(self.pending[first - 1].val.owned),
            _ => Set::EMPTY,
        }
    }
    fn join_captured(&mut self, held: Val, v: Val, of: Ty) -> Val {
        if !self.s.state.has_cells || self.props(of) & (props::V0 | props::V1 | props::REFS | props::CHANNELS | props::GENERIC) != 0 {
            return self.join_apart(held, v);
        }
        let views = v.views(&mut self.s.sets);
        let v = self.join(held, v);
        Val { beside: self.union(v.beside, views), ..v }
    }
    pub fn kept_of(&mut self, v: Val, stored: Ty) -> Val {
        let seen = self.all_it_views(stored);
        let views = v.views(&mut self.s.sets);
        let mut kept = self.s.sets.get(views).to_vec();
        kept.retain(|t| match self.s.tokens.all[*t as usize] {
            Token::Loan { root, .. } if self.is_body_local(root) => seen.as_deref().is_none_or(|v| !v.never_looks_into(self.p, self.b.locals[LocalId(root)].ty)),
            Token::Param { local, slot } if slot as usize == PLACE => seen.as_deref().is_none_or(|v| !v.never_looks_into(self.p, self.b.locals[local].ty)),
            _ => !self.lies_where_none_is_viewed(*t, seen.as_deref()),
        });
        let views = self.s.sets.intern(&kept);
        Val { top: views, deep: views, ..Val::NONE }
    }
    fn what_its_channels_may_get(&mut self, op: &Operand) -> Val {
        let stored = crate::shared::storable(self.p, self.props_for(op.ty), op.ty);
        if self.props(stored) & (props::V0 | props::V1) == 0 {
            return Val::NONE;
        }
        let v = self.kept_of(op.val, stored);
        let mut views = v.top;
        if let Some(held) = self.held_by_every_channel(op) {
            views = self.s.sets.without(views, held);
        }
        self.mask(Val { top: views, deep: views, ..Val::NONE }, stored)
    }
    fn beside_cells_of_arguments(&mut self, v: Val, sink: &Sink, first: usize) -> Val {
        self.s.state.has_cells = true;
        let mut given = Val::NONE;
        for i in first..self.pending.len().min(first + MAX_PARAMS) {
            let op = self.pending[i];
            let its = (OWNED..=PLACE).fold(0, |a, slot| a | source(i - first, slot));
            if (sink[OWNED] | sink[TOP] | sink[DEEP]) & its != 0 {
                given = self.join_apart(given, op.val);
            }
        }
        let views = v.views(&mut self.s.sets);
        let beside = self.s.sets.intersect(given.beside, views);
        Val { beside: self.union(v.beside, beside), ..v }
    }

    fn with_owners_shown(&mut self, sink: Sink, held: Sources, t: Ty) -> Sink {
        if held == 0 {
            return sink;
        }
        let shown = std::cell::RefCell::new(vec![t]);
        let see = |mut x: Ty| {
            while let TyKind::MutRef(c) | TyKind::Slice(c) | TyKind::View(c) = x.kind() {
                shown.borrow_mut().push(c);
                x = c;
            }
            false
        };
        see(t);
        flow::leads_to_one(self.p, t, &see);
        let copied = shown.into_inner().into_iter().any(|c| self.copies_owners(c));
        if copied { [sink[OWNED] | held, sink[TOP], sink[DEEP]] } else { [sink[OWNED], sink[TOP], sink[DEEP] & !held] }
    }
    pub fn copies_owners(&mut self, t: Ty) -> bool {
        self.finds_a_copied_owner(t, &mut vec![])
    }
    fn finds_a_copied_owner(&mut self, t: Ty, seen: &mut Vec<Ty>) -> bool {
        if self.props(t) & props::O == 0 || seen.contains(&t) {
            return false;
        }
        if self.is_copy(t) && !matches!(t.kind(), TyKind::Ptr(_)) {
            return true;
        }
        seen.push(t);
        let p = self.p;
        match t.kind() {
            TyKind::Tuple(ts) => ts.iter().any(|x| self.finds_a_copied_owner(*x, seen)),
            TyKind::Array(x, _) | TyKind::Slice(x) | TyKind::Ptr(x) => self.finds_a_copied_owner(x, seen),
            TyKind::Adt(d, args) if p.adts.contains_key(&d) => {
                let fields: Vec<Ty> = p.adts[&d].variants.iter().flat_map(|v| &v.fields).map(|f| f.held().subst(args)).collect();
                seen.len() >= 64 || fields.into_iter().any(|x| self.finds_a_copied_owner(x, seen))
            }
            _ => false,
        }
    }

    fn gather_linked(&mut self, sink: &Sink, t: Ty, cx: &Site) -> Val {
        let t = crate::shared::content(t);
        let v = self.gather_all(sink, t, cx, false);
        if self.props(t) & props::O != 0 || self.props(t) & props::LINKS == 0 {
            return v;
        }
        let owned = self.gather(sink[OWNED], OWNED, true, cx, false, None);
        Val { owned: self.regions(owned), ..v }
    }
    fn without_callables(&mut self, v: Val) -> Val {
        let (tokens, b, none) = (&self.s.tokens, self.b, Generics::default());
        let generics = self.sig.map_or(&none, |s| &s.generics);
        let kept = |t: u32| {
            let at = match tokens.all[t as usize] {
                Token::Loan { root, path, .. } if path.is_root() => root,
                Token::Param { local, slot } if slot as usize == flow::PLACE => local.0,
                _ => return true,
            };
            b.locals.raw.get(at as usize).is_none_or(|l| flow::callback_type(l.ty, generics).is_none_or(|ft| !matches!(ft.kind, FnKind::Many | FnKind::Once)))
        };
        Val { top: self.s.sets.filter(v.top, kept), deep: self.s.sets.filter(v.deep, kept), ..v }
    }
    pub fn regions(&mut self, s: Set) -> Set {
        let tokens = &self.s.tokens;
        self.s.sets.filter(s, |t| match tokens.all[t as usize] {
            Token::Loan { .. } => false,
            Token::Param { slot, .. } => slot as usize != TOP && slot as usize != PLACE,
            _ => true,
        })
    }

    fn site(&mut self, callee: Callee, contract: &Flow, needs: &[Ty], targs: Tys, first: usize, exclusive: bool, gives_task: bool, gives_run: bool) -> Site {
        let mut site = Site { first, has_callee: matches!(callee, Callee::Value(_)), wraps: contract.wraps, reads: contract.reads, alloc: Set::EMPTY, services: Set::EMPTY, ties: Set::EMPTY, runs: Set::EMPTY, exclusive, texts: false };
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        for s in needs {
            let s = s.subst(targs);
            if matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                site.alloc = self.alloc_region();
            } else {
                let mut b = Builder { p: self.p, props: &mut self.s.props };
                let is_reached = b.hands_back(s) || b.lends_views(s);
                if is_reached {
                    self.reach_service(&mut site, s, gives_task);
                }
                if gives_run || !is_reached {
                    let views = self.service_views(s);
                    if gives_run {
                        let ties = self.ties(views, true);
                        site.runs = self.union(site.runs, ties);
                    }
                }
            }
        }
        if let Callee::Service { service, .. } = callee {
            if matches!(service.kind(), TyKind::Service(d, _) if Some(d) == alloc) {
                let region = self.alloc_region();
                site.services = self.union(site.services, region);
            } else {
                self.reach_service(&mut site, service, gives_task);
                if gives_run {
                    let views = self.service_views(service);
                    let ties = self.ties(views, true);
                    site.runs = self.union(site.runs, ties);
                }
            }
        }
        site
    }
    fn reach_service(&mut self, site: &mut Site, service: Ty, gives_task: bool) {
        let hands_back = Builder { p: self.p, props: &mut self.s.props }.hands_back(service);
        if hands_back && !gives_task {
            return;
        }
        let views = self.service_views(service);
        if hands_back {
            let ties = self.ties(views, false);
            site.ties = self.union(site.ties, ties);
        } else {
            site.services = self.union(site.services, views);
        }
    }
    fn without_what_none_gave(&mut self, v: Val, t: Ty) -> Val {
        if !self.s.tokens.has_ties() || !(Builder { p: self.p, props: &mut self.s.props }).holds_only_what_is_given(t) {
            return v;
        }
        let Some(sig) = self.sig else { return v };
        let is_closed = match self.is_closed {
            Some(known) => known,
            None => Builder { p: self.p, props: &mut self.s.props }.is_closed(self.def, sig),
        };
        self.is_closed = Some(is_closed);
        if is_closed { self.without_ties(v, 0) } else { v }
    }
    fn ties(&mut self, views: Set, of_run: bool) -> Set {
        let mut ties: Vec<u32> = self.s.sets.get(views).iter().map(|t| self.s.tokens.tie(*t, of_run)).collect();
        ties.sort_unstable();
        self.s.sets.intern(&ties)
    }
    fn tied(&mut self, v: Val, t: Ty, site: &Site, may_be_handed: bool, may_keep_a_run: bool) -> Val {
        let mut b = Builder { p: self.p, props: self.props_for(t) };
        let ties = if site.ties.is_empty() || !may_be_handed || !b.holds_task(t) { Set::EMPTY } else { site.ties };
        let runs = if site.runs.is_empty() || !may_keep_a_run || !b.holds_run(t) { Set::EMPTY } else { site.runs };
        let deep = if runs.is_empty() || !b.holds_run_behind(t) { Set::EMPTY } else { runs };
        let top = self.union(ties, runs);
        if top.is_empty() {
            return v;
        }
        let tie = self.mask(Val { top, deep, ..Val::NONE }, t);
        self.join(v, tie)
    }
    fn callee_lends(&mut self, callee: Callee, sig: Option<&FnSig>) -> bool {
        let Callee::Service { service, .. } = callee else { return false };
        let TyKind::Service(_, args) = service.kind() else { return true };
        sig.is_none_or(|s| Builder { p: self.p, props: &mut self.s.props }.method_lends(s, args))
    }
    pub fn service_views(&mut self, service: Ty) -> Set {
        let Some(h) = self.provides.iter().rev().find(|x| x.0 == service).map(|x| x.1) else {
            let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
            return self.token(Token::Caller { alloc: matches!(service.kind(), TyKind::Service(d, _) if Some(d) == alloc) });
        };
        let c = self.s.state.cells[h.0 as usize];
        if c.poison != 0 && self.reach {
            self.report_poisoned(h, c.poison, Span::NONE);
        }
        let region = self.token(Token::Region { handler: h });
        let views = c.val.views(&mut self.s.sets);
        self.union(region, views)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_arguments_beyond_the_last(&mut self, first: usize) {
        if self.pending.len() <= first + MAX_PARAMS || !self.reach {
            return;
        }
        if !(first..self.pending.len()).any(|i| self.props(self.pending[i].ty) & (props::REFS | props::CHANNELS | props::GENERIC) != 0) {
            return;
        }
        for i in first + MAX_PARAMS..self.pending.len() {
            let op = self.pending[i];
            let shows_nothing = props::is_scalar(op.ty) || op.val.is_none() && matches!(op.ty.kind(), TyKind::Str);
            if !shows_nothing {
                self.report_beyond_the_last(i - first + 1, self.span(op.expr));
            }
        }
    }
    fn known_places_behind(&mut self, e: ExprId, callee: Callee, sig: Option<&FnSig>, v: Val) -> Option<Set> {
        let (Callee::Fn { def, .. }, Some(sig)) = (callee, sig) else { return None };
        if !self.reach || !v.is_none() || flow::is_an_address(self.p, self.ty(e)) || self.props(self.ty(e)) & props::V0 == 0 || !sig.params.iter().any(|q| matches!(q.ty.kind(), TyKind::Int(_) | TyKind::Ptr(_))) {
            return None;
        }
        let places = self.places_known_here();
        let is_by_hand = !places.is_empty() && sig.params.iter().all(|q| matches!(q.ty.kind(), TyKind::Ptr(_)) || self.props(q.ty) & props::SLOTS == 0) && self.is_made_by_hand(def);
        is_by_hand.then_some(places)
    }
    fn is_made_by_hand(&self, def: DefId) -> bool {
        if self.p.is_std(def) { self.flows.shown_by(self.p, def).by_hand } else { self.flows.bodies.body(def).is_some_and(|b| crate::linear::is_by_hand(self.p, def, b)) }
    }
    pub fn places_known_here(&mut self) -> Set {
        if let Some(known) = self.known_places {
            return known;
        }
        let is_left_open = (self.p.is_trusted(self.def) || self.p.is_std(self.def)) && self.sig.is_some_and(|s| s.from.is_empty());
        let is_lent = |l: LocalId| !matches!(self.b.locals[l].kind, LocalKind::Param(Mode::Move));
        let given = self.b.params.iter().copied().filter(|l| is_left_open && is_lent(*l));
        let known: Vec<(LocalId, usize)> = given.flat_map(|l| flow::known_places(self.p, self.b.locals[l].ty).into_iter().map(move |slot| (l, slot))).collect();
        let places = known.into_iter().fold(Set::EMPTY, |all, (local, slot)| {
            let place = self.token(Token::Param { local, slot: slot as u8 });
            self.union(all, place)
        });
        self.known_places = Some(places);
        places
    }
    fn finish_call(&mut self, e: ExprId, callee: Callee, contract: &Flow, sig: Option<&FnSig>, targs: Tys, first: usize, thrown: Val, (homes, shared): (Set, Set)) -> (Val, Val) {
        let t = self.ty(e);
        let k = self.props(t);
        let needs = self.handed_over(callee, sig);
        if t.as_adt().is_some_and(|(d, _)| self.p.lang.items.get(&sym::KEEPS_TYPE) == Some(&d)) {
            for op in self.pending[first..].to_vec() {
                self.kept_address(op.val, op.ty, self.span(op.expr));
            }
        }
        if !self.provides.is_empty() && self.reach {
            for s in needs {
                self.service_views(s.subst(targs));
            }
        }
        self.note_moved_between_cells(callee, first);
        let writes = (first..self.pending.len()).any(|i| self.pending[i].mode == Mode::Mut && self.pending[i].place.is_some());
        let shares = (first..self.pending.len()).any(|i| self.props(self.pending[i].ty) & (props::REFS | props::CHANNELS) != 0);
        let fails = match self.b.exprs[e].kind {
            ExprKind::Call { fails, .. } => fails,
            _ => Ty::error_set(&[]),
        };
        let fails_with_views = self.props(fails) & props::SLOTS != 0;
        if let Callee::Value(f) = callee {
            self.check_callback_arguments(f, first);
            self.note_lent_to_callback(f, first);
            self.note_what_is_lent(f, first);
        }
        self.note_callbacks_handed_on(callee, contract, first);
        self.note_callbacks_of_closures(callee, sig, first);
        self.check_callbacks_handed_on(callee, contract, sig, targs, first);
        self.check_callbacks_held(callee, sig, first);
        self.check_put_by_callbacks(callee, first, self.span(e));
        if let Callee::Service { service, .. } = callee {
            self.service_views(service);
        }
        let links = self.reach && self.values_with_refs(callee, contract, first);
        if self.tells_cells && !self.shown.links {
            self.shown.links = links || aside(|| (first..self.pending.len()).any(|i| self.links_in(callee, i, first)));
        }
        if self.tells_cells && !self.shown.fills_cells {
            aside(|| {
                let given_out = (k | self.props(fails)) & (props::GROWS | props::GENERIC) != 0 && !self.is_made_from_views(callee, sig, first);
                self.note_cells_filled(callee, sig, contract, first, links, given_out);
            });
        }
        if self.may_mix(callee, sig) {
            let given = self.pending[first..].to_vec();
            self.check_mixed(callee, sig, targs, &given, self.span(e));
        }
        let hands_out = (first..self.pending.len()).any(|i| self.puts_what_it_gets_in(callee, sig, contract, first, i));
        let changes_places = (first..self.pending.len()).any(|i| self.pending[i].mode == Mode::Move && contract.sources((i - first) as u32).is_some());
        if k & props::SLOTS == 0 && !writes && !shares && !fails_with_views && !links && !hands_out && !changes_places {
            return (Val::NONE, thrown);
        }
        let exclusive = k & (props::EXCLUSIVE | props::ITERATOR) != 0;
        let mut given = vec![t, fails];
        given.extend(self.pending[first..].iter().filter(|op| op.mode == Mode::Mut).map(|op| op.ty));
        let gives_task = given.iter().any(|t| Builder { p: self.p, props: &mut self.s.props }.holds_task(*t));
        let told = |i: usize| if i < 2 { contract.tells.result } else { true };
        let gives_run = given.iter().enumerate().any(|(i, t)| told(i) && Builder { p: self.p, props: self.props_for(*t) }.holds_run(*t));
        let mut site = self.site(callee, contract, needs, targs, first, exclusive, gives_task, gives_run);
        if links {
            self.link_through_values(e, callee, contract, first, &site);
        }
        let places = contract.places_as_views || is_view(t) || exclusive;
        let result = if k & props::SLOTS == 0 { None } else { self.only_what_its_body_shows(callee, contract, first, false) }.unwrap_or(contract.result);
        let result = if k & props::SLOTS == 0 { result } else { self.shown_by_its_closure(callee, contract, result, 0) };
        let result = match sig.map(|s| s.ret).filter(|_| k & (props::V0 | props::V1) != 0 && self.item_of(t).is_none()).and_then(|asked| self.all_that_can_be_in_it((callee, sig, contract), asked, t, first)) {
            Some(all) => [result[OWNED], result[TOP] & all, result[DEEP] & all],
            None => result,
        };
        let result = self.with_owners_shown(result, contract.held, t);
        let result = [result[OWNED] & !self.never_given_out_by_a_body(callee, k) & !self.kept_behind_views(callee, t, first), result[TOP], result[DEEP]];
        let mut ok = if k & props::SLOTS == 0 { Val::NONE } else { self.gather_all(&result, t, &site, places) };
        let of_the_function = self.memory_of_a_kept_function(callee, first);
        if k & props::O != 0 {
            ok.owned = self.union(ok.owned, of_the_function);
        }
        if let Some(item) = self.item_of(t) {
            let asked = sig.and_then(|s| match s.ret.kind() {
                TyKind::Opaque(f, args) => s.generator.or_else(|| Some(self.p.opaque.get(&f)?.item.subst(args))),
                _ => None,
            });
            let each = match asked.and_then(|asked| self.all_that_can_be_in_it((callee, sig, contract), asked, item, first)) {
                Some(all) => [contract.item[OWNED], contract.item[TOP] & all, contract.item[DEEP] & all],
                None => contract.item,
            };
            let each = self.with_owners_shown(each, contract.held, item);
            let each = self.gather_all(&each, item, &site, places);
            let shares = self.props(item) & props::SHARED_OWNERS != 0;
            let kept = self.gather(contract.result[OWNED], OWNED, shares, &site, places, None);
            let kept = self.regions(kept);
            ok.owned = self.union(kept, each.owned);
            if k & props::V1 != 0 {
                ok.deep = each.all(&mut self.s.sets);
            }
        }
        let makers = self.callbacks_that_make_the_result(callee, sig, first);
        if k & props::O != 0
            && let Some(all) = makers.as_ref().filter(|all| all.iter().all(|op| self.closure_in(op.expr).is_some()))
        {
            ok.owned = all.iter().fold(Set::EMPTY, |a, op| self.union(a, op.val.owned));
        }
        let lends = self.callee_lends(callee, sig);
        if lends {
            let builder = Builder { p: self.p, props: &mut self.s.props };
            let from_caller = sig.is_some_and(|s| builder.needs_alloc(s));
            let v = Val { owned: if from_caller { Set::EMPTY } else { site.services }, top: site.services, deep: site.services, home: Set::EMPTY, beside: Set::EMPTY };
            let v = self.mask(v, t);
            ok = self.join(ok, v);
        }
        ok = self.tied(ok, t, &site, contract.tells.handles, contract.tells.result);
        ok = self.without_what_none_gave(ok, t);
        site.exclusive = false;
        if matches!(callee, Callee::Fn { .. } | Callee::Trait { .. }) && self.is_iterator_next(self.callee) && matches!(self.pending[first].ty.kind(), TyKind::Opaque(..) | TyKind::Param(..)) {
            let v = self.pending[first].val;
            let items = self.items_of(v, self.pending[first].ty, t);
            ok = self.mask(items, t);
        }
        ok = self.only_what_fits(ok, t);
        if (Builder { p: self.p, props: &mut self.s.props }).calls_handlers(t, needs) {
            let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
            for s in needs.iter().filter(|s| !matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)) {
                let views = self.service_views(s.subst(targs));
                ok.top = self.union(ok.top, views);
            }
        }
        if lends && matches!(callee, Callee::Service { .. }) {
            ok = self.shown_by_a_service(ok, t);
        }
        self.note_silent(callee, sig, first, (ok, t), Origin::RESULT);
        let mut err = thrown;
        if fails_with_views {
            let error = self.only_what_its_body_shows(callee, contract, first, true).unwrap_or(contract.error);
            let error = self.shown_by_its_closure(callee, contract, error, 1);
            let mut v = self.gather_all(&error, fails, &site, contract.places_as_views);
            if self.props(fails) & props::O != 0 {
                v.owned = self.union(v.owned, of_the_function);
            }
            if lends {
                v.top = self.union(v.top, site.services);
            }
            v = self.tied(v, fails, &site, contract.tells.handles, contract.tells.result);
            v = self.without_what_none_gave(v, fails);
            v = self.shown_behind(callee, first, v, fails, Into::Error);
            self.note_silent(callee, sig, first, (v, fails), Origin::ERROR);
            err = self.join(err, v);
        }
        for (v, of) in [(ok, t), (err, fails)] {
            if self.props(of) & props::CHANNELS != 0 {
                let held = self.homes_of_channels(v, of);
                for h in self.s.sets.get(held).to_vec() {
                    if self.is_lent_by_a_service(h) && !self.lenders_of_channels.contains(&h) && self.may_be_home_of_cells(h) {
                        self.lenders_of_channels.push(h);
                    }
                }
            }
        }
        let tells_all = matches!(callee, Callee::Value(f) if matches!(self.called_type(f).kind(), TyKind::Closure(..)));
        let makes_none = k & props::CHANNELS != 0 && matches!(callee, Callee::Fn { .. }) && !sig.is_none_or(may_make);
        if tells_all || makes_none {
        } else if k & props::SHARED != 0 && k & props::O != 0 && !matches!(t.kind(), TyKind::Opaque(..)) {
            let mut known = self.kept_by_a_new_cell(t);
            if !ok.owned.is_empty() && self.may_own_what_many_lead_to(t) {
                known.owned = Set::EMPTY;
            }
            if k & props::CHANNELS == 0 {
                known.deep = self.kept_in_cells_of(ok.owned, known.deep);
            }
            ok = self.join(ok, known);
        } else {
            ok = self.with_what_new_cells_may_get(ok, t, callee, sig);
        }
        if fails_with_views && !tells_all {
            err = self.with_what_new_cells_may_get(err, fails, callee, sig);
        }
        if k & props::SLOTS != 0
            && let Some(t) = self.awaits(sig, targs)
        {
            let known = match self.asked.iter().find(|a| a.0 == e).map(|a| a.1) {
                Some(known) => known,
                None if self.makes_the_answer(callee, sig, first) => {
                    let asking = self.pending[first..].iter().copied().find(|op| self.is_callback_operand(op));
                    let known = asking.map_or(Val::NONE, |op| self.known_through(op.val, Val::NONE));
                    Val { deep: known.owned, ..known }
                }
                None => self.known_when_shared(t),
            };
            let known = self.mask(known, self.ty(e));
            ok = self.join(ok, known);
        }
        if k & (props::GROWS | props::HOLDS_RUNS) != 0 {
            let of_result = makers.as_ref().map_or(homes, |all| all.iter().fold(Set::EMPTY, |a, op| {
                let home = self.home_of_what_it_gives(op);
                self.union(a, home)
            }));
            ok.home = self.union(ok.home, of_result);
        }
        if fails_with_views && self.props(fails) & (props::GROWS | props::HOLDS_RUNS) != 0 {
            err.home = self.union(err.home, homes);
        }
        let names_refs = |i: usize| contract.refs.checked_shr((i - first) as u32).is_some_and(|r| r & 1 != 0);
        for i in first..self.pending.len() {
            let op = self.pending[i];
            let own = (OWNED..=PLACE).filter(|_| i - first < flow::MAX_PARAMS).fold(0, |a, slot| a | source(i - first, slot));
            self.stores_in = Some((if op.sliced { content_of(op.ty) } else { op.ty }, self.brings_more_than_its_type(sig, contract, i - first)));
            let from = contract.params.get(i - first).map_or([0; 3], |s| s.map(|s| s & !own));
            let from = self.without_the_places(callee, sig, i - first, from);
            self.fills_only_itself = sig.is_some_and(|sig| self.only_gets_copies(callee, sig, i - first).is_some());
            if from != [0; 3] && self.puts_what_it_gets_in(callee, sig, contract, first, i) {
                let is_written = is_written_for(callee, sig, contract, first, i);
                let mut cells = self.cells_handed_out_by(op.ty).to_vec();
                cells.retain(|t| is_written || !crate::shared::is_generic(*t));
                if !self.only_makes_cells(&op) {
                    let views = from[TOP] | from[DEEP];
                    let put = if self.is_callback_operand(&op) { [from[OWNED] | views; 3] } else { [from[OWNED], views, views] };
                    self.is_written = is_written;
                    self.share_with_what_it_hands_out(op, &cells, &mut |c, t| c.gather_all(&put, t, &site, false), self.span(e));
                    self.is_written = false;
                }
            }
            self.check_what_it_gives(callee, sig, i - first, &op, names_refs(i), self.span(e));
            if self.props(op.ty) & (props::REFS | props::CHANNELS) == 0 {
                continue;
            }
            let is_told = names_refs(i) || self.props(op.ty) & props::CHANNELS != 0 || op.mode != Mode::Mut && contract.sources((i - first) as u32).is_some();
            let hidden = sig.and_then(|sig| self.put_in_what_is_generic(callee, sig, contract, i - first, first));
            let told = match contract.params.get(i - first) {
                Some(s) if is_told && op.mode != Mode::Mut => s.map(|s| s & !own),
                Some(s) if is_told => {
                    let [owned, top, deep] = hidden.unwrap_or([ALLOC, s[TOP], s[DEEP]]);
                    let put = if self.props(op.ty) & props::CHANNELS != 0 { [ALLOC; 3] } else { Builder { p: self.p, props: &mut self.s.props }.put_in_cells(op.ty) };
                    [owned & ALLOC & put[OWNED], top & ALLOC & put[TOP], deep & ALLOC & put[DEEP]]
                }
                _ => [0; 3],
            };
            let hidden = hidden.filter(|_| self.props(op.ty) & props::FILLED_BY_RUNS != 0).unwrap_or_default();
            let told = self.without_the_places(callee, sig, i - first, told);
            if told != [0; 3] {
                let stored = if self.is_shared(op.ty) { crate::shared::storable(self.p, self.props_for(op.ty), op.ty) } else { op.ty };
                let told = if stored != op.ty { [told[OWNED], told[TOP] | told[DEEP], told[DEEP]] } else { told };
                let v = if self.props(stored) & props::SLOTS == 0 { Val::NONE } else { self.gather_all(&told, stored, &site, false) };
                if !v.is_none() && self.may_fill_cells(callee) {
                    self.stored_by_a_call = self.props(op.ty) & props::REFS != 0;
                    self.filled_by_a_call = true;
                    self.share(i, v, self.span(e));
                    self.filled_by_a_call = false;
                    self.stored_by_a_call = false;
                }
            }
            if contract.gives_itself((i - first) as u32) && self.props(op.ty) & props::CHANNELS != 0 && self.may_fill_cells(callee) {
                let v = self.what_its_channels_may_get(&op);
                self.share(i, v, self.span(e));
            }
            if op.mode == Mode::Mut && self.props(op.ty) & props::CHANNELS != 0 && let Some(s) = contract.params.get(i - first) {
                let stored = crate::shared::storable(self.p, self.props_for(op.ty), op.ty);
                let put = (s[OWNED] | s[TOP] | s[DEEP]) & !own;
                let v = if put == 0 || self.props(stored) & props::SLOTS == 0 { Val::NONE } else { self.gather_all(&[put; 3], stored, &site, false) };
                if !v.is_none() && self.may_fill_cells(callee) {
                    self.share_behind(i, v, self.span(e));
                }
            }
            self.stored_by_a_call = true;
            self.check_parts(callee, sig, i - first, &op, names_refs(i), self.span(e));
            self.stored_by_a_call = false;
            if hidden != [0; 3] {
                let v = self.gather_linked(&hidden, op.ty, &site);
                if !v.is_none() && self.may_fill_cells(callee) {
                    self.link(&op, v, self.span(e));
                }
            }
            self.fills_only_itself = false;
        }
        for i in first..self.pending.len() {
            let op = self.pending[i];
            self.stores_in = Some((if op.sliced { content_of(op.ty) } else { op.ty }, self.brings_more_than_its_type(sig, contract, i - first)));
            let is_new = !self.diags.iter().any(|d| d.span == self.span(e));
            if !homes.is_empty() && self.shares_grown(op.ty) && !self.knows_nothing_of_it(callee, sig, i - first, op.mode) && (op.mode != Mode::Read || !self.only_shows_it(callee, sig, i - first, first) && self.may_fill_cells(callee)) {
                self.rehome_shared(&op, if op.mode == Mode::Read { shared } else { homes }, is_new);
            }
            if let (Some(sig), Some(sink)) = (sig, contract.params.get(i - first))
                && self.writes_in_places(sig, contract, i - first)
            {
                let own = (OWNED..=PLACE).filter(|_| i - first < flow::MAX_PARAMS).fold(0, |a, slot| a | source(i - first, slot));
                let sink = sink.map(|s| s & !own);
                let v = self.gather_all(&sink, op.ty, &site, false);
                self.store_in_places_held(op.val, v, contract.gives_itself((i - first) as u32), self.span(e));
            }
            let (Some(pl), Mode::Mut) = (op.place, op.mode) else { continue };
            if self.is_left_as_it_was(callee, &op, i - first) || contract.sources((i - first) as u32).is_none() && self.keeps_nothing_by_its_bounds(sig, i - first) {
                continue;
            }
            let is_named = names_refs(i) || contract.sources((i - first) as u32).is_some();
            if is_named && self.props(op.ty) & props::FILLED_BY_RUNS != 0 && let Some(sink) = contract.params.get(i - first) {
                let own = (OWNED..=PLACE).filter(|_| i - first < flow::MAX_PARAMS).fold(0, |a, slot| a | source(i - first, slot));
                let put = Builder { p: self.p, props: &mut self.s.props }.put_in_cells(op.ty);
                let sink = [0, 1, 2].map(|slot| sink[slot] & put[slot] & !own);
                let v = self.gather_linked(&sink, op.ty, &site);
                if !v.is_none() && self.may_fill_cells(callee) {
                    self.link(&op, v, self.span(e));
                }
            }
            let filled_by = self.filled_only_by_callbacks(callee, sig, contract, i - first);
            if self.grows(op.ty, Mode::Mut) {
                let homes = filled_by.map_or(homes, |set| self.homes_of_callbacks(first, set));
                self.rehome(pl.root, pl.lent, homes, &mut vec![]);
            }
            let Some(sink) = contract.params.get(i - first) else { continue };
            let mut sink = *sink;
            if filled_by.is_some() {
                sink = sink.map(|s| s & !(ALLOC | SERVICES));
            }
            if matches!(op.ty.kind(), TyKind::Opaque(..) | TyKind::Param(..)) && i - first < flow::MAX_PARAMS {
                sink[DEEP] &= !source(i - first, TOP);
            }
            let places = contract.sources((i - first) as u32).is_some() && flow::has_view(op.ty);
            let own = (OWNED..=PLACE).filter(|_| i - first < flow::MAX_PARAMS).fold(0, |a, slot| a | source(i - first, slot));
            let of = |c: &mut Self, sink: Sink| {
                let v = if op.sliced {
                    let sink = [sink[OWNED], sink[TOP] | sink[DEEP], sink[DEEP]];
                    let v = c.gather_all(&sink, content_of(op.ty), &site, places);
                    Val { top: c.union(v.top, v.deep), ..v }
                } else {
                    c.gather_all(&sink, op.ty, &site, places)
                };
                let v = c.shown_behind(callee, first, v, op.ty, Into::Param(i - first));
                c.tied(v, op.ty, &site, true, contract.tells.param(i - first))
            };
            let mut v = of(self, sink);
            if let Some(asked) = self.brings_what_may_end(v, i) {
                let shown = self.only_what_its_body_puts_in(callee, contract, sink, first, i - first, asked);
                if shown != sink {
                    sink = shown;
                    v = of(self, sink);
                }
            }
            let v = if sink[OWNED] & ALLOC != 0 && self.only_makes_room(callee, op.ty) {
                let given = of(self, [sink[OWNED] & !ALLOC, 0, 0]).owned;
                Val { owned: self.with_room(v.owned, given), ..v }
            } else {
                v
            };
            let given = if pl.lent.is_empty() { Val::NONE } else { of(self, sink.map(|s| s & !own)) };
            let own = self.pending[i].val;
            let fresh = Val { owned: self.minus(v.owned, own.owned), top: self.minus(v.top, own.top), deep: self.minus(v.deep, own.deep), home: Set::EMPTY, beside: Set::EMPTY };
            let in_a_field = self.is_in_a_field(op.expr);
            if !fresh.is_none() {
                let v = if in_a_field { self.kept_address(v, op.ty, self.span(op.expr)) } else { v };
                self.store(&Place { lent: Set::EMPTY, ..pl }, v, false, self.span(e));
            }
            if self.is_body_local(pl.root) && !matches!(self.b.locals[LocalId(pl.root)].kind, LocalKind::Param(_) | LocalKind::MutBorrow) {
                let known = self.with_what_new_cells_may_get(v, op.ty, callee, sig);
                let known = if known == v { v } else { self.without_what_no_one_puts_in(known, pl.root, [t, fails]) };
                if known != v {
                    self.store(&Place { lent: Set::EMPTY, ..pl }, known, false, self.span(e));
                }
            }
            if self.reach && !given.is_none() && !pl.lent.is_empty() {
                let given = if in_a_field { self.kept_address(given, op.ty, self.span(op.expr)) } else { given };
                self.store_through(pl.lent, given, self.span(e), &mut vec![]);
            }
        }
        self.stores_in = None;
        (ok, err)
    }
    fn with_what_new_cells_may_get(&mut self, v: Val, t: Ty, callee: Callee, sig: Option<&FnSig>) -> Val {
        let k = self.props(t);
        let is_iterator = matches!(t.kind(), TyKind::Opaque(..));
        if k & props::REFS == 0 && (k & props::CHANNELS == 0 || is_iterator) || !self.may_give_new_cells(k, callee, sig) {
            return v;
        }
        self.with_what_cells_may_get(v, t)
    }
    pub fn with_what_cells_may_get(&mut self, v: Val, t: Ty) -> Val {
        let known = self.kept_by_a_new_cell(t);
        let known = self.union(known.deep, known.owned);
        let cells = v.all(&mut self.s.sets);
        let of_params = !cells.is_empty() && self.are_of_params(cells);
        let deep = self.that_cells_may_keep(cells, known);
        let deep = if of_params { self.only_of_params(deep) } else { deep };
        self.join(v, Val { deep, ..Val::NONE })
    }
    fn may_give_new_cells(&mut self, k: u32, callee: Callee, sig: Option<&FnSig>) -> bool {
        match callee {
            Callee::Fn { .. } if k & props::CHANNELS != 0 && sig.is_none_or(may_make) => true,
            Callee::Fn { def, .. } => self.flows.makes_cells(self.p, &mut self.s.props, def),
            Callee::Trait { .. } => sig.is_none_or(|s| !s.needs.is_empty()),
            Callee::Service { .. } | Callee::Value(_) => true,
        }
    }
    fn only_makes_room(&mut self, callee: Callee, t: Ty) -> bool {
        let Callee::Fn { def, .. } = callee else { return false };
        self.props(t) & (props::REFS | props::GENERIC) == props::REFS && !self.flows.makes_cells(self.p, &mut self.s.props, def)
    }
    fn with_room(&mut self, made: Set, given: Set) -> Set {
        let mut out = given;
        for t in self.s.sets.get(made).to_vec() {
            let is_alloc = match self.s.tokens.all[t as usize] {
                Token::Region { handler } => self.is_alloc_handler(handler),
                Token::Caller { alloc } => alloc,
                _ => false,
            };
            let t = if is_alloc && !self.s.sets.get(given).contains(&t) { self.s.tokens.room(t) } else { t };
            let one = self.s.sets.one(t);
            out = self.union(out, one);
        }
        out
    }
    fn values_with_refs(&mut self, callee: Callee, contract: &Flow, first: usize) -> bool {
        if let Callee::Value(_) = callee {
            return (first..self.pending.len()).any(|i| self.props(self.pending[i].ty) & props::FILLED_BY_RUNS != 0);
        }
        contract.callbacks.iter().enumerate().any(|(i, cb)| cb.is_some() && self.pending.get(first + i).copied().is_some_and(|op| self.closure_in(op.expr).is_none() && self.refs_given_to(op.ty).0))
    }
    fn refs_given_to(&mut self, value: Ty) -> (bool, Option<&'static FnTy>) {
        let ft = match value.kind() {
            TyKind::Closure(_, i, _) => self.b.closures.raw.get(i as usize).map(|c| {
                let params: Vec<(Mode, Ty)> = c.params.iter().map(|q| (q.mode, self.b.locals[q.local].ty)).collect();
                let TyKind::Fn(ft) = Ty::func_from(c.kind, &params, c.ret, &[], &c.fails, &c.from).kind() else { unreachable!() };
                ft
            }),
            _ => flow::callback_type(value, self.sig.map_or(&Generics::default(), |s| &s.generics)),
        };
        (ft.is_some_and(|ft| ft.params.iter().any(|q| self.props(q.1) & props::FILLED_BY_RUNS != 0)), ft)
    }
    fn link_through_values(&mut self, e: ExprId, callee: Callee, contract: &Flow, first: usize, site: &Site) {
        let mut runs: Vec<(&'static FnTy, Vec<(Ty, Val)>)> = vec![];
        if let Callee::Value(f) = callee {
            let types: Vec<Ty> = self.pending[first..].iter().map(|op| op.ty).collect();
            if self.was_asked_where_it_was_taken(f, &types) {
                return;
            }
            let given = (first..self.pending.len()).map(|i| (self.pending[i].ty, self.pending[i].val)).collect();
            runs.extend(self.refs_given_to(self.called_type(f)).1.map(|ft| (ft, given)));
        } else {
            for (i, cb) in contract.callbacks.iter().enumerate() {
                let (Some(cb), Some(op)) = (cb, self.pending.get(first + i).copied().filter(|op| self.closure_in(op.expr).is_none())) else { continue };
                let (true, Some(ft)) = self.refs_given_to(op.ty) else { continue };
                if cb.params.iter().all(|a| a.from.iter().all(|s| s & !PARAMETRIC == 0)) {
                    continue;
                }
                let given = ft.params.iter().zip(&cb.params).map(|(q, a)| {
                    let from = if a.explicit != 0 { [ANYWHERE | ALLOC; 3] } else { a.from };
                    (q.1, self.gather_all(&from, q.1, site, false))
                });
                runs.push((ft, given.collect()));
            }
        }
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        for (ft, given) in runs {
            let own = ft.needs.iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc)).then(|| self.alloc_region());
            let mut all = Val { owned: own.unwrap_or(Set::EMPTY), ..Val::NONE };
            for (t, v) in &given {
                if self.props(*t) & props::FILLED_BY_RUNS == 0 {
                    continue;
                }
                all = self.join(all, *v);
            }
            all.top = Set::EMPTY;
            for (ty, val) in given {
                let op = Operand { place: None, mode: Mode::Read, sliced: false, running: false, val, expr: e, ty, linear: false, called: false, poison: 0 };
                if self.props(ty) & props::FILLED_BY_RUNS != 0 && !self.link(&op, all, self.span(e)) {
                    break;
                }
            }
        }
    }
    fn minus(&mut self, a: Set, b: Set) -> Set {
        if a == b { Set::EMPTY } else { a }
    }
    fn is_iterator_next(&self, d: DefId) -> bool {
        d.is_some() && self.p.defs[d].name == Symbol::intern("next") && self.p.lang.items.get(&sym::ITER) == Some(&self.p.defs[d].parent)
    }

    pub fn callback_named_by(&self, mut e: ExprId) -> Option<ExprId> {
        while let ExprKind::Coerce(_, x) = self.b.exprs[e].kind {
            e = x;
        }
        matches!(self.b.exprs[e].kind, ExprKind::Local(_)).then_some(e)
    }
    fn promises_held(&self, val: Val) -> Vec<(Callback, &'static FnTy)> {
        let held = [val.owned, val.top, val.deep].into_iter().flat_map(|s| self.s.sets.get(s).iter());
        let mut from: Vec<LocalId> = held.filter_map(|t| if let Token::Param { local, .. } = self.s.tokens.all[*t as usize] { Some(local) } else { None }).collect();
        from.sort_unstable();
        from.dedup();
        from.into_iter().filter(|l| self.param_index(*l).is_some()).filter_map(|l| self.promised_to(l)).collect()
    }
    fn promises_in(&self, val: Val, given: Ty) -> Vec<(Callback, &'static FnTy)> {
        let own = Generics::default();
        let own = self.sig.map_or(&own, |s| &s.generics);
        let (Some(flow), Some(given)) = (self.flow, flow::callback_type(given, own)) else { return vec![] };
        let held = [val.top, val.deep].into_iter().flat_map(|s| self.s.sets.get(s).iter());
        let mut from: Vec<usize> = held.filter_map(|t| if let Token::Param { local, .. } = self.s.tokens.all[*t as usize] { self.param_index(local) } else { None }).collect();
        from.sort_unstable();
        from.dedup();
        let promised = |i: usize| {
            let ft = flow::callback_type(self.b.locals[self.b.params[i]].ty, own).filter(|ft| ft.params == given.params)?;
            Some((flow.callbacks.get(i)?.clone()?, ft))
        };
        from.into_iter().filter_map(promised).collect()
    }
    fn all_promised(&mut self, (cb, ft): &(Callback, &FnTy)) -> Vec<(usize, usize)> {
        let lent = flow::lent_by(ft);
        let of = |c: &mut Self, (j, (q, a)): (usize, (&(Mode, Ty), &flow::Argument))| {
            let k = c.props(q.1);
            let owns = if lent >> j & 1 == 0 || c.may_keep_its_owners(q.1) { props::O } else { 0 };
            [(OWNED, owns), (TOP, props::V0), (DEEP, props::V1)].into_iter().filter(|x| k & x.1 != 0 && a.explicit >> x.0 & 1 == 0).map(|x| (j, x.0)).collect::<Vec<_>>()
        };
        ft.params.iter().zip(&cb.params).enumerate().flat_map(|x| of(self, x)).collect()
    }
    fn views_promised(&mut self, x: &(Callback, &FnTy)) -> Vec<(usize, usize)> {
        self.all_promised(x).into_iter().filter(|x| x.1 != OWNED).collect()
    }
    pub fn check_callback_put_away(&mut self, pl: &Place, e: ExprId) {
        if std::mem::take(&mut self.hands_on) == Some(e) || !self.reach || !self.checks_contract {
            return;
        }
        for x in self.promises_in(pl.val, self.ty(e)) {
            if let Some((j, _)) = self.views_promised(&x).first() {
                return self.report_handed_on(None, e, x.1, *j);
            }
        }
    }
    fn promised_to(&self, local: LocalId) -> Option<(Callback, &'static FnTy)> {
        let cb = self.flow?.callbacks.get(self.param_index(local)?)?.clone()?;
        Some((cb, flow::callback_type(self.b.locals[local].ty, self.sig.map_or(&Generics::default(), |s| &s.generics))?))
    }
    fn not_to_be_lent(&mut self, set: Set, slot: usize, mask: Sources) -> Option<u32> {
        let sure = if self.checks_contract && slot != OWNED { mask & !ALLOC } else { mask };
        self.first_forbidden(set, mask, false).or_else(|| self.first_forbidden(set, sure, false))
    }
    fn lent_out_of(&mut self, known: Lent, first: usize) -> Option<Vec<(usize, Set)>> {
        if known == Lent::OPEN {
            return None;
        }
        let mut all = vec![];
        for (slot, of) in known.of.into_iter().enumerate() {
            for i in flow::bits(of as u64) {
                let op = self.pending.get(first + i).copied().filter(|op| slot != PLACE || op.place.is_some())?;
                all.push((slot, self.slot(&op, slot, false, false)));
            }
        }
        Some(all)
    }
    fn note_callbacks_handed_on(&mut self, callee: Callee, contract: &Flow, first: usize) {
        if !self.tells_cells || !self.reach || !matches!(callee, Callee::Fn { .. } | Callee::Trait { .. } | Callee::Service { .. }) {
            return;
        }
        for (i, op) in self.pending[first..].to_vec().into_iter().enumerate() {
            let ExprKind::Local(l) = self.b.exprs[op.expr].kind else { continue };
            if self.param_index(l).is_none() || self.promised_to(l).is_none() || contract.callbacks.get(i).is_none_or(|c| c.is_none()) {
                continue;
            }
            let known = aside(|| self.lent_by_its_bodies(callee, i));
            if let Some(all) = self.lent_out_of(known, first) {
                self.followed.push(op.expr);
                all.into_iter().for_each(|(slot, s)| self.note_given_to_callback(l, if slot == OWNED { [s, Set::EMPTY, Set::EMPTY] } else { [Set::EMPTY, s, Set::EMPTY] }));
            }
        }
    }
    fn check_callbacks_handed_on(&mut self, callee: Callee, contract: &Flow, sig: Option<&FnSig>, targs: Tys, first: usize) {
        if !self.reach {
            return;
        }
        let by_closures = self.lent_inside_of_closures(callee, first);
        for (i, theirs) in contract.callbacks.iter().enumerate() {
            let (Some(theirs), Some(op)) = (theirs, self.pending.get(first + i).copied().filter(|op| op.poison == 0 && self.closure_in(op.expr).is_none())) else { continue };
            for x in self.promises_in(op.val, op.ty) {
                for (j, slot) in self.all_promised(&x) {
                    let Some(lent) = theirs.params.get(j) else { continue };
                    let is_made = sig.and_then(|s| Some((s, flow::callback_type(s.params.get(i)?.ty, &s.generics)?.params.get(j)?.1))).is_none_or(|(s, t)| self.may_be_made(s, t));
                    let is_unsaid = lent.explicit >> slot & 1 != 0;
                    let is_made = is_made && self.hands_alloc(callee, sig);
                    let known = if is_unsaid || !self.checks_contract { self.lent_by_its_bodies(callee, i) } else { Lent::OPEN };
                    let all = match self.lent_out_of(known, first).filter(|_| is_unsaid) {
                        Some(all) => all,
                        None if is_unsaid && self.checks_contract && slot != OWNED => return self.report_handed_on(Some(callee), op.expr, x.1, j),
                        None if is_unsaid => vec![(slot, self.all_it_can_lend(is_made, first, flow::lent_by(x.1) >> j & 1 != 0, slot))],
                        None => {
                            let needs = self.handed_over(callee, sig);
                            let site = self.site(callee, contract, needs, targs, first, false, false, false);
                            let of = if known == Lent::OPEN { !0 } else { flow::sources_of(known.of.iter().fold(0, |a, s| a | *s)) };
                            let of = if is_made { of } else { of & !ALLOC };
                            let all = self.gather_all(&lent.from.map(|s| s & of), x.1.params[j].1, &site, false);
                            vec![(slot, [all.owned, all.top, all.deep][slot])]
                        }
                    };
                    let all: Vec<(usize, Set)> = all.into_iter().chain([(slot, by_closures[slot])]).collect();
                    let (mode, piece) = x.1.params[j];
                    let is_part = match piece.kind() {
                        TyKind::Slice(x) | TyKind::View(x) => slot == DEEP && matches!(x.kind(), TyKind::Param(..)),
                        TyKind::Param(..) => slot != OWNED,
                        _ => false,
                    };
                    let all = if is_part && !self.may_lead_into_itself(self.sig) && !self.may_lead_into_itself(sig) {
                        all.into_iter().map(|(of, s)| (of, self.s.sets.filter(s, |t| !matches!(self.s.tokens.all[t as usize], Token::Loan { .. })))).collect()
                    } else {
                        all
                    };
                    let stays = mode == Mode::Read && !self.may_keep_its_owners(piece);
                    let from = x.0.params[j].from;
                    let ends = |(of, s): (usize, Set)| match of {
                        OWNED if stays => None,
                        OWNED => self.not_to_be_lent(s, OWNED, from[OWNED]),
                        _ => self.not_to_be_lent(s, slot, from[slot]),
                    };
                    if let Some(t) = all.into_iter().find_map(ends) {
                        return self.report_escape(t, DEEP, self.span(op.expr), "the callback's argument");
                    }
                }
            }
        }
    }
    fn check_callbacks_held(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize) {
        if !self.reach || self.flow.is_none_or(|f| f.callbacks.iter().all(Option::is_none)) {
            return;
        }
        let none = Generics::default();
        let generics = self.sig.map_or(&none, |s| &s.generics);
        let is_of_std = !matches!(callee, Callee::Value(_)) && self.p.is_std(named(callee));
        let open_in = |t: Ty, of: Ty| t.any(&mut |x| matches!(x.kind(), TyKind::Param(..)) && of.any(&mut |y| x == y));
        let by_closures = self.lent_inside_of_closures(callee, first);
        for op in self.pending[first..].to_vec() {
            if op.poison != 0 || matches!(op.ty.kind(), TyKind::Ptr(_)) || self.is_callback_operand(&op) || !flow::holds_callable(self.p, generics, op.ty.erase_views()) {
                continue;
            }
            for (cb, ft) in self.promises_held(op.val) {
                let lent = flow::lent_by(ft);
                for (j, slot) in self.all_promised(&(cb.clone(), ft)) {
                    let asked = ft.params[j].1;
                    let makes = slot == OWNED && !is_of_std && asked.has(flags::PARAM) && self.hands_alloc(callee, sig) && sig.is_none_or(|s| s.generics.params.iter().enumerate().any(|(i, q)| self.may_be_made(s, Ty::param(i as u32, q.name))));
                    let mut all = if makes { self.alloc_region() } else { Set::EMPTY };
                    all = self.union(all, by_closures[slot]);
                    for other in self.pending[first..].to_vec() {
                        if open_in(asked, other.ty) && !self.is_callback_operand(&other) && !flow::holds_callable(self.p, generics, other.ty.erase_views()) {
                            let kept = self.kept_of_what_is_lent(&other, lent >> j & 1 != 0)[slot];
                            all = self.union(all, kept);
                        }
                    }
                    if let Some(t) = self.not_to_be_lent(all, slot, cb.params[j].from[slot]) {
                        return self.report_escape(t, DEEP, self.span(op.expr), "the callback's argument");
                    }
                }
            }
        }
    }
    fn may_lead_into_itself(&self, sig: Option<&FnSig>) -> bool {
        let lends = |m: DefId| self.p.fns.get(&m).is_none_or(|s| !s.from.is_empty() || s.params.iter().any(|q| flow::callback_type(q.ty, &s.generics).is_some()));
        let of_trait = |t: DefId| self.p.traits.get(&t).is_none_or(|t| t.methods.iter().any(|m| lends(m.1)));
        sig.is_none_or(|s| s.generics.bounds.iter().any(|b| dream_sema::resolve::with_supers(self.p, b.ty, b.trait_).iter().any(|t| of_trait(t.def))))
    }
    fn may_be_made(&self, sig: &FnSig, t: Ty) -> bool {
        let t = t.erase_views();
        let has_methods = |b: &Bound| dream_sema::resolve::with_supers(self.p, b.ty, b.trait_).iter().any(|t| self.p.traits.get(&t.def).is_none_or(|t| !t.methods.is_empty()));
        !matches!(t.kind(), TyKind::Param(..)) || sig.generics.bounds.iter().any(|b| b.ty == t && has_methods(b))
    }
    fn lent_inside_of_closures(&mut self, callee: Callee, first: usize) -> [Set; 3] {
        let mut all = [Set::EMPTY; 3];
        if self.lent_inside.is_empty() {
            return all;
        }
        let from = first - (matches!(callee, Callee::Value(_)) && first > 0) as usize;
        for at in from..self.pending.len() {
            let TyKind::Closure(_, i, _) = self.pending[at].ty.erase_views().kind() else { continue };
            let lent = self.lent_inside.get(i as usize).copied().unwrap_or_default();
            all = [OWNED, TOP, DEEP].map(|slot| self.union(all[slot], lent[slot]));
        }
        all
    }
    fn note_lent_inside(&mut self, held: &[LocalId], lent: [Set; 3]) {
        let mut runs: Vec<usize> = held.iter().filter_map(|l| self.closure_param(*l)).map(|x| x.0).collect();
        runs.sort_unstable();
        runs.dedup();
        for r in runs {
            let c = self.runs[r].closure;
            let own: Vec<LocalId> = self.b.closures[c].params.iter().map(|q| q.local).collect();
            for (slot, set) in lent.into_iter().enumerate() {
                let others = self.s.sets.filter(set, |t| !matches!(self.s.tokens.all[t as usize], Token::Param { local, .. } if own.contains(&local)));
                self.lent_inside[c.0 as usize][slot] = self.union(self.lent_inside[c.0 as usize][slot], others);
            }
        }
    }
    fn params_in(&self, val: Val) -> Vec<LocalId> {
        let held = [val.owned, val.top, val.deep].into_iter().flat_map(|s| self.s.sets.get(s).iter());
        held.filter_map(|t| if let Token::Param { local, .. } = self.s.tokens.all[*t as usize] { Some(local) } else { None }).collect()
    }
    fn note_callbacks_of_closures(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize) {
        if !self.reach || self.runs.is_empty() || self.sig.is_none_or(|s| s.generics.params.is_empty()) {
            return;
        }
        let none = Generics::default();
        let generics = self.sig.map_or(&none, |s| &s.generics);
        let is_of_std = !matches!(callee, Callee::Value(_)) && self.p.is_std(named(callee));
        let by_closures = self.lent_inside_of_closures(callee, first);
        for op in self.pending[first..].to_vec() {
            if matches!(op.ty.kind(), TyKind::Ptr(_) | TyKind::Closure(..)) || !flow::holds_callable(self.p, generics, op.ty.erase_views()) {
                continue;
            }
            let held: Vec<LocalId> = self.params_in(op.val).into_iter().filter(|l| self.closure_param(*l).is_some()).collect();
            if held.is_empty() {
                continue;
            }
            let makes = !is_of_std && self.hands_alloc(callee, sig);
            let all = [OWNED, TOP, DEEP].map(|slot| {
                let given = self.all_it_can_lend(makes, first, true, slot);
                self.union(given, by_closures[slot])
            });
            self.note_lent_inside(&held, all);
        }
    }
    fn all_it_can_lend(&mut self, is_made: bool, first: usize, is_lent: bool, slot: usize) -> Set {
        let mut all = if slot == OWNED && is_made { self.alloc_region() } else { Set::EMPTY };
        for op in self.pending[first..].to_vec() {
            if !self.is_callback_operand(&op) {
                let kept = self.kept_of_what_is_lent(&op, is_lent)[slot];
                all = self.union(all, kept);
            }
        }
        all
    }
    fn check_callback_arguments(&mut self, f: ExprId, first: usize) {
        if !self.reach {
            return;
        }
        if matches!(self.ty(f).erase_views().kind(), TyKind::Fn(ft) if ft.kind == FnKind::Address && ft.params.iter().all(|q| q.0 != Mode::Mut)) {
            return;
        }
        let ExprKind::Local(l) = self.b.exprs[f].kind else {
            let held = self.pending[first - 1];
            let promised = self.promises_in(held.val, held.ty.erase_views());
            let held = self.params_in(held.val);
            self.note_what_a_closure_lends(&held, first);
            return promised.iter().for_each(|(cb, ft)| self.check_lent_to(cb, ft, first));
        };
        let mut held = self.params_in(self.s.state.cells[l.0 as usize].val);
        held.push(l);
        self.note_what_a_closure_lends(&held, first);
        let promised = match self.param_index(l) {
            Some(_) => self.promised_to(l).into_iter().collect(),
            None => self.promises_in(self.s.state.cells[l.0 as usize].val, self.b.locals[l].ty),
        };
        promised.iter().for_each(|(cb, ft)| self.check_lent_to(cb, ft, first));
    }
    fn note_what_a_closure_lends(&mut self, held: &[LocalId], first: usize) {
        if self.runs.is_empty() || self.sig.is_none_or(|s| s.generics.params.is_empty()) || !held.iter().any(|l| self.closure_param(*l).is_some()) {
            return;
        }
        let mut all = [Set::EMPTY; 3];
        for op in self.pending[first..].to_vec() {
            let kept = self.kept_of_what_is_lent(&op, false);
            all = [OWNED, TOP, DEEP].map(|slot| self.union(all[slot], kept[slot]));
        }
        self.note_lent_inside(held, all);
    }
    fn may_keep_its_owners(&mut self, lent: Ty) -> bool {
        self.props(lent) & (props::COPIED_OWNERS | props::SHARED | props::VIEWS_OWNED) != 0
    }
    fn kept_of_what_is_lent(&mut self, op: &Operand, is_lent: bool) -> [Set; 3] {
        let mut all = [OWNED, TOP, DEEP].map(|slot| self.slot(op, slot, false, false));
        let k = self.props(op.ty);
        for (slot, _) in [(TOP, props::V0), (DEEP, props::V1)].into_iter().filter(|x| k & x.1 == 0) {
            let behind = self.regions(all[slot]);
            all[OWNED] = if k & props::O != 0 { self.union(all[OWNED], behind) } else { all[OWNED] };
            all[slot] = Set::EMPTY;
        }
        if is_lent && !self.may_keep_its_owners(op.ty) {
            all[OWNED] = Set::EMPTY;
        }
        all
    }
    fn with_homes_of_what_is_taken(&mut self, owned: Set) -> Set {
        let mut out = owned;
        for t in self.s.sets.get(owned).to_vec() {
            let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { continue };
            let Some((run, i)) = self.closure_param(local).filter(|_| slot as usize == OWNED && self.kind_of(local.0) == Some(LocalKind::Param(Mode::Move))) else { continue };
            let home = self.runs[run].begun.get(i).map_or(Set::EMPTY, |v| v.home);
            if home.is_empty() || self.is_handed_alloc(&self.b.closures[self.runs[run].closure]) || !self.owns_what_it_can_grow(self.b.locals[local].ty) {
                continue;
            }
            let others = self.s.sets.filter(out, |x| x != t);
            out = self.union(others, home);
        }
        out
    }
    fn note_what_is_lent(&mut self, f: ExprId, first: usize) {
        let ExprKind::Local(l) = self.b.exprs[f].kind else { return };
        if !self.tells_cells || !self.reach || self.param_index(l).is_none() {
            return;
        }
        let own = Generics::default();
        let lent = flow::callback_type(self.b.locals[l].ty, self.sig.map_or(&own, |s| &s.generics)).map_or(0, flow::lent_by);
        for (j, op) in self.pending[first..].to_vec().into_iter().enumerate() {
            let sets = self.kept_of_what_is_lent(&op, lent.checked_shr(j as u32).unwrap_or(0) & 1 != 0);
            self.note_given_to_callback(l, sets);
        }
    }
    fn check_lent_to(&mut self, cb: &Callback, ft: &FnTy, first: usize) {
        let lent = flow::lent_by(ft);
        for (j, a) in cb.params.iter().enumerate() {
            let Some(op) = self.pending.get(first + j).copied().filter(|op| op.poison == 0) else { continue };
            let mut all = self.kept_of_what_is_lent(&op, lent >> j & 1 != 0);
            all[OWNED] = self.with_homes_of_what_is_taken(all[OWNED]);
            for (slot, set) in all.into_iter().enumerate() {
                if a.explicit >> slot & 1 == 0 && let Some(t) = self.not_to_be_lent(set, slot, a.from[slot]) {
                    self.report_escape(t, DEEP, self.span(op.expr), "the callback's argument");
                }
            }
        }
    }

    fn owns_what_it_can_grow(&mut self, t: Ty) -> bool {
        let k = self.props(t);
        k & (props::GROWS | props::ITERATOR | props::CONFINED | props::SHARED | props::EXCLUSIVE | props::GENERIC | props::STORES_LINEAR) == props::GROWS && (k & props::LINEAR == 0 || k & props::RAW == 0 && !flow::keeps_a_linear_of_a_trusted_module(self.p, t))
    }
    pub fn passes_on(&mut self, t: Ty) -> bool {
        self.props(t) & props::PASSES != 0
    }
    fn awaits(&mut self, sig: Option<&FnSig>, targs: Tys) -> Option<Ty> {
        let sig = sig?;
        let handed = sig.params.iter().filter_map(|q| flow::callback_type(q.ty, &sig.generics)).flat_map(|f| f.params.iter());
        handed.map(|q| q.1.subst(targs)).find(|t| self.passes_on(*t))
    }
    fn makes_the_answer(&mut self, callee: Callee, sig: Option<&FnSig>, first: usize) -> bool {
        let Callee::Fn { .. } = callee else { return false };
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        let is_known = |c: &Self, s: Ty| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc || c.p.defs[d].sealed);
        let mut callbacks = 0;
        for op in self.pending[first..].to_vec() {
            if self.is_callback_operand(&op) {
                callbacks += 1;
            } else if self.props(op.ty) & (props::PASSES | props::CHANNELS) != 0 {
                return false;
            }
        }
        callbacks == 1 && sig.is_some_and(|s| s.needs.iter().all(|s| is_known(self, *s)))
    }
    fn told_by_asker(&mut self, call: ExprId, c: ClosureId, handed: &mut [Val]) {
        let Some(known) = self.asked.iter().find(|a| a.0 == call).map(|a| a.1) else { return };
        for (q, v) in self.b.closures[c].params.iter().zip(handed) {
            let t = self.b.locals[q.local].ty;
            if self.passes_on(t) {
                *v = self.mask(known, t);
            }
        }
    }
    fn handed_on(&mut self, (callee, sig, contract): (Callee, Option<&FnSig>, &Flow), (at, j): (usize, usize), (t, a): (Ty, &flow::Argument), first: usize, (services, own): (Set, Set)) -> Val {
        let asked = sig.and_then(|s| flow::callback_type(s.params.get(at)?.ty, &s.generics)).and_then(|ft| ft.params.get(j).copied());
        let told = asked.filter(|x| x.0 != Mode::Mut).and_then(|x| self.all_that_can_be_in_it((callee, sig, contract), x.1, t, first));
        let from = told.map_or(a.from, |all| [a.from[OWNED], a.from[TOP] & all, a.from[DEEP] & all]);
        let alloc = self.alloc_region();
        let site = Site { first, has_callee: false, wraps: contract.wraps, reads: 0, alloc, services, ties: Set::EMPTY, runs: Set::EMPTY, exclusive: false, texts: false };
        let from = self.with_owners_shown(from, a.held, t);
        let v = self.gather_all(&from, t, &site, false);
        let owned = self.gather_all(&from, t, &Site { services: own, ..site }, false).owned;
        Val { owned, ..v }
    }
    #[allow(clippy::too_many_arguments)]
    fn handed_to_closure(&mut self, (callee, sig, contract): (Callee, Option<&FnSig>, &Flow), given: &[GivenClosure], made: &[Val], k: usize, first: usize, (services, own): (Set, Set), homes: &dyn Fn(&mut Self, bool) -> Set) -> Vec<Val> {
        let (at, c, _, Some(cb)) = &given[k] else { return vec![] };
        let is_once = self.b.closures[*c].kind == FnKind::Once;
        let held: Vec<Val> = given.iter().map(|g| self.pending[first + g.0].val).collect();
        for (j, g) in given.iter().enumerate() {
            self.pending[first + g.0].val = if j == k && is_once { Val::NONE } else { made[j] };
        }
        let homes = [homes(self, false), homes(self, true)];
        let mut handed = vec![];
        for (j, (q, a)) in self.b.closures[*c].params.iter().zip(&cb.params).enumerate() {
            let t = self.b.locals[q.local].ty;
            let v = self.handed_on((callee, sig, contract), (*at, j), (t, a), first, (services, own));
            let home = match self.props(t) {
                k if k & props::HOLDS_RUNS != 0 => homes[1],
                k if k & props::GROWS != 0 => homes[0],
                _ => Set::EMPTY,
            };
            handed.push(Val { home, ..v });
        }
        for (g, v) in given.iter().zip(held) {
            self.pending[first + g.0].val = v;
        }
        handed
    }
    fn is_boxed_for(&self, callee: Callee, param: usize) -> bool {
        let def = named(callee);
        def.is_some() && self.p.fns.get(&def).and_then(|s| flow::callback_type(s.params.get(param)?.ty, &s.generics)).is_some_and(|ft| ft.kind == FnKind::Owned)
    }
    pub fn may_give_out_what_it_shows(&self, callee: Callee, param: usize) -> bool {
        let (Callee::Fn { def, args } | Callee::Trait { method: def, args, .. }) = callee else { return false };
        let sig = self.p.sig(def);
        let b = self.b;
        let shows = |t: Ty| {
            let mut holds_a_view = |t: Ty| matches!(t.kind(), TyKind::Closure(d, c, _) if d == self.def && b.closures[ClosureId(c)].captures.iter().any(|q| !q.ghost && (!b.closures[ClosureId(c)].moves || self.is_view_like(b.locals[q.local].ty))));
            crate::moved::may_show(self.p, t, &mut holds_a_view, &mut vec![])
        };
        let is_filled = |l: LocalId| match b.locals[l].ty.kind() {
            TyKind::Slice(x) | TyKind::MutRef(x) if !b.locals[l].mutable => shows(x),
            _ => shows(b.locals[l].ty),
        };
        let keeps = |t: Ty| matches!(t.kind(), TyKind::Closure(d, c, _) if d == self.def && b.closures[ClosureId(c)].captures.iter().any(|q| !q.ghost && q.mode == Mode::Mut && is_filled(q.local)));
        crate::moved::ways_out(sig, param).any(|t| shows(t.subst(args))) || b.args[self.handed].iter().enumerate().any(|(i, a)| i != param && keeps(self.ty(a.value)))
    }
    fn is_view_like(&self, t: Ty) -> bool {
        crate::moved::may_show(self.p, t, &mut |_| false, &mut vec![])
    }
    fn check_places_of_closures_inside(&mut self, e: ExprId, callee: Callee, param: usize) {
        _ = self.own_closures_in(self.ty(e)).into_iter().any(|c| self.places_shown.get(c as usize).is_some_and(|x| x.is_some()) && self.check_place_shown_by_a_call(ClosureId(c), self.span(e), callee, param));
    }
    fn check_places_of_closures_given_by(&mut self, e: ExprId, sig: &FnSig, callee: Callee, param: usize, targs: Tys) {
        let given: Vec<u32> = crate::moved::callbacks_given_by(sig, param).into_iter().flat_map(|i| self.own_closures_in(targs[i as usize])).collect();
        for c in given {
            if self.places_shown.get(c as usize).is_some_and(|x| x.is_some()) && self.may_give_out_what_it_shows(callee, param) {
                return self.report_place_shown_by_a_call(ClosureId(c), self.span(e), callee);
            }
        }
    }
    fn own_closures_in(&self, t: Ty) -> Vec<u32> {
        let mut inside = vec![];
        t.any(&mut |t| {
            inside.extend(if let TyKind::Closure(d, c, _) = t.kind() { (d == self.def).then_some(c) } else { None });
            false
        });
        inside
    }
    fn check_places_of_a_named_closure(&mut self, f: ExprId, callee: Callee, param: usize, is_moved_beside: bool) {
        let TyKind::Closure(d, c, _) = self.ty(f).kind() else { return };
        let shows = d == self.def && self.reach && !matches!(self.b.exprs[f].kind, ExprKind::Closure(_)) && self.places_shown.get(c as usize).is_some_and(|x| x.is_some());
        if shows && self.check_place_shown_by_a_call(ClosureId(c), self.span(f), callee, param) {
            return;
        }
        if shows && !self.is_boxed_for(callee, param) && (is_moved_beside || crate::outlive::may_run_later(self.p, self.flows, callee, param).may_be()) {
            self.check_place_shown_by_a_task(ClosureId(c), self.span(f));
        }
    }
    fn note_given_up(&mut self, f: ExprId, callee: Callee, param: usize) {
        let TyKind::Closure(_, c, _) = self.ty(f).kind() else { return };
        if self.homes.is_none() || !self.runs_once(self.ty(f)) || self.always_runs(callee, param) || self.is_given_for_good(callee, param) {
            return;
        }
        let Some(closure) = self.b.closures.raw.get(c as usize) else { return };
        for cap in &closure.captures {
            if cap.mode == Mode::Move && !self.is_copy(self.b.locals[cap.local].ty) {
                self.homes.as_mut().unwrap().give_up(f, cap.local);
            }
        }
    }
    fn is_given_for_good(&self, callee: Callee, param: usize) -> bool {
        let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return false };
        self.p.sig(def).params.get(param).is_some_and(|q| q.mode == Mode::Move)
    }
    fn only_runs(&self, callee: Callee, param: usize) -> bool {
        crate::runs::only_runs(self.p, self.flows, callee, param)
    }
    fn take_copies(&mut self, c: ClosureId) {
        for &(pat, init) in &self.b.closures[c].copies {
            let val = self.expr(init);
            if let PatKind::Bind { local, .. } = self.b.pats[pat].kind {
                self.declare(local, Cell { val, ..Cell::default() });
            }
        }
    }
    pub fn closure(&mut self, e: ExprId, c: ClosureId, given: Option<(Callback, Vec<Val>, Set)>, (overlap, entered): (Callbacks, Option<Entered>), passed: Option<(Callee, usize)>) -> (Val, Val) {
        let closure = &self.b.closures[c];
        let keeps_alloc = std::mem::take(&mut self.keeps_alloc) == Some(c);
        let is_called_here = std::mem::take(&mut self.called_here) == Some(c);
        let owned = closure.moves;
        let given = given.filter(|_| !self.is_told_apart(c));
        if passed.is_none() {
            self.take_copies(c);
        }
        let mut captured = Val::NONE;
        let mut saved = vec![];
        let mut looks = vec![];
        let is_only_run = owned && self.homes.is_some() && passed.map_or(is_called_here, |(callee, i)| self.homes.as_ref().unwrap().is_over_where_it_begins(c) || self.only_runs(callee, i));
        let ends_with_a_scope = owned && self.homes.is_some() && !is_only_run && passed.is_some_and(|(callee, i)| crate::outlive::ends_with_a_scope(self.p, self.flows, callee, i));
        if owned {
            for cap in &closure.captures {
                let pl = self.capture_place(cap.local);
                let t = self.b.locals[cap.local].ty;
                let v = if self.is_copy(t) {
                    self.access(&pl, Access::Read, self.span(e));
                    self.mask(pl.val, t)
                } else {
                    let may_stay = is_only_run && (closure.kind != FnKind::Once || !self.b.locals[cap.local].mutable);
                    let is_assigned = self.homes.is_some() && self.is_assigned(cap.local);
                    let waits = ends_with_a_scope && !self.b.locals[cap.local].mutable && self.s.state.cells[cap.local.0 as usize].gone.is_empty();
                    if let Some(homes) = self.homes.as_mut() {
                        looks.push(homes.begin_to_look(cap.local, may_stay, waits, is_assigned));
                    }
                    self.move_out(&pl, t, self.span(e))
                };
                captured = self.join_captured(captured, v, self.b.locals[cap.local].ty);
                if self.homes.is_some() && self.reach {
                    self.note_captured(c, cap.local, v.home);
                }
                let i = cap.local.0 as usize;
                let was = self.s.state.cells[i];
                saved.push((i, was));
                self.s.state.set(i, Cell { val: v, ..Cell::default() });
            }
        }
        if self.homes.is_some() && self.reach {
            self.note_what_it_may_take(c, owned);
        }
        let body = match &given {
            Some((cb, ..)) => (*cb.body).clone(),
            None => self.closure_contract(c),
        };
        let kept: Vec<LocalId> = if owned { closure.captures.iter().map(|q| q.local).filter(|l| self.is_linear(self.b.locals[*l].ty)).collect() } else { vec![] };
        if let Some(l) = kept.first()
            && self.reach
            && !passed.is_some_and(|(callee, i)| self.always_runs(callee, i) || self.starts_task(callee))
        {
            self.report_lost_capture(*l, self.span(e));
        }
        let knows_its_caller = given.is_some();
        let is_away = |l: &LocalId| !self.s.state.cells[l.0 as usize].gone.is_empty();
        let away: Vec<LocalId> = if owned || self.homes.is_none() { vec![] } else { closure.captures.iter().map(|q| q.local).filter(is_away).collect() };
        if let Some(homes) = self.homes.as_mut() {
            away.iter().for_each(|l| homes.begins_without(c, *l));
        }
        let mut log = vec![];
        let mut behind = vec![];
        let poisoned: Vec<(u32, u32)> = if self.p.is_trusted(self.def) { self.holders.iter().map(|h| (*h, self.s.state.cells[*h as usize].poison)).collect() } else { vec![] };
        let mut written = vec![];
        let mut value = Val::NONE;
        let mut error = Val::NONE;
        let m = self.s.state.mark();
        let before = self.reach;
        let provides = self.provides.len();
        loop {
            let head = self.s.state.here(m);
            for q in closure.params.iter().filter(|q| q.mode == Mode::Mut && matches!(self.b.locals[q.local].ty.kind(), TyKind::Slice(_))) {
                self.sliced.insert(q.local.0 as usize);
            }
            self.runs.push(Run {
                closure: c,
                callbacks: if given.is_some() { overlap } else { Callbacks::IN_TURN },
                entered,
                provides: provides as u32,
                born: self.s.state.clock,
                mark: head,
                scope: self.scopes.len() as u32 + !closure.given.is_empty() as u32,
                pending: self.pending.len() as u32,
                log: std::mem::take(&mut log),
                written: std::mem::take(&mut written),
                behind: std::mem::take(&mut behind),
                scratch: self.scratch.len() as u32,
                ended: vec![],
                returns: None,
                value: Val::NONE,
                error: Val::NONE,
                given: Set::EMPTY,
                filled: Set::EMPTY,
                begun: vec![],
                away: away.clone(),
                lent: vec![],
                homes_of_params: vec![],
                body: body.clone(),
            });
            if !closure.given.is_empty() {
                self.open();
            }
            for (service, handler) in &closure.given {
                self.declare(*handler, Cell::default());
                self.provide(*service, *handler);
            }
            self.open();
            self.linears.extend(kept.iter().copied());
            for (j, q) in closure.params.iter().enumerate() {
                let mut cell = self.param_cell(q.local, q.mode);
                let mut lent = Set::EMPTY;
                if let Some((cb, handed, services)) = &given
                    && let (Some(a), Some(from)) = (cb.params.get(j), handed.get(j))
                {
                    let t = self.b.locals[q.local].ty;
                    let from = Val { home: if self.is_handed_alloc(closure) { Set::EMPTY } else { from.home }, ..*from };
                    let keep = |s: Set, slot: usize| if a.explicit >> slot & 1 != 0 { s } else { Set::EMPTY };
                    let passes_on = q.mode == Mode::Move && self.passes_on(t);
                    let owned = if q.mode == Mode::Move && self.owns_what_it_can_grow(t) { self.union(from.home, cell.val.home) } else { cell.val.owned };
                    cell.val = if passes_on { Val::NONE } else { Val { owned: keep(owned, OWNED), top: keep(cell.val.top, TOP), deep: keep(cell.val.deep, DEEP), ..cell.val } };
                    cell.val = self.join(cell.val, from);
                    let made = from.all(&mut self.s.sets);
                    if self.props(t) & (props::REFS | props::CHANNELS) != 0 && !made.is_empty() && self.may_be_made_by_a_callback(made) {
                        let may_get = self.with_what_cells_may_get(cell.val, t);
                        let may_get = self.outside_closure(may_get, c);
                        cell.val = self.join(cell.val, may_get);
                    }
                    if let Some((Callee::Service { method, service, .. }, _)) = passed {
                        let builder = Builder { p: self.p, props: &mut self.s.props };
                        let from_caller = self.p.fns.get(&method).is_some_and(|s| builder.needs_alloc(s)) && (q.mode == Mode::Move || self.owns_what_it_can_grow(t));
                        let has_no_memory = from_caller || Builder { p: self.p, props: &mut self.s.props }.hands_back(service);
                        let v = self.mask(Val { owned: if has_no_memory { Set::EMPTY } else { *services }, top: *services, deep: *services, home: Set::EMPTY, beside: Set::EMPTY }, t);
                        cell.val = self.join(cell.val, v);
                    }
                    if q.mode == Mode::Mut && a.explicit >> OWNED & 1 != 0 && self.owns_what_it_can_grow(t) && !self.is_handed_alloc(closure) && self.has_alloc() {
                        lent = cell.val.home;
                    }
                }
                if q.mode == Mode::Mut {
                    let given = self.union(self.runs.last().unwrap().given, cell.val.home);
                    self.runs.last_mut().unwrap().given = given;
                    let by_service = matches!(passed, Some((Callee::Service { .. }, _)));
                    if knows_its_caller && !by_service && self.owns_what_it_can_grow(self.b.locals[q.local].ty) {
                        let own = self.s.tokens.id(Token::Param { local: q.local, slot: OWNED as u8 });
                        self.runs.last_mut().unwrap().homes_of_params.push((own, cell.val.home));
                    }
                }
                if self.is_written_text(q.local) {
                    cell.val = Val::NONE;
                }
                self.runs.last_mut().unwrap().begun.push(cell.val);
                self.runs.last_mut().unwrap().lent.push(lent);
                self.declare(q.local, cell);
                if q.pat.is_some() {
                    let lent = crate::pattern::is_lent(self.b.locals[q.local].ty);
                    let pl = self.capture_place(q.local);
                    let pl = if lent && pl.reach == Reach::Owned { Place { reach: Reach::Exclusive, ..pl } } else { pl };
                    self.bind(q.pat, pl, q.mode == Mode::Move && !lent);
                }
            }
            let parts = self.parts.count();
            let v = self.expr(closure.body);
            self.parts_end_with(parts, closure.body);
            if self.reach {
                self.leave_fn(v, closure.body, false);
            }
            self.reach = false;
            self.close(Span::NONE);
            if !closure.given.is_empty() {
                self.close(Span::NONE);
                self.provides.truncate(provides);
            }
            let r = self.runs.pop().unwrap();
            self.scratch.truncate(r.scratch as usize);
            (log, written, behind) = (r.log, r.written, r.behind);
            let (made, failed) = (self.without_given(r.value, closure), self.without_given(r.error, closure));
            value = self.join_apart(value, made);
            error = self.join(error, failed);
            let filled = self.without_given(Val { home: r.filled, ..Val::NONE }, closure).home;
            let handed_on = self.union(error.home, filled);
            value.home = self.union(value.home, handed_on);
            self.s.state.undo(head);
            self.reach = before;
            if given.is_none() && r.returns.as_ref().is_some_and(|d| self.s.state.moves_older(d, r.born, &self.s.sets)) {
                self.single_use.insert(c.0 as usize);
            }
            let once = closure.kind == FnKind::Once || self.single_use.contains(c.0 as usize);
            if (!owned || once) && self.homes.is_some() {
                let missing = r.returns.as_ref().map_or(vec![], |d| self.s.state.newly_gone(d, r.born, &self.s.sets));
                let over = r.returns.as_ref().map_or(vec![], |d| self.s.state.over_in(d, |p| self.s.tokens.paths[p as usize].is_root(), &self.s.sets));
                let is_changed = |l: u32| closure.captures.iter().any(|q| q.local.0 == l && q.mode != Mode::Read && !q.ghost);
                let elsewhere: Vec<u32> = written.iter().copied().filter(|l| !is_changed(*l) || !r.returns.as_ref().is_some_and(|d| self.s.state.is_of_the_same_home(d, *l))).collect();
                self.note_what_it_changes(c, &written);
                self.note_used_up(c, &missing, &over, &elsewhere);
                self.note_surely_handed(c, r.returns.as_ref());
                if owned && (passed.is_none() || closure.kind == FnKind::Once) && r.returns.is_some() {
                    self.note_never_taken(c, &missing, &written);
                }
            }
            if closure.kind == FnKind::Once
                && let Some(d) = &r.returns
                && self.s.state.moves_older(d, r.born, &self.s.sets)
                && passed.is_some_and(|(callee, i)| self.always_runs(callee, i))
            {
                self.s.state.apply(r.returns.unwrap());
                break;
            }
            let grew = r.returns.is_some_and(|d| self.s.state.widen(d, &mut self.s.sets));
            if !grew || once {
                break;
            }
        }
        for (h, poison) in poisoned {
            let cell = self.s.state.cells[h as usize];
            if cell.poison != poison && self.events[cell.poison as usize].by_pointer {
                self.s.state.set(h as usize, crate::state::Cell { poison, ..cell });
            }
        }
        self.provides.truncate(provides);
        if self.homes.is_some() && self.reach {
            self.note_failing_closure(c, error.home);
        }
        let runs = passed.map_or(is_called_here, |(callee, i)| self.always_runs(callee, i));
        if !owned && let Some(homes) = self.homes.as_mut() {
            homes.note_whether_it_runs(c, runs);
        }
        let goes_over = passed.is_some_and(|(callee, i)| self.is_given_for_good(callee, i));
        if !owned && !runs && !goes_over && self.homes.is_some() && passed.is_some_and(|p| !self.starts_task(p.0)) {
            let taken: Vec<LocalId> = closure.captures.iter().filter(|q| (q.mode == Mode::Move || q.mode == Mode::Read && self.homes.as_ref().unwrap().may_leave_without(c).any(|u| u.0 == q.local)) && !self.is_copy(self.b.locals[q.local].ty)).map(|q| q.local).collect();
            taken.into_iter().for_each(|l| self.homes.as_mut().unwrap().give_up(closure.body, l));
        }
        let is_ended_by_its_caller = owned && closure.captures.iter().any(|q| q.mode == Mode::Mut);
        let runs = runs || is_ended_by_its_caller;
        if !closure.captures.is_empty() && self.reach {
            let given = [(value, closure.ret), (error, Ty::error_set(&closure.fails))].map(|(v, t)| (self.mask(v, t), t));
            self.note_what_it_shows(c, given);
            let shown = self.place_it_shows(c, given);
            if let Some(known) = self.places_shown.get_mut(c.0 as usize) {
                *known = shown.or(*known);
            }
            let is_moved_beside = closure.kind == FnKind::Once && overlap != Callbacks::IN_TURN;
            let is_told = passed.is_some_and(|(callee, i)| self.check_place_shown_by_a_call(c, self.span(e), callee, i));
            if !is_told && passed.is_some_and(|(callee, i)| !self.is_boxed_for(callee, i) && (is_moved_beside || crate::outlive::may_run_later(self.p, self.flows, callee, i).may_be())) {
                self.check_place_shown_by_a_task(c, self.span(e));
            }
        }
        if owned && self.homes.is_some() {
            let given = [(value, closure.ret), (error, Ty::error_set(&closure.fails))].map(|(v, t)| self.mask(v, t));
            self.note_shown_captures(c, given);
        }
        for look in looks {
            let (l, may_stay, waits) = (look.l, look.may_stay, look.waits);
            let homes = self.homes.as_mut().unwrap();
            let gives_back_itself = passed.is_none() && closure.kind != FnKind::Once && (homes.is_captured_from_here(c, l) || homes.whose_captured(c, l).is_some());
            let is_shown = waits && homes.shows(c, l);
            let is_taken = homes.end_look(c, look, runs, gives_back_itself);
            let stays = match passed {
                _ if is_only_run => if is_taken { !runs } else { !may_stay },
                Some(_) => !goes_over && !keeps_alloc && (is_shown || is_taken == waits),
                None => false,
            };
            if stays {
                homes.give_up(closure.body, l);
            }
        }
        for (i, was) in saved.into_iter().rev() {
            self.s.state.set(i, was);
        }
        self.s.state.unmark();
        if log.iter().any(|l| l.2 && !l.3) || owned && closure.captures.iter().any(|q| self.is_stateful(self.b.locals[q.local].ty)) {
            self.stateful.insert(c.0 as usize);
        }
        if self.s.asks_what_closures_show {
            let shown = [(value, closure.ret), (error, Ty::error_set(&closure.fails))].map(|(v, t)| self.mask(v, t));
            let shown = shown.map(|v| self.own_params_in(v, c));
            self.shown_by_closures.resize(self.b.closures.len(), [0; 2]);
            let known = &mut self.shown_by_closures[c.0 as usize];
            *known = [known[0] | shown[0], known[1] | shown[1]];
        }
        if passed.is_none() {
            let [value, error] = [(value, closure.ret), (error, Ty::error_set(&closure.fails))].map(|(v, t)| self.mask(v, t));
            let shown = [value, error].map(|v| self.own_params_in(v, c));
            let known = &mut self.shows[c.0 as usize];
            *known = [known[0] | shown[0], known[1] | shown[1]];
        }
        let produced = self.outside_closure(value, c);
        self.made_by[c.0 as usize] = produced.home;
        if closure.fails.is_empty() && !closure.params.iter().any(|q| q.mode == Mode::Mut) && self.item_of(closure.ret).is_some() {
            let known = self.items_by[c.0 as usize].unwrap_or(Set::EMPTY);
            self.items_by[c.0 as usize] = Some(self.union(known, produced.deep));
        }
        let error = self.outside_closure(error, c);
        let owned_by_error = self.union(produced.owned, error.owned);
        self.owned_by[c.0 as usize] = self.union(self.owned_by[c.0 as usize], owned_by_error);
        for k in 0..self.served.len() {
            let (user, service) = self.served[k];
            if user != c || service == Ty::ERROR {
                continue;
            }
            let is_alloc = matches!(service.kind(), TyKind::Service(d, _) if self.p.lang.items.get(&sym::ALLOC) == Some(&d));
            if is_alloc && closure.kind == FnKind::Owned {
                let region = self.alloc_region();
                captured.owned = self.union(captured.owned, region);
            } else if !(keeps_alloc && is_alloc) {
                let used = self.service_views(service);
                captured.top = self.union(captured.top, used);
            }
        }
        for root in behind {
            let id = self.s.tokens.id(Token::Behind { root, site: self.span(e) });
            let id = self.s.tokens.address(id, Tie::ChangedWhenRun);
            let one = self.s.sets.one(id);
            captured.top = self.union(captured.top, one);
        }
        if owned {
            for (root, path, ..) in log.iter().copied().filter(|x| x.2 && x.3) {
                let one = self.changed_when_it_runs(root, path, false, self.span(e));
                captured.top = self.union(captured.top, one);
            }
            return (self.closure_value(c, captured, produced), error);
        }
        let mut held = captured;
        for (root, path, exclusive, by_pointer) in log {
            let cell = self.s.state.cells[root as usize];
            for r in self.runs.iter_mut().rev() {
                if self.s.state.born[root as usize] > r.born {
                    break;
                }
                if !r.log.contains(&(root, path, exclusive, by_pointer)) {
                    r.log.push((root, path, exclusive, by_pointer));
                }
            }
            if by_pointer {
                if exclusive {
                    let one = self.changed_when_it_runs(root, path, true, self.span(e));
                    held.top = self.union(held.top, one);
                }
                continue;
            }
            let l = LocalId(root);
            if !exclusive && closure.captures.iter().any(|q| q.local == l && q.mode == Mode::Move) && self.is_copy(self.b.locals[l].ty) {
                let pl = self.capture_place(l);
                self.access(&pl, Access::Read, self.span(e));
                let v = self.mask(cell.val, self.b.locals[l].ty);
                held = self.join_captured(held, v, self.b.locals[l].ty);
                continue;
            }
            if !exclusive && self.is_fixed_closure(l) && (!self.shows_its_place(l) || self.b.goes_along(self.def, c)) {
                let pl = self.capture_place(l);
                self.access(&pl, Access::Read, self.span(e));
                held = self.join_captured(held, cell.val, self.b.locals[l].ty);
                continue;
            }
            let mut pl = self.capture_place(l);
            pl.path = path;
            pl.expr = e;
            let lent = self.borrow(&pl, exclusive);
            let inner = cell.val.views(&mut self.s.sets);
            let inner = self.union(inner, lent);
            held = self.join_captured(held, Val { owned: cell.val.owned, top: inner, deep: inner, home: Set::EMPTY, beside: cell.val.beside }, self.b.locals[l].ty);
        }
        (self.closure_value(c, held, produced), error)
    }
    fn is_handed_alloc(&self, c: &Closure) -> bool {
        let alloc = self.p.lang.items.get(&sym::ALLOC).copied();
        c.given.iter().any(|g| matches!(g.0.kind(), TyKind::Service(d, _) if Some(d) == alloc))
    }
    fn is_given(&self, t: u32, c: &Closure) -> bool {
        matches!(self.s.tokens.all[t as usize], Token::Region { handler } if c.given.iter().any(|g| g.1 == handler))
    }
    pub fn without_given(&mut self, v: Val, c: &Closure) -> Val {
        if c.given.is_empty() {
            return v;
        }
        let kept = |s: Set| self.s.sets.get(s).iter().copied().filter(|t| self.is_given(*t, c)).collect::<Vec<_>>();
        let gone = [v.owned, v.top, v.deep, v.home].map(kept).concat();
        let mut keep = |s: Set| self.s.sets.filter(s, |t| !gone.contains(&t));
        Val { owned: keep(v.owned), top: keep(v.top), deep: keep(v.deep), home: keep(v.home), beside: v.beside }
    }
    fn is_fixed_closure(&self, l: LocalId) -> bool {
        let local = &self.b.locals[l];
        let TyKind::Closure(d, i, _) = local.ty.kind() else { return false };
        let is_held = |q: &Capture| q.mode == Mode::Read || q.mode == Mode::Move && self.is_copy(q.ty);
        d == self.def && !local.mutable && local.kind == LocalKind::Var && !self.is_stateful(local.ty) && !self.runs_once(local.ty) && self.b.closures.raw.get(i as usize).is_some_and(|c| c.captures.iter().all(is_held))
    }
    pub(crate) fn shows_its_place(&self, l: LocalId) -> bool {
        matches!(self.b.locals[l].ty.kind(), TyKind::Closure(d, i, _) if d == self.def && !self.shows_what_it_took[i as usize].is_empty())
    }
    fn is_captured_by_value(&self, l: LocalId) -> bool {
        let local = &self.b.locals[l];
        let fixed = !local.mutable && matches!(local.kind, LocalKind::Var | LocalKind::Borrow | LocalKind::Param(Mode::Read | Mode::Move));
        fixed && matches!(local.ty.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char)
    }
    pub fn without_copied_numbers(&mut self, v: Val, e: ExprId) -> Val {
        if e.is_none() || !matches!(self.b.exprs[e].ty.kind(), TyKind::Opaque(..)) {
            return v;
        }
        let inside = self.runs.last().unwrap().born;
        let views = v.views(&mut self.s.sets);
        let tokens = self.s.sets.get(views).to_vec();
        let copied: Vec<u32> = tokens
            .into_iter()
            .filter(|t| match self.s.tokens.all[*t as usize] {
                Token::Loan { root, path, exclusive: false, .. } => path.is_root() && self.is_body_local(root) && self.s.state.born[root as usize] > inside && self.is_captured_by_value(LocalId(root)),
                _ => false,
            })
            .collect();
        if copied.is_empty() {
            return v;
        }
        let mut keep = |s: Set| self.s.sets.filter(s, |t| !copied.contains(&t));
        Val { top: keep(v.top), deep: keep(v.deep), ..v }
    }
    pub fn with_errors(&mut self, v: Val, err: Val) -> Val {
        let views = err.views(&mut self.s.sets);
        self.join(v, Val { owned: err.owned, top: views, deep: views, home: err.home, beside: err.beside })
    }
    fn changed_when_it_runs(&mut self, root: u32, path: Path, exclusive: bool, site: Span) -> Set {
        let within = self.closure_run();
        let id = self.s.tokens.id(Token::Loan { root, path, exclusive, site, within });
        let id = self.s.tokens.address(id, if exclusive { Tie::AddressToChange } else { Tie::ChangedWhenRun });
        self.s.sets.one(id)
    }
    fn closure_value(&mut self, c: ClosureId, held: Val, produced: Val) -> Val {
        let (held_home, held_beside) = (held.home, held.beside);
        let mut brought = self.union(self.held_by[c.0 as usize], held_home);
        let b = self.b;
        for q in b.closures[c].captures.iter().filter(|q| q.mode == Mode::Move && !q.ghost) {
            brought = self.with_what_closures_hold(brought, b.locals[q.local].ty);
        }
        self.held_by[c.0 as usize] = brought;
        let held = held.all(&mut self.s.sets);
        let deep = produced.views(&mut self.s.sets);
        let here = self.alloc_region();
        let home = self.union(produced.home, held_home);
        let home = self.all_it_brought(c).unwrap_or_else(|| self.union(home, here));
        Val { owned: produced.owned, top: self.union(held, deep), deep, home, beside: self.union(held_beside, produced.beside) }
    }
    fn own_params_in(&self, v: Val, c: ClosureId) -> Sources {
        let own = &self.b.closures[c].params;
        let tokens = [v.owned, v.top, v.deep].into_iter().flat_map(|s| self.s.sets.get(s));
        tokens.fold(0, |a, t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, slot } => own.iter().position(|q| q.local == local).filter(|i| *i < flow::MAX_PARAMS).map_or(a, |i| a | source(i, slot as usize)),
            _ => a,
        })
    }
    fn outside_closure(&mut self, v: Val, c: ClosureId) -> Val {
        let own = &self.b.closures[c].params;
        let tokens = &self.s.tokens;
        let sets = &mut self.s.sets;
        let mut keep = |s: Set| sets.filter(s, |t| !matches!(tokens.all[t as usize], Token::Param { local, .. } if own.iter().any(|q| q.local == local)));
        Val { owned: keep(v.owned), top: keep(v.top), deep: keep(v.deep), ..v }
    }
    pub fn is_a_copy_in_a_closure(&self, l: LocalId) -> bool {
        let is_kept = |c: &Closure| c.moves && c.captures.iter().any(|q| !q.ghost && q.local == l);
        self.runs.iter().any(|r| is_kept(&self.b.closures[r.closure])) && self.is_copy(self.b.locals[l].ty)
    }
    pub fn closure_run(&self) -> u32 {
        self.runs.last().map_or(NOWHERE, |r| r.closure.0)
    }
    pub fn kept_by(&self, root: u32, within: u32) -> Option<u32> {
        if within == NOWHERE || !self.is_body_local(root) || !self.is_copy(self.b.locals[LocalId(root)].ty) {
            return None;
        }
        self.keepers.nearest(root, within)
    }
    fn ends_since(&self, root: u32, within: u32, r: usize) -> bool {
        let run = self.runs[r].closure.0;
        self.born_since(root, r) || self.kept_by(root, within).is_some_and(|c| c != run && self.keepers.outwards(c).any(|c| c == run))
    }
    pub fn end_copies_of_closures(&mut self, span: Span) {
        if !self.keepers.has_any() || !self.reach {
            return;
        }
        let run = self.closure_run();
        let ends = |token: &Token| matches!(*token, Token::Loan { root, within, .. } if self.kept_by(root, within).is_some_and(|c| c != run && self.keepers.outwards(c).any(|c| c == run)));
        let ending: Vec<u32> = self.s.tokens.all.iter().enumerate().filter(|x| ends(x.1)).map(|x| x.0 as u32).collect();
        if ending.is_empty() {
            return;
        }
        for i in 0..self.holders.len() {
            let h = self.holders[i];
            let c = self.s.state.cells[h as usize];
            if c.poison != 0 && !self.events[c.poison as usize].in_content {
                continue;
            }
            let hit = |set: Set| self.s.sets.get(set).iter().copied().find(|t| ending.contains(t));
            let memory = hit(c.place).or_else(|| hit(c.val.owned));
            let Some(token) = memory.or_else(|| hit(c.val.top)).or_else(|| hit(c.val.deep)).filter(|_| c.poison == 0 || memory.is_some()) else { continue };
            let poison = self.events.len() as u32;
            self.events.push(Event { death: Death::ScopeEnd, span, token, callee: DefId::NONE, in_content: memory.is_none(), of_a_part: false, by_pointer: false });
            self.s.state.set(h as usize, Cell { poison, ..c });
        }
    }
    pub fn capture_place(&mut self, l: LocalId) -> Place {
        let c = self.s.state.cells[l.0 as usize];
        let reach = match self.b.locals[l].kind {
            LocalKind::Param(Mode::Read) if self.is_a_copy_in_a_closure(l) => Reach::Owned,
            LocalKind::Param(Mode::Read) | LocalKind::Borrow | LocalKind::Result | LocalKind::Quant => Reach::Shared,
            LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow => Reach::Exclusive,
            _ => Reach::Owned,
        };
        Place { root: l.0, path: Path::ROOT, skipped: Some(0), lent: c.place, val: c.val, reach, behind: false, viewed: false, sliced: self.is_sliced(l), lasting: false, expr: ExprId::NONE }
    }

    pub fn first_forbidden(&mut self, set: Set, mask: Sources, in_closure: bool) -> Option<u32> {
        let tokens = self.s.sets.get(set);
        tokens.iter().copied().find(|t| !self.permitted(*t, mask, in_closure))
    }
    fn lies_where_none_is_viewed(&self, t: u32, seen: Option<&Viewed>) -> bool {
        let (Token::Param { local, slot }, Some(seen)) = (self.s.tokens.all[t as usize], seen) else { return false };
        let owner = self.b.locals[local].ty;
        slot as usize == OWNED && seen.never_looks_into(self.p, owner) && !(self.p.is_trusted(self.def) && flow::keeps_own_address(self.p, owner))
    }
    pub fn permitted(&self, t: u32, mask: Sources, in_closure: bool) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Behind { .. } => true,
            Token::Caller { alloc } => in_closure || self.allows_service_memory(mask, alloc),
            Token::Region { handler } => in_closure && (!self.born_in_run(handler.0) || !self.runs.is_empty() && self.allows_given(handler, mask, self.runs.len() - 1)),
            Token::Param { local, slot } => {
                if in_closure {
                    return match self.closure_param(local) {
                        Some((r, i)) if r + 1 == self.runs.len() => mask & source(i, slot as usize) != 0,
                        _ => true,
                    };
                }
                match self.param_index(local) {
                    Some(i) => self.allowed(mask, i, slot as usize),
                    None => false,
                }
            }
            Token::Loan { root, within, .. } => {
                if self.kind_of(root) == Some(LocalKind::MutBorrow) {
                    return true;
                }
                let is_kept = self.kept_by(root, within).is_some();
                if in_closure {
                    let is_shown = |(r, i): (usize, usize)| r + 1 == self.runs.len() && i < flow::MAX_PARAMS && mask & source(i, PLACE) != 0;
                    let is_handed = !is_kept && self.is_body_local(root) && matches!(self.kind_of(root), Some(LocalKind::Param(Mode::Read))) && self.closure_param(LocalId(root)).is_some_and(is_shown);
                    return is_handed || self.is_body_local(root) && !self.ends_since(root, within, self.runs.len() - 1) || !self.is_body_local(root) && !self.temp_in_run(root);
                }
                match self.is_body_local(root).then(|| self.param_index(LocalId(root))).flatten() {
                    Some(i) => !is_kept && matches!(self.kind_of(root), Some(LocalKind::Param(Mode::Mut | Mode::Read))) && self.allowed(mask, i, PLACE),
                    None => false,
                }
            }
        }
    }
    fn allows_given(&self, handler: LocalId, mask: Sources, r: usize) -> bool {
        let is_given = self.b.closures[self.runs[r].closure].given.iter().any(|g| g.1 == handler);
        is_given && mask & if self.is_alloc_handler(handler) { ALLOC } else { SERVICES } != 0
    }
    pub fn born_in_run(&self, root: u32) -> bool {
        !self.runs.is_empty() && self.born_since(root, self.runs.len() - 1)
    }
    fn born_since(&self, root: u32, r: usize) -> bool {
        let born = self.s.state.born.get(root as usize).copied().or_else(|| self.roots_born.get(&root).copied());
        born.is_none_or(|b| b > self.runs[r].born)
    }
    fn temp_in_run(&self, root: u32) -> bool {
        !self.runs.is_empty() && self.temp_since(root, self.runs.len() - 1)
    }
    fn temp_since(&self, root: u32, r: usize) -> bool {
        let from = self.scopes.get(self.runs[r].scope as usize).map_or(self.locals.len(), |s| s.locals as usize);
        self.locals[from..].contains(&root) || self.scratch.contains(&root) || self.runs[r..].iter().any(|r| r.ended.contains(&root))
    }

    fn is_written_in_c(&self) -> bool {
        self.sig.is_some_and(|s| s.c == Some(CFn::Imported))
    }
    pub fn check_sink(&mut self, v: Val, sink: Sink, out: Ty, e: ExprId, failing: bool) {
        if self.is_written_in_c() {
            return;
        }
        let untold = self.flow.is_some_and(|f| !f.tells.result);
        let mut first = None;
        for (slot, set) in [v.owned, v.top, v.deep].into_iter().enumerate() {
            let shown = if sink[slot] & PARAMETRIC != 0 && !self.checks_contract { sink[TOP] } else { 0 };
            let mask = sink[slot] | shown;
            let may_leave = |c: &Self, t: u32| c.permitted(t, mask, false) && !(untold && c.is_tie_of_a_need(t) && c.s.tokens.is_tie_of_run(t));
            if self.s.sets.get(set).iter().all(|t| may_leave(self, *t)) {
                continue;
            }
            let seen = if slot == OWNED { None } else { self.all_it_views(out) };
            let left: Vec<u32> = self.s.sets.get(set).iter().copied().filter(|t| !may_leave(self, *t) && !self.lies_where_none_is_viewed(*t, seen.as_deref())).collect();
            let told_by_no_from = left.iter().copied().find(|t| self.source_bit(*t).is_none()).map(|t| (t, slot));
            if told_by_no_from.is_some() {
                first = told_by_no_from;
                break;
            }
            first = first.or(left.first().map(|t| (*t, slot)));
        }
        if let Some((t, slot)) = first {
            if failing { self.report_error_escape(t, slot, e) } else { self.report_result_escape(t, slot, e) }
        }
    }
    fn is_unlisted(&self, t: u32, sources: u32) -> bool {
        let of_param = |l: LocalId| self.param_index(l).is_some_and(|i| sources.checked_shr(i as u32).is_none_or(|s| s & 1 == 0));
        match self.s.tokens.all[t as usize] {
            Token::Param { local, .. } => of_param(local),
            Token::Loan { root, .. } => self.is_body_local(root) && self.kind_of(root) != Some(LocalKind::MutBorrow) && of_param(LocalId(root)),
            _ => false,
        }
    }
    pub fn unlisted(&self, views: [Set; 2], sources: u32) -> Option<u32> {
        views.into_iter().find_map(|set| self.s.sets.get(set).iter().copied().find(|t| self.is_unlisted(*t, sources)))
    }
    pub fn note_sources(&mut self, into: u32, views: [Set; 2]) {
        for set in views {
            for t in self.s.sets.get(set) {
                if let Some(from) = self.source_bit(*t) {
                    match self.stored.iter_mut().find(|o| o.into == into) {
                        Some(o) => o.from |= from,
                        None => self.stored.push(Origin { into, from }),
                    }
                }
            }
        }
    }
    fn note_owners(&mut self, into: u32, owned: Set) {
        if owned.is_empty() {
            return;
        }
        match self.owners_stored.iter().position(|o| o.0 == into) {
            Some(k) => self.owners_stored[k].1 = self.union(self.owners_stored[k].1, owned),
            None => self.owners_stored.push((into, owned)),
        }
    }
    pub fn owners_that_need(&self, into: u32, sink: Sink) -> u32 {
        let own = into as usize;
        let from_itself = if own < flow::MAX_PARAMS { ((sink[TOP] | sink[DEEP]) & !PARAMETRIC | sink[TOP] & sink[DEEP] & PARAMETRIC) & source(own, DEEP) } else { 0 };
        let owned = self.owners_stored.iter().find(|o| o.0 == into).map_or(Set::EMPTY, |o| o.1);
        let needs = self.s.sets.get(owned).iter().filter(|t| !self.permitted(**t, sink[OWNED] | from_itself, false));
        needs.filter_map(|t| self.source_bit(*t)).fold(0, |all, bit| all | bit)
    }
    pub fn check_error_sources(&mut self, v: Val, e: ExprId) {
        let Some(sources) = self.flow.and_then(|f| f.sources(Origin::ERROR)).filter(|_| !self.is_written_in_c()) else { return };
        self.note_sources(Origin::ERROR, [v.top, v.deep]);
        self.note_owners(Origin::ERROR, v.owned);
        if let Some(t) = self.unlisted([v.top, v.deep], sources) {
            self.report_unlisted(Origin::ERROR, t, self.result_span(e));
        }
    }
    pub fn check_result_sources(&mut self, v: Val, e: ExprId, hidden: Option<Ty>) {
        let Some(sources) = self.flow.and_then(|f| f.sources(Origin::RESULT)).filter(|_| !self.is_written_in_c()) else { return };
        let v = match hidden {
            Some(item) => {
                let t = match self.b.exprs[e].kind {
                    ExprKind::Coerce(Coercion::Reveal, x) => self.ty(x),
                    _ => self.ty(e),
                };
                self.items_of(v, t, item)
            }
            None => v,
        };
        self.note_sources(Origin::RESULT, [v.top, v.deep]);
        self.note_owners(Origin::RESULT, v.owned);
        if let Some(t) = self.unlisted([v.top, v.deep], sources) {
            self.report_unlisted(Origin::RESULT, t, self.result_span(e));
        }
    }
    pub fn at_home_of_params(&mut self, mut v: Val) -> Val {
        for (own, home) in self.runs.last().unwrap().homes_of_params.clone() {
            if self.s.sets.get(v.owned).contains(&own) {
                let others = self.s.sets.filter(v.owned, |t| t != own);
                v.owned = self.union(others, home);
                v.home = self.union(v.home, home);
            }
        }
        v
    }
    pub fn check_closure_exit(&mut self, v: Val, e: ExprId, failing: bool) {
        let r = self.runs.last().unwrap();
        let sink = if failing { r.body.error } else { r.body.result };
        for (slot, set) in [v.owned, v.top, v.deep].into_iter().enumerate() {
            if let Some(t) = self.first_forbidden(set, sink[slot], true) {
                return if failing { self.report_error_escape(t, slot, e) } else { self.report_escape(t, slot, self.result_span(e), "the closure's result") };
            }
        }
        let c = &self.b.closures[self.runs.last().unwrap().closure];
        let grown = if failing { c.fails.iter().any(|t| self.grows(*t, Mode::Read)) } else { self.grows(c.ret, Mode::Read) };
        if grown {
            self.check_made_with_handed(v.home, self.result_span(e));
        }
    }
    fn is_tie_of_a_need(&self, t: u32) -> bool {
        self.s.tokens.is_tie(t) && matches!(self.s.tokens.all[t as usize], Token::Caller { alloc: false })
    }
    fn may_keep(&self, t: u32, mask: Sources, own: usize, checked_at_the_end: bool, of_handler: bool) -> bool {
        if !self.is_tie_of_a_need(t) {
            return self.permitted(t, mask, false);
        }
        if checked_at_the_end && self.s.tokens.is_tie_of_run(t) {
            return self.flow.is_some_and(|f| f.tells.param(own));
        }
        checked_at_the_end && !of_handler || self.permitted(t, mask, false)
    }
    pub fn check_param_store(&mut self, l: LocalId, v: Val, span: Span) {
        self.check_store_in_param(l, v, false, span);
    }
    pub fn is_handed_out_by(&mut self, l: LocalId, t: Ty) -> bool {
        let of = self.b.locals[l].ty;
        content_of(of) != content_of(t) && (self.props(of) & (props::REFS | props::LINKS | props::CHANNELS) == 0 || self.is_callback(of))
    }
    pub fn check_store_behind_param(&mut self, l: LocalId, v: Val, is_handed_out: bool, span: Span) {
        if let Some(i) = self.param_index(l) {
            let v = self.mask_for_param(v, l);
            let all = v.all(&mut self.s.sets);
            if self.s.sets.get(all).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if local == l)) {
                self.shown.own |= 1 << i.min(31);
            }
        }
        self.check_store_in_param(l, v, is_handed_out, span);
    }
    fn check_store_in_param(&mut self, l: LocalId, v: Val, is_handed_out: bool, span: Span) {
        let all = v.all(&mut self.s.sets);
        if !all.is_empty() && !self.filled.contains(&(l, all)) {
            self.filled.push((l, all));
        }
        let v = self.mask_for_param(v, l);
        let (sink, own, run) = match self.param_index(l) {
            Some(i) => match self.flow {
                Some(f) => (f.params.get(i).copied().unwrap_or([!0; 3]), i, None),
                None => return,
            },
            None => match self.closure_param(l) {
                Some((r, i)) => (self.runs[r].body.params.get(i).copied().unwrap_or([!0; 3]), i, Some(r)),
                None => return,
            },
        };
        let in_closure = run.is_some();
        if let Some(r) = run {
            let known = self.runs[r].value;
            self.runs[r].value = self.join_apart(known, v);
        }
        if !in_closure {
            self.note_sources(own as u32, [v.top, v.deep]);
            self.note_grown(own, v);
        }
        let is_mut = self.kind_of(l.0) == Some(LocalKind::Param(Mode::Mut));
        let written = self.flow.and_then(|f| f.sources(own as u32)).or((is_handed_out && is_mut).then_some(0));
        if !in_closure && let Some(sources) = written {
            self.note_owners(own as u32, v.owned);
            if let Some(t) = self.unlisted([v.top, v.deep], sources | 1 << own) {
                return self.report_stored(t, l, DEEP, span);
            }
        }
        let checked_at_the_end = is_mut && !is_handed_out;
        if checked_at_the_end && !in_closure && [v.owned, v.top, v.deep].iter().any(|set| self.s.sets.get(*set).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if local == l))) && self.must_be_mut_to_link(self.b.locals[l].ty) {
            self.mutated.insert(l.0 as usize);
        }
        let of_handler = !in_closure && self.is_handler_self(l);
        let is_strict = !in_closure && self.goes_beyond_its_type(l);
        let sink = if is_strict { sink.map(|s| s & !PARAMETRIC) } else { sink };
        let any = (sink[TOP] | sink[DEEP]) & !PARAMETRIC | sink[TOP] & sink[DEEP] & PARAMETRIC | if own < flow::MAX_PARAMS { source(own, OWNED) } else { 0 };
        let home = if in_closure && self.props(self.b.locals[l].ty) & props::GROWS != 0 { self.alloc_region() } else { Set::EMPTY };
        let lies_at_home = self.s.sets.get(home).iter().copied().find(|t| !matches!(self.s.tokens.all[*t as usize], Token::Region { handler } if run.is_some_and(|r| self.born_since(handler.0, r))));
        let is_told = !in_closure && self.flow.and_then(|f| f.sources(own as u32)).is_some_and(|from| from & Origin::ALLOC == 0);
        let views = if is_told { any & !PARAMETRIC } else { any };
        let is_forbidden = |c: &Self, t: u32, mask: Sources, is_owned: bool| {
            let is_home = lies_at_home.is_some_and(|home| t == home || is_owned && c.lies_with(t, home));
            !is_home && match run {
                None => !c.stays_in_its_type(t, sink[DEEP]) && !c.may_keep(t, mask, own, checked_at_the_end, of_handler),
                Some(r) => !c.was_handed(t, own, mask, r) && (c.is_of_a_closure_inside(t, r) || !c.permitted_outside(t, mask, r) && !c.permitted_in_callback(t, mask, r) && !(checked_at_the_end && c.ends_with_run(t, r))),
            }
        };
        if self.tells_cells && run.is_some_and(|r| self.runs[r].body.sources(own as u32).is_none()) {
            let itself = (OWNED..=PLACE).fold(0, |all, slot| all | source(own.min(flow::MAX_PARAMS - 1), slot));
            self.note_what_is_kept(l, [v.top, v.deep], |c, t| is_forbidden(c, t, views & itself, false));
        }
        for (set, mask, is_owned) in [(v.owned, sink[OWNED] | any & source(own.min(flow::MAX_PARAMS - 1), DEEP), true), (v.top, views, false), (v.deep, views, false)] {
            let mut refused: Vec<u32> = self.s.sets.get(set).iter().copied().filter(|t| is_forbidden(self, *t, mask, is_owned)).collect();
            if !in_closure && !is_owned && !refused.is_empty() {
                let content = match self.b.locals[l].ty.kind() {
                    TyKind::Slice(x) => x,
                    _ => self.b.locals[l].ty,
                };
                let seen = self.all_it_views(content);
                refused.retain(|t| !self.lies_where_none_is_viewed(*t, seen.as_deref()));
            }
            if let Some(t) = refused.iter().find(|t| matches!(self.s.tokens.all[**t as usize], Token::Loan { .. }) && (in_closure || self.ends_here(**t).is_some())).or(refused.first()) {
                return self.report_stored(*t, l, if is_owned { OWNED } else { DEEP }, span);
            }
        }
    }
    fn must_be_mut_to_link(&mut self, t: Ty) -> bool {
        self.props(t) & props::GENERIC != 0 || flow::leads_to_one(self.p, t, &|t| matches!(t.kind(), TyKind::Any(_)))
    }
    fn is_of_a_closure_inside(&self, t: u32, r: usize) -> bool {
        if r + 1 == self.runs.len() {
            return false;
        }
        match self.s.tokens.all[t as usize] {
            Token::Param { local, .. } => self.closure_param(local).is_some_and(|(of, _)| of > r),
            Token::Region { handler } => self.born_since(handler.0, r + 1),
            Token::Loan { root, within, .. } if self.is_body_local(root) => self.ends_since(root, within, r + 1),
            Token::Loan { root, .. } => self.temp_since(root, r + 1),
            Token::Caller { .. } | Token::Behind { .. } => false,
        }
    }
    fn was_handed(&self, t: u32, own: usize, mask: Sources, r: usize) -> bool {
        let begun = &self.runs[r].begun;
        begun.iter().enumerate().any(|(i, v)| [v.owned, v.top, v.deep].into_iter().enumerate().any(|(slot, set)| (i == own || i < flow::MAX_PARAMS && mask & source(i, slot) != 0) && self.s.sets.get(set).contains(&t)))
    }
    fn lies_with(&self, t: u32, home: u32) -> bool {
        let is_home = |l: LocalId| self.s.sets.get(self.s.state.cells[l.0 as usize].val.home) == [home];
        matches!(self.s.tokens.all[t as usize], Token::Param { local, slot } if slot as usize == OWNED && is_home(local))
    }
    fn permitted_outside(&self, t: u32, mask: Sources, r: usize) -> bool {
        if mask & PRODUCED != 0 {
            return self.permitted(t, mask, false);
        }
        matches!(self.s.tokens.all[t as usize], Token::Loan { root, .. } if self.kind_of(root) == Some(LocalKind::MutBorrow) && self.born_since(root, r))
    }
    fn takes_only_its_own_type(&self, bounds: &[Bound], t: Ty) -> bool {
        let gives_and_keeps_nothing = |b: &Bound| {
            dream_sema::resolve::with_supers(self.p, b.ty, b.trait_).into_iter().all(|x| {
                x.args.is_empty() && self.p.is_std(x.def) && self.p.traits.get(&x.def).is_some_and(|of| of.assoc.is_empty() && of.methods.iter().all(|m| self.p.sig(m.1).from.is_empty()))
            })
        };
        !t.any(&mut |x| matches!(x.kind(), TyKind::Assoc { .. } | TyKind::Opaque(..)))
            && !t.any(&mut |x| matches!(x.kind(), TyKind::Param(..)) && bounds.iter().any(|b| b.ty.any(&mut |y| y == x) && (b.ty != x || !gives_and_keeps_nothing(b)) || b.trait_.args.iter().any(|a| a.any(&mut |y| y == x))))
    }
    fn goes_beyond_its_type(&mut self, l: LocalId) -> bool {
        let Some((into, brings_more)) = self.stores_in else { return false };
        let of = self.b.locals[l].ty;
        if self.takes_only_its_own_type(self.p.bounds_of(self.def), of) {
            return false;
        }
        let is_shown = of.any(&mut |x| x == into) || self.types_in(vec![of]).contains(&into);
        brings_more || !is_shown && !self.is_made_of_what_is_open_in(into, of)
    }
    fn is_made_of_what_is_open_in(&mut self, t: Ty, of: Ty) -> bool {
        let mut most = None;
        let is_known = !t.any(&mut |x| match x.kind() {
            TyKind::Param(i, _) => {
                most = most.max(Some(i as usize));
                !of.any(&mut |y| y == x)
            }
            TyKind::Assoc { .. } | TyKind::Opaque(..) => true,
            _ => false,
        });
        is_known && most.is_some_and(|n| self.props(t.subst(&vec![Ty::UNIT; n + 1])) & (props::V0 | props::V1 | props::REFS | props::CHANNELS) == 0)
    }
    fn brings_more_than_its_type(&self, sig: Option<&FnSig>, contract: &Flow, i: usize) -> bool {
        contract.sources(i as u32).is_some() && !sig.is_some_and(|s| s.params.get(i).is_some_and(|q| self.takes_only_its_own_type(&s.generics.bounds, q.ty)))
    }
    fn stays_in_its_type(&self, t: u32, deep: Sources) -> bool {
        let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { return false };
        let Some(i) = self.param_index(local) else { return false };
        slot as usize == DEEP && i < flow::MAX_PARAMS && deep & source(i, DEEP) != 0 && self.flow.is_some_and(|f| f.unnamed >> i & 1 != 0)
    }
    fn permitted_in_callback(&self, t: u32, mask: Sources, r: usize) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Param { local, slot } => match self.closure_param(local) {
                Some((of, i)) if of == r => mask & source(i, slot as usize) != 0,
                _ => mask & PRODUCED != 0,
            },
            Token::Region { handler } => !self.born_since(handler.0, r) && mask & PRODUCED != 0 || self.allows_given(handler, mask, r),
            Token::Caller { .. } => mask & PRODUCED != 0,
            Token::Behind { .. } => true,
            Token::Loan { root, within, .. } => mask & PRODUCED != 0 && if self.is_body_local(root) { !self.ends_since(root, within, r) } else { !self.temp_since(root, r) },
        }
    }
    fn ends_with_run(&self, t: u32, r: usize) -> bool {
        match self.s.tokens.all[t as usize] {
            Token::Loan { root, .. } if !self.is_body_local(root) => self.temp_since(root, r),
            Token::Loan { root, within, .. } => self.ends_since(root, within, r) && (self.kept_by(root, within).is_some() || !matches!(self.kind_of(root), Some(LocalKind::Param(Mode::Read | Mode::Mut) | LocalKind::MutBorrow))),
            Token::Region { handler } => self.born_since(handler.0, r),
            _ => false,
        }
    }
    fn mask_for_param(&mut self, v: Val, l: LocalId) -> Val {
        let k = self.props(self.b.locals[l].ty);
        if k & props::SLOTS == 0 { Val::NONE } else { v }
    }

    pub fn intrinsic(&mut self, e: ExprId, op: Intrinsic, args: List<ExprId>) -> Val {
        use Intrinsic::*;
        let list = &self.b.expr_lists[args];
        let base = self.pending.len();
        match op {
            AddrOf | AddrOfMut => {
                self.addressed = self.addressed_through_a_pointer(list[0]);
                let mut pl = self.place_or_temp(list[0]);
                if op == AddrOfMut {
                    self.require_mutable(&pl, list[0]);
                }
                self.access(&pl, Access::Borrow, self.span(list[0]));
                let only_reads = op == AddrOf && self.is_only_read(&pl);
                if pl.reach == Reach::Shared && pl.lent == Set::EMPTY && pl.root != NOWHERE && is_scalar(content_of(self.ty(list[0]))) {
                    pl.reach = Reach::Owned;
                }
                if matches!(self.ty(e).kind(), TyKind::Ptr(x) if self.p.is_only_known_to_c(x)) {
                    return Val::NONE;
                }
                let v = self.as_view(&pl, self.ty(list[0]), false);
                let names_another = self.b.locals.raw.get(pl.root as usize).is_some_and(|l| l.kind == LocalKind::Borrow);
                let own = if pl.root == NOWHERE || names_another { u32::MAX } else { self.s.tokens.id(self.loan(&pl, false)) };
                let v = if only_reads && own != u32::MAX { let one = self.s.sets.one(own); Val { top: self.union(v.top, one), ..v } } else { v };
                let tokens = &self.s.tokens;
                let named = self.s.sets.filter(v.top, |t| t == own || matches!(tokens.all[t as usize], Token::Loan { exclusive, .. } if exclusive || names_another));
                let others = self.s.sets.filter(v.top, |t| t != own && !matches!(tokens.all[t as usize], Token::Loan { exclusive, .. } if exclusive || names_another));
                let named = self.as_addresses(named, if op == AddrOfMut { Tie::AddressToChange } else if only_reads { Tie::AddressToRead } else { Tie::Address });
                let top = self.union(named, others);
                return Val { owned: pl.val.owned, top, ..v };
            }
            _ => order::turns(self.b, e, &mut |_, _, a| {
                if matches!(op, PtrStore) || !self.is_place(a) { self.operand_value(a) } else {
                    let v = self.read(a);
                    self.hold(v, a);
                }
            }),
        }
        if self.stored_through.0 == e {
            self.stored_through.1 = self.pending.get(base).copied();
        }
        let shows_nothing = self.pending.get(base).is_none_or(|o| o.val.is_none());
        self.mark_pointers(base, self.span(e));
        let first = self.pending.get(base).map_or(Val::NONE, |o| o.val);
        let second = self.pending.get(base + 1).map_or(Val::NONE, |o| o.val);
        let all = self.collect(base);
        let t = self.ty(e);
        let lends = matches!(t.kind(), TyKind::MutRef(_) | TyKind::View(_));
        if self.reach {
            match op {
                PtrStore | PtrSet | VolatileStore | SimdStore => {
                    self.goes_through(first.top, Access::Write, e);
                    let places = self.lent_through(first.top, true);
                    self.store_by_pointer(places, second, self.span(e), &mut vec![]);
                }
                PtrCopy | PtrMove => {
                    self.goes_through(second.top, Access::Read, e);
                    self.goes_through(first.top, Access::Write, e);
                    let places = self.lent_through(first.top, true);
                    self.store_by_pointer(places, Val { top: second.deep, ..second }, self.span(e), &mut vec![]);
                }
                PtrLoad | MutSliceFromRaw if matches!(t.kind(), TyKind::MutRef(_)) => self.goes_through(first.top, Access::Borrow, e),
                PtrLoad | PtrPeek | VolatileLoad | SimdLoad | SliceFromRaw => self.goes_through(first.top, Access::Read, e),
                _ => {}
            }
        }
        if op == RefPlace {
            let first = self.behind_a_cell(first, self.ty(list[0]), content_of(t));
            return self.mask(Val { owned: first.owned, top: first.deep, deep: first.deep, home: Set::EMPTY, beside: first.beside }, content_of(t));
        }
        let v = match op {
            TableBehind => Val::NONE,
            SliceFromRaw | MutSliceFromRaw | PtrPeek | PtrLoad if self.reach && shows_nothing && !flow::is_an_address(self.p, t) && self.props(t) & props::V0 != 0 => {
                let (known, behind) = (self.places_known_here(), self.lent_through(first.top, false));
                Val { top: self.union(known, behind), ..Val::NONE }
            },
            PtrLoad | PtrPeek if lends => {
                let shown = self.lent_through(first.top, matches!(t.kind(), TyKind::MutRef(_)));
                Val { owned: first.owned, top: self.union(first.deep, shown), deep: first.deep, home: Set::EMPTY, beside: first.beside }
            }
            MutSliceFromRaw => {
                let shown = self.lent_through(first.top, true);
                let others = self.s.sets.filter(first.top, |t| !self.s.tokens.is_address(t));
                let top = self.union(others, shown);
                Val { owned: Set::EMPTY, top: self.union(top, first.owned), deep: first.deep, home: Set::EMPTY, beside: first.beside }
            }
            PtrAdd => Val { top: self.past_an_element(all.top), ..all },
            PtrLoad | PtrPeek | AtomicLoad | AtomicPeek | AtomicObserve | AtomicAdd | AtomicSub | AtomicAnd | AtomicOr | AtomicXchg | AtomicCas | AtomicChange | AtomicReplace | VolatileLoad | HeldLoad => Val { owned: first.owned, top: first.deep, deep: first.deep, home: Set::EMPTY, beside: first.beside },
            SlicePtr => Val { top: self.as_addresses(all.top, Tie::Address), ..all },
            SliceFromRaw => {
                let shown = self.lent_through(first.top, false);
                let others = self.s.sets.filter(first.top, |t| !self.s.tokens.is_address(t));
                let top = self.union(shown, others);
                Val { owned: Set::EMPTY, top: self.union(top, first.owned), deep: first.deep, home: Set::EMPTY, beside: first.beside }
            }
            _ => all,
        };
        self.mask(v, t)
    }

    pub fn as_addresses(&mut self, all: Set, how: Tie) -> Set {
        self.each_token(all, |c, t| match c.s.tokens.all[t as usize] {
            Token::Loan { .. } => c.s.tokens.address(t, how),
            _ => t,
        })
    }
    pub fn each_token(&mut self, all: Set, f: impl Fn(&mut Self, u32) -> u32) -> Set {
        let mut out = Set::EMPTY;
        for t in self.s.sets.get(all).to_vec() {
            let t = f(self, t);
            let one = self.s.sets.one(t);
            out = self.union(out, one);
        }
        out
    }
    fn goes_through(&mut self, pointer: Set, how: Access, e: ExprId) {
        let places: Vec<Token> = self.s.sets.get(pointer).iter().filter(|t| self.s.tokens.is_address(**t)).map(|t| self.s.tokens.all[*t as usize]).collect();
        if how != Access::Read {
            self.check_may_change(pointer, e);
        }
        self.changes_places(&places, how, self.span(e));
    }
    fn is_only_read(&self, pl: &Place) -> bool {
        pl.root != NOWHERE && self.is_body_local(pl.root) && !pl.behind && {
            let l = &self.b.locals[LocalId(pl.root)];
            matches!(l.kind, LocalKind::Param(Mode::Read) | LocalKind::Borrow) || matches!(l.kind, LocalKind::Var) && !l.mutable
        }
    }
    pub fn check_may_change(&mut self, pointer: Set, e: ExprId) {
        let tokens = &self.s.tokens;
        let only_read = self.s.sets.get(pointer).iter().find(|t| tokens.kind(**t) == Tie::AddressToRead).map(|t| tokens.all[*t as usize]);
        if let Some(Token::Loan { root, site, .. }) = only_read {
            self.report_changed_by_address(LocalId(root), site, self.span(e));
        }
    }
    pub fn changes_places(&mut self, places: &[Token], how: Access, span: Span) {
        let own: Vec<u32> = places.iter().filter(|t| matches!(t, Token::Loan { exclusive: true, .. })).map(|t| self.s.tokens.id(*t)).collect();
        let before = std::mem::replace(&mut self.ran_through, own);
        self.s.tokens.only_views = true;
        for t in places {
            match *t {
                Token::Loan { root, path, .. } => self.disturb(root, path, how, span),
                Token::Behind { root, .. } if how != Access::Read => self.changed_behind(root, Death::Written, span),
                _ => {}
            }
        }
        self.s.tokens.only_views = false;
        self.ran_through = before;
    }
    fn lent_through(&mut self, pointer: Set, exclusive: bool) -> Set {
        let shown = self.s.sets.filter(pointer, |t| self.s.tokens.is_address(t));
        self.each_token(shown, |c, t| {
            let (root, path, was, site, within) = match c.s.tokens.all[t as usize] {
                Token::Loan { root, path, exclusive, site, within } => (root, path, exclusive, site, within),
                behind @ Token::Behind { .. } => {
                    let id = c.s.tokens.id(behind);
                    return if exclusive { c.s.tokens.through(id) } else { id };
                }
                _ => return t,
            };
            let id = c.s.tokens.id(Token::Loan { root, path, exclusive: was || exclusive, site, within });
            if exclusive { c.s.tokens.through(id) } else { id }
        })
    }
    fn past_an_element(&mut self, pointer: Set) -> Set {
        let pointer = self.s.sets.filter(pointer, |t| !matches!(self.s.tokens.all[t as usize], Token::Behind { .. }));
        self.each_token(pointer, |c, t| {
            let Token::Loan { root, path, exclusive, site, within } = c.s.tokens.all[t as usize] else { return t };
            if !c.s.tokens.is_address(t) {
                return t;
            }
            let how = c.s.tokens.kind(t);
            let wider = c.s.tokens.id(Token::Loan { root, path: path.past_the_element(), exclusive, site, within });
            c.s.tokens.address(wider, how)
        })
    }

    pub fn require_mutable(&mut self, pl: &Place, e: ExprId) {
        if pl.lasting && self.reach {
            return self.report_lasting_lent(self.place_text(pl), self.span(e));
        }
        if !self.reach || pl.root == NOWHERE && pl.reach == Reach::Exclusive {
            return;
        }
        if pl.root == NOWHERE {
            return self.report_immutable(pl, e);
        }
        if !self.is_body_local(pl.root) {
            return;
        }
        let l = &self.b.locals[LocalId(pl.root)];
        let through = pl.lent != Set::EMPTY && pl.reach == Reach::Exclusive;
        let ok = match l.kind {
            LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow => true,
            LocalKind::Var | LocalKind::Param(Mode::Move) => l.mutable || through,
            _ => through,
        };
        if ok && pl.reach != Reach::Shared {
            self.mutated.insert(pl.root as usize);
        } else {
            self.report_immutable(pl, e);
        }
    }
    pub fn require_assignable(&mut self, pl: &Place, e: ExprId) {
        if pl.path.is_root() && pl.root != NOWHERE && self.is_body_local(pl.root) {
            let c = self.s.state.cells[pl.root as usize];
            let first = self.s.sets.get(c.gone).iter().any(|g| self.s.tokens.gone[*g as usize].unset);
            let definitely = !self.s.sets.get(c.done).is_empty();
            if first && definitely && matches!(self.b.locals[LocalId(pl.root)].kind, LocalKind::Var) {
                return;
            }
        }
        self.require_mutable(pl, e);
    }
}

#[derive(Clone, Copy)]
pub struct Entered {
    pub service: Ty,
    pub at: u32,
}

#[derive(Clone, Copy)]
struct Site {
    first: usize,
    has_callee: bool,
    wraps: u32,
    reads: u32,
    alloc: Set,
    services: Set,
    ties: Set,
    runs: Set,
    exclusive: bool,
    texts: bool,
}

fn shows_only_what_it_holds(t: Ty) -> bool {
    !t.any(&mut |x| matches!(x.kind(), TyKind::View(_) | TyKind::MutRef(_) | TyKind::Slice(_) | TyKind::Ptr(_) | TyKind::Fn(_) | TyKind::Any(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Param(..) | TyKind::Assoc { .. }))
}

#[derive(Clone, Copy)]
enum Expected<'a> {
    Callback(&'static FnTy),
    Declared(&'a [Param], Tys),
}
impl Expected<'_> {
    fn get(self, i: usize) -> Ty {
        match self {
            Expected::Callback(ft) => ft.params.get(i).map_or(Ty::ERROR, |q| q.1),
            Expected::Declared(params, targs) => params.get(i).map_or(Ty::ERROR, |q| q.ty.subst(targs)),
        }
    }
}

pub fn is_iterator(p: &Program, g: &Generics, t: Ty) -> bool {
    let iter = p.lang.items.get(&sym::ITER).copied();
    let written = match t.kind() {
        TyKind::Param(i, _) => matches!(g.params.get(i as usize).map(|q| q.kind), Some(GenericKind::Implicit(b)) if matches!(b.kind(), TyKind::Adt(d, _) if Some(d) == iter)),
        TyKind::Assoc { .. } => dream_sema::resolve::promised(p, t).any(|b| Some(b.def) == iter),
        _ => return false,
    };
    written || iter.is_some() && g.bounds.iter().any(|b| b.ty == t && Some(b.trait_.def) == iter)
}
fn may_make(s: &FnSig) -> bool {
    !s.needs.is_empty() || s.params.iter().any(|q| flow::callback_type(q.ty, &s.generics).is_some())
}
