use crate::call::Entered;
use crate::check::{Checker, Run};
use crate::flow;
use crate::props;
use dream_base::{BitSet, Diag, FxHashMap, Span, Symbol, sym};
use dream_sema::resolve;
use dream_thir::reads::{Read, note};
use dream_thir::*;

#[derive(Default)]
struct Facts {
    reaches: Vec<DefId>,
    changes: bool,
    changing: Vec<Changing>,
    entered: Vec<Symbol>,
    acts: bool,
}

struct Changing {
    needed: Vec<DefId>,
    left_open: bool,
}

#[derive(Default)]
pub struct Handlers {
    worlds: Vec<World>,
    of_std: World,
    of_member: Vec<Vec<usize>>,
}
type World = FxHashMap<DefId, Facts>;

fn service_of(t: Ty) -> Option<DefId> {
    if let TyKind::Service(d, _) = t.kind() { Some(d) } else { None }
}

fn changes_self(sig: &FnSig) -> bool {
    sig.has_self && sig.params[0].mode == Mode::Mut
}

fn is_left_open(sig: &FnSig) -> bool {
    let lazy = |t: Ty| matches!(t.kind(), TyKind::Opaque(..));
    sig.has_self && (sig.generator.is_some() || sig.ret.any(&mut |t| lazy(t)) || sig.params.iter().any(|q| flow::callback_type(q.ty, &sig.generics).is_some()))
}

impl Handlers {
    pub fn new(p: &Program) -> Handlers {
        let all: Vec<DefId> = p.impls_of_service.values().flatten().copied().collect();
        let of_std = Handlers::of(p, all.iter().copied().filter(|i| p.is_std(*i)));
        if p.homes.is_empty() {
            return Handlers { worlds: vec![Handlers::of(p, all.into_iter())], of_std, of_member: vec![] };
        }
        let mut serving = BitSet::default();
        all.iter().filter_map(|i| p.home_of(*i)).for_each(|m| _ = serving.insert(m as usize));
        let mut seen: Vec<Vec<usize>> = vec![];
        let mut out = Handlers { worlds: vec![], of_std, of_member: vec![vec![]; p.worlds.members()] };
        for w in &p.worlds.all {
            let own: Vec<usize> = w.iter().filter(|m| serving.contains(*m)).collect();
            let n = seen.iter().position(|s| *s == own).unwrap_or_else(|| {
                out.worlds.push(Handlers::of(p, all.iter().copied().filter(|i| p.home_of(*i).is_none_or(|m| own.contains(&(m as usize))))));
                seen.push(own);
                seen.len() - 1
            });
            for m in w.iter().filter(|m| !out.of_member[*m].contains(&n)).collect::<Vec<_>>() {
                out.of_member[m].push(n);
            }
        }
        out
    }
    fn met_by(&self, p: &Program, asker: DefId) -> Vec<&World> {
        match p.home_of(asker) {
            _ if p.is_std(asker) => vec![&self.of_std],
            Some(m) => self.of_member[m as usize].iter().map(|n| &self.worlds[*n]).collect(),
            None => self.worlds.iter().collect(),
        }
    }
    fn of(p: &Program, all: impl Iterator<Item = DefId>) -> World {
        let mut h = World::default();
        for i in all.map(|i| &p.impls[&i]) {
            let ImplOf::Service(s, _) = i.of else { continue };
            let facts = h.entry(s).or_default();
            let holds_code = crate::acts::acts(p, &i.generics, i.ty);
            facts.acts |= holds_code;
            let mut changes = false;
            let mut needed = vec![];
            let mut left_open = false;
            for (name, m) in &i.methods {
                let Some(sig) = p.fns.get(m) else { continue };
                changes |= changes_self(sig);
                left_open |= is_left_open(sig);
                needed.extend(sig.needs.iter().filter_map(|n| service_of(*n)));
                if sig.has_self {
                    facts.entered.push(*name);
                }
                for d in sig.needs.iter().filter_map(|n| service_of(*n)) {
                    if d != s && !facts.reaches.contains(&d) {
                        facts.reaches.push(d);
                    }
                }
            }
            facts.changes |= changes;
            if changes {
                facts.changing.push(Changing { needed, left_open: left_open || holds_code });
            }
        }
        h
    }
}

fn behind(h: &World, from: DefId) -> Vec<DefId> {
    let mut work = vec![from];
    let mut next = 0;
    while next < work.len() {
        note(Read::around(work[next]));
        for d in h.get(&work[next]).map_or(&[][..], |f| &f.reaches) {
            if !work.contains(d) {
                work.push(*d);
            }
        }
        next += 1;
    }
    work
}
fn reaches(h: &World, from: DefId, to: DefId) -> bool {
    from != to && behind(h, from).iter().any(|d| *d == to || h.get(d).is_some_and(|f| f.acts))
}
fn may_pause(h: &World, p: &Program, used: DefId) -> bool {
    behind(h, used).into_iter().any(|d| p.is_std(d) && matches!(p.defs[d].name, sym::IO | sym::FS | sym::INPUT | sym::PROC | sym::SIGNALS) || h.get(&d).is_some_and(|f| f.acts))
}
fn may_pause_midway(h: &World, p: &Program, used: DefId) -> bool {
    behind(h, used).into_iter().filter_map(|d| h.get(&d)).flat_map(|f| &f.changing).any(|c| c.left_open || c.needed.iter().any(|n| may_pause(h, p, *n)))
}

impl Checker<'_> {
    fn worlds_met(&self) -> Vec<&World> {
        self.flows.handlers(self.p).met_by(self.p, self.def)
    }
    pub fn provided_at(&self, service: Ty) -> u32 {
        self.provides.iter().rposition(|x| x.0 == service).map_or(0, |i| i as u32 + 1)
    }
    pub fn changes_between_items(&self, handler: &Impl) -> bool {
        if let ImplOf::Service(s, _) = handler.of {
            note(Read::around(s));
        }
        handler.methods.values().filter_map(|m| self.p.fns.get(m)).any(changes_self)
    }
    pub fn entered_by(&self, callee: Callee) -> Option<Entered> {
        let Callee::Service { service, method, .. } = callee else { return None };
        let s = service_of(service)?;
        note(Read::around(s));
        let name = self.p.defs[method].name;
        let mut met = self.worlds_met().into_iter().filter_map(|h| h.get(&s));
        met.any(|f| f.changes && f.entered.contains(&name)).then(|| Entered { service, at: self.provided_at(service) })
    }
    fn enters_again(&self, used: Ty, at: u32, running: Entered) -> bool {
        if used == running.service {
            return at == running.at;
        }
        let (Some(t), Some(s)) = (service_of(used), service_of(running.service)) else { return false };
        (at > running.at || at == 0 && running.at == 0) && self.worlds_met().into_iter().any(|h| reaches(h, t, s))
    }
    pub fn use_service(&mut self, service: Ty, span: Span) {
        self.use_service_at(service, self.provided_at(service), span);
    }
    pub fn use_unknown(&mut self, e: ExprId) {
        for k in (0..self.runs.len()).rev() {
            let Run { closure, callbacks, entered, .. } = self.runs[k];
            if !self.served.contains(&(closure, Ty::ERROR)) {
                self.served.push((closure, Ty::ERROR));
            }
            if let Some(running) = entered.filter(|r| r.at == 0) {
                return self.report_callback_reentry(e, running.service);
            }
            if callbacks.meets_others() && !callbacks.crosses()
                && let Some(service) = self.any_pausing_midway()
            {
                return self.report_paused_service(service, self.span(e));
            }
        }
    }
    fn any_pausing_midway(&self) -> Option<Ty> {
        let mut all: Vec<DefId> = self.worlds_met().into_iter().flat_map(|h| h.keys().filter(|s| !self.p.is_std(**s) && may_pause_midway(h, self.p, **s))).copied().collect();
        all.sort_unstable();
        all.first().map(|s| Ty::new(TyKind::Service(*s, &[])))
    }
    pub fn use_service_at(&mut self, service: Ty, at: u32, span: Span) {
        for k in (0..self.runs.len()).rev() {
            if at > self.runs[k].provides {
                break;
            }
            let Run { closure, callbacks, entered, .. } = self.runs[k];
            if !self.served.contains(&(closure, service)) {
                self.served.push((closure, service));
                self.check_shared_service(service, at, callbacks, entered, span);
            }
        }
    }
    pub fn check_shared_service(&mut self, service: Ty, at: u32, callbacks: Callbacks, entered: Option<Entered>, span: Span) {
        if let Some(running) = entered.filter(|r| self.enters_again(service, at, *r)) {
            self.report_reentry(service, running.service, span);
        }
        if callbacks.crosses() {
            if !self.serves_threads(service, at as usize) {
                self.report_shared_service(service, at as usize, DefId::NONE, callbacks, span);
            }
        } else if callbacks.meets_others() && self.pauses_midway(service, at as usize) {
            self.report_paused_service(service, span);
        }
    }
    pub fn check_shared_need(&mut self, callee: DefId, service: Ty, span: Span) {
        let at = self.provided_at(service) as usize;
        if !self.serves_threads(service, at) {
            self.report_shared_service(service, at, callee, Callbacks::PARALLEL, span);
        }
    }
    pub fn check_shared_roots(&mut self) {
        let (Some(sig), true) = (self.sig, self.p.is_main(self.def)) else { return };
        for s in &sig.shared {
            if Some(*s) != self.alloc_service() && !self.system_serves_threads(*s) {
                let (s, span) = (self.p.ty_str(*s), self.p.defs[self.def].span);
                self.report(Diag::error("E0514", span, format!("the system's `{s}` serves one thread")).note(format!("take it as `needs {s}` and use it outside of the parallel parts")));
            }
        }
    }
    fn alloc_service(&self) -> Option<Ty> {
        self.p.lang.items.get(&sym::ALLOC).map(|d| Ty::new(TyKind::Service(*d, &[])))
    }
    fn system_serves_threads(&mut self, service: Ty) -> bool {
        let Some(root) = service_of(service).and_then(|s| self.p.services[&s].root_handler) else { return false };
        let ty = self.p.impls[&root].ty;
        self.handler_serves_threads(service, 0, Some(root), ty)
    }
    fn serves_threads(&mut self, service: Ty, provided: usize) -> bool {
        if provided > 0 {
            let ty = self.b.locals[self.provides[provided - 1].1].ty;
            let handler = self.handler_of(service, ty).map(|x| x.0);
            return self.handler_serves_threads(service, provided, handler, ty);
        }
        self.sig.is_some_and(|s| s.shared.contains(&service)) || self.p.is_main(self.def) && self.system_serves_threads(service)
    }
    fn handler_serves_threads(&mut self, service: Ty, provided: usize, handler: Option<DefId>, ty: Ty) -> bool {
        let p = self.p;
        let (Some(s), Some(handler)) = (service_of(service), handler) else { return false };
        note(Read::around(s));
        if self.props(ty) & (props::EXCLUSIVE | props::CONFINED | props::GENERIC) != 0 {
            return false;
        }
        for (name, m) in &p.impls[&handler].methods {
            let sig = &p.fns[m];
            if sig.has_self && sig.params[0].mode == Mode::Mut {
                return false;
            }
            let declared = p.services[&s].methods.iter().find(|x| x.0 == *name).map_or(&[][..], |x| &p.fns[&x.1].needs);
            for n in sig.needs.iter().filter(|n| !declared.contains(n)) {
                let captured = self.provides[..provided.saturating_sub(1)].iter().rposition(|x| x.0 == *n).map_or(0, |i| i + 1);
                if !self.serves_threads(*n, captured) {
                    return false;
                }
            }
        }
        true
    }
    fn pauses_midway(&self, service: Ty, provided: usize) -> bool {
        let p = self.p;
        let Some(s) = service_of(service) else { return false };
        note(Read::around(s));
        let known = provided.checked_sub(1).and_then(|i| {
            let (im, _) = self.handler_of(service, self.b.locals[self.provides[i].1].ty)?;
            Some((i, im))
        });
        let Some((place, handler)) = known else { return self.worlds_met().into_iter().any(|h| may_pause_midway(h, p, s)) };
        let sigs = || p.impls[&handler].methods.iter().filter_map(|(name, m)| Some((name, p.fns.get(m)?)));
        let changes = sigs().any(|(_, sig)| changes_self(sig));
        changes && sigs().any(|(_, sig)| is_left_open(sig)) || sigs().any(|(name, sig)| {
            let declared = p.services[&s].methods.iter().find(|x| x.0 == *name).map_or(&[][..], |x| &p.fns[&x.1].needs);
            sig.needs.iter().any(|n| {
                let captured = || self.provides[..place].iter().rposition(|x| x.0 == *n).map_or(0, |i| i + 1);
                changes && service_of(*n).is_some_and(|d| self.worlds_met().into_iter().any(|h| may_pause(h, p, d))) || !declared.contains(n) && self.pauses_midway(*n, captured())
            })
        })
    }
    pub fn check_declared_needs(&mut self, callee: Callee, sig: &FnSig, targs: Tys, span: Span) {
        let Some(running) = self.entered_by(callee) else { return };
        for n in &sig.needs {
            let n = n.subst(targs);
            if self.enters_again(n, self.provided_at(n), running) {
                self.report_reentry(n, running.service, span);
            }
        }
    }
    pub fn impl_of(&self, trait_: DefId, t: Ty, args: Tys) -> Option<(DefId, Tys)> {
        resolve::find_impl_in(self.p, self.sig.map_or(&[], |s| &s.generics.bounds), trait_, t, args, 0)
    }
    pub fn handler_of(&self, service: Ty, handler: Ty) -> Option<(DefId, Tys)> {
        resolve::find_handler(self.p, self.sig.map_or(&[], |s| &s.generics.bounds), service, handler)
    }
    pub fn check_captured_shared(&mut self, service: Ty, handler: Ty, span: Span) {
        let p = self.p;
        let Some((im, args)) = self.handler_of(service, handler) else { return };
        let captured = self.captured_services(service, handler);
        for m in p.impls[&im].methods.values() {
            for s in p.fns.get(m).map_or(&[][..], |sig| &sig.shared).iter().map(|s| s.subst(args)).filter(|s| captured.contains(s)) {
                self.check_shared_need(*m, s, span);
            }
        }
    }
    pub fn captured_services(&self, service: Ty, handler: Ty) -> Vec<Ty> {
        let TyKind::Service(s, sargs) = service.kind() else { return vec![] };
        note(Read::around(s));
        let Some((im, args)) = self.handler_of(service, handler) else { return vec![] };
        let mut out: Vec<Ty> = vec![];
        let mut add = |sig: &FnSig, args: Tys, declared: &[Ty]| {
            for n in &sig.needs {
                let n = n.subst(args);
                if !declared.contains(&n) && !out.contains(&n) {
                    out.push(n);
                }
            }
        };
        for (name, declared) in &self.p.services[&s].methods {
            let Some(sig) = self.p.impls[&im].methods.get(name).and_then(|m| self.p.fns.get(m)) else { continue };
            let by_caller: Vec<Ty> = self.p.fns[declared].needs.iter().map(|n| n.subst(sargs)).collect();
            add(sig, args, &by_caller);
        }
        let releases = self.p.lang.get("Release");
        releases.into_iter().for_each(|tr| note(Read::around(tr)));
        if let Some(tr) = releases
            && let Some((im, args)) = self.impl_of(tr, handler, &[])
        {
            self.p.impls[&im].methods.values().filter_map(|m| self.p.fns.get(m)).for_each(|sig| add(sig, args, &[]));
        }
        out
    }
}
