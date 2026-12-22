use crate::call::Entered;
use crate::check::{Checker, Run};
use crate::props;
use dream_base::{FxHashMap, Span, Symbol, sym};
use dream_sema::resolve;
use dream_thir::*;

#[derive(Default)]
struct Facts {
    reaches: Vec<DefId>,
    changes: bool,
    entered: Vec<Symbol>,
}

#[derive(Default)]
pub struct Handlers {
    of: FxHashMap<DefId, Facts>,
}

fn service_of(t: Ty) -> Option<DefId> {
    if let TyKind::Service(d, _) = t.kind() { Some(d) } else { None }
}

impl Handlers {
    pub fn new(p: &Program) -> Handlers {
        let mut h = Handlers::default();
        for (_, i) in p.impls.iter() {
            let ImplOf::Service(s, _) = i.of else { continue };
            let facts = h.of.entry(s).or_default();
            for (name, m) in &i.methods {
                let Some(sig) = p.fns.get(m) else { continue };
                facts.changes |= sig.has_self && sig.params[0].mode == Mode::Mut;
                if sig.has_self {
                    facts.entered.push(*name);
                }
                for d in sig.needs.iter().filter_map(|n| service_of(*n)) {
                    if d != s && !facts.reaches.contains(&d) {
                        facts.reaches.push(d);
                    }
                }
            }
        }
        h
    }
    fn reaches(&self, from: DefId, to: DefId) -> bool {
        let mut work = vec![from];
        let mut next = 0;
        while next < work.len() {
            for d in self.of.get(&work[next]).map_or(&[][..], |f| &f.reaches) {
                if *d == to {
                    return true;
                }
                if !work.contains(d) {
                    work.push(*d);
                }
            }
            next += 1;
        }
        false
    }
    fn changes(&self, s: DefId) -> bool {
        self.of.get(&s).is_some_and(|f| f.changes)
    }
}

impl Checker<'_> {
    pub fn provided_at(&self, service: Ty) -> u32 {
        self.provides.iter().rposition(|x| x.0 == service).map_or(0, |i| i as u32 + 1)
    }
    pub fn entered_by(&self, callee: Callee) -> Option<Entered> {
        let Callee::Service { service, method, .. } = callee else { return None };
        let s = service_of(service)?;
        let h = self.flows.handlers(self.p);
        let facts = h.of.get(&s)?;
        (facts.changes && facts.entered.contains(&self.p.defs[method].name)).then(|| Entered { service, at: self.provided_at(service) })
    }
    fn enters_again(&self, used: Ty, at: u32, running: Entered) -> bool {
        if used == running.service {
            return at == running.at;
        }
        let (Some(t), Some(s)) = (service_of(used), service_of(running.service)) else { return false };
        (at > running.at || at == 0 && running.at == 0) && self.flows.handlers(self.p).reaches(t, s)
    }
    pub fn use_service(&mut self, service: Ty, span: Span) {
        let at = self.provided_at(service);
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
        if callbacks == Callbacks::Parallel {
            if !self.serves_threads(service, at as usize) {
                self.report_shared_service(service, span);
            }
        } else if callbacks == Callbacks::Overlapping && self.pauses_midway(service) {
            self.report_paused_service(service, span);
        }
    }
    fn serves_threads(&mut self, service: Ty, provided: usize) -> bool {
        let p = self.p;
        let Some(s) = service_of(service) else { return false };
        let (handler, ty) = if provided > 0 {
            let ty = self.b.locals[self.provides[provided - 1].1].ty;
            (resolve::find_handler(p, service, ty).map(|x| x.0), ty)
        } else if p.main == Some(self.def) {
            let root = p.services[&s].root_handler;
            (root, root.map_or(Ty::ERROR, |i| p.impls[&i].ty))
        } else {
            return false;
        };
        let Some(handler) = handler else { return false };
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
    fn pauses_midway(&self, service: Ty) -> bool {
        let h = self.flows.handlers(self.p);
        let io = self.p.defs.iter_enumerated().find(|(_, d)| d.kind == DefKind::Service && d.name == sym::IO).map(|x| x.0);
        let (Some(s), Some(io)) = (service_of(service), io) else { return false };
        s != io && h.changes(s) && h.reaches(s, io)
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
    pub fn captured_services(&self, service: Ty, handler: Ty) -> Vec<Ty> {
        let TyKind::Service(s, sargs) = service.kind() else { return vec![] };
        let Some((im, args)) = resolve::find_handler(self.p, service, handler) else { return vec![] };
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
        if let Some(tr) = self.p.lang.get("Release")
            && let Some((im, args)) = resolve::find_impl(self.p, tr, handler, &[])
        {
            self.p.impls[&im].methods.values().filter_map(|m| self.p.fns.get(m)).for_each(|sig| add(sig, args, &[]));
        }
        out
    }
}
