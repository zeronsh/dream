use crate::check::Checker;
use crate::shown::without_open_answers;
use crate::state::Cell;
use dream_base::{Span, Symbol, sym};
use dream_sema::resolve::{find_impl, normalize, normalize_in, promised, resolve_method, with_supers};
use dream_thir::reads::tracked;
use dream_thir::*;
use std::cell::RefCell;

pub type Key = (DefId, Tys, u64, DefId);
pub type Found = Option<Option<Span>>;

pub struct Instance {
    pub sig: FnSig,
    pub running: u64,
    pub owner: DefId,
}

thread_local! {
    static OPEN: RefCell<(Vec<Key>, bool)> = const { RefCell::new((vec![], false)) };
}

const MOST_OPEN: usize = 48;
const MOST_TYPES: usize = 200;

struct Starts<'p> {
    p: &'p Program,
    seen: Vec<Ty>,
    out: Vec<Ty>,
}

impl Starts<'_> {
    fn add(&mut self, t: Ty) {
        if !self.out.contains(&t) {
            self.out.push(t);
        }
    }
    fn of_type(&mut self, t: Ty) {
        if !t.has(flags::PARAM) || self.seen.contains(&t) {
            return;
        }
        if self.seen.len() > MOST_TYPES {
            return self.add(t);
        }
        self.seen.push(t);
        match t.kind() {
            TyKind::Fn(ft) => {
                for (mode, q) in ft.params {
                    if *mode == Mode::Mut {
                        self.add(*q);
                    }
                    self.of_type(*q);
                }
                self.of_type(ft.ret);
                ft.needs.iter().chain(ft.fails).for_each(|x| self.of_type(*x));
            }
            TyKind::Any(parts) => dream_sema::any::meets(self.p, parts).for_each(|(tr, _)| self.of_trait(Ty::UNIT, tr)),
            TyKind::Service(d, args) => {
                if let Some(sv) = self.p.services.get(&d) {
                    sv.methods.iter().for_each(|m| self.of_method(m.1, args));
                }
            }
            TyKind::Adt(d, args) => {
                args.iter().for_each(|x| self.of_type(*x));
                if let Some(a) = self.p.adts.get(&d) {
                    a.variants.iter().flat_map(|v| &v.fields).for_each(|f| self.of_type(f.ty.subst(args)));
                }
            }
            TyKind::Assoc { .. } => {
                let promised: Vec<TraitRef> = promised(self.p, t).collect();
                promised.into_iter().for_each(|b| self.of_trait(t, b));
            }
            TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) | TyKind::Array(x, _) | TyKind::Simd(x, _) => self.of_type(x),
            TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().for_each(|x| self.of_type(*x)),
            _ => {}
        }
    }
    fn of_method(&mut self, method: DefId, given: &[Ty]) {
        let Some(sig) = self.p.fns.get(&method) else { return };
        let mut args = given.to_vec();
        args.resize(sig.generics.params.len().max(given.len()), Ty::UNIT);
        for q in &sig.params {
            let t = q.ty.subst(&args);
            if q.mode == Mode::Mut {
                self.add(t);
            }
            self.of_type(t);
        }
        self.of_type(sig.ret.subst(&args));
        sig.needs.iter().for_each(|s| self.of_type(s.subst(&args)));
    }
    fn of_trait(&mut self, t: Ty, of: TraitRef) {
        of.args.iter().for_each(|x| self.of_type(*x));
        if self.p.lang.items.get(&sym::ITER) == Some(&of.def) {
            return;
        }
        for tr in with_supers(self.p, t, of) {
            let Some(trait_) = self.p.traits.get(&tr.def) else { continue };
            let args: Vec<Ty> = std::iter::once(t).chain(tr.args.iter().copied()).collect();
            trait_.methods.iter().for_each(|m| self.of_method(m.1, &args));
        }
    }
    fn of_sig(&mut self, sig: &FnSig) {
        for g in &sig.generics.params {
            if let GenericKind::Implicit(b) = g.kind {
                self.of_type(b);
            }
        }
        sig.params.iter().for_each(|q| self.of_type(q.ty));
        sig.needs.iter().for_each(|s| self.of_type(*s));
    }
}

impl<'a> Checker<'a> {
    fn is_loose(&mut self, t: Ty) -> bool {
        let t = if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        self.holds_iterator(t) && !self.can_move_running(t)
    }
    fn open_in(&mut self, g: &Generics, args: Tys, found: Vec<Ty>, unless_iterator: bool) -> Option<Ty> {
        let mut open = vec![];
        for t in found {
            t.any(&mut |x| {
                if matches!(x.kind(), TyKind::Assoc { .. }) || matches!(x.kind(), TyKind::Param(i, _) if (i as usize) < args.len()) {
                    open.push(x);
                }
                false
            });
        }
        open.into_iter().filter(|x| !(unless_iterator && self.is_iterator(g, *x))).map(|x| normalize(self.p, x.subst(args))).collect::<Vec<_>>().into_iter().find(|t| self.is_loose(*t))
    }
    fn starts_unseen(&mut self, sig: &FnSig, args: Tys) -> Option<Ty> {
        let mut starts = Starts { p: self.p, seen: vec![], out: vec![] };
        starts.of_sig(sig);
        sig.generics.bounds.iter().for_each(|b| starts.of_trait(b.ty, b.trait_));
        self.open_in(&sig.generics, args, starts.out, true)
    }
    fn resolved(&self, callee: Callee) -> Option<(DefId, Tys)> {
        match callee {
            Callee::Fn { def, args } if !self.p.traits.contains_key(&self.p.defs[def].parent) => Some((def, args)),
            Callee::Fn { def: method, args } | Callee::Trait { method, args, .. } => resolve_method(self.p, method, args),
            _ => None,
        }
    }
    pub fn never_starts(&mut self, callee: Callee) -> bool {
        let Some((def, args)) = self.resolved(callee) else { return false };
        let sig = self.p.sig(def);
        let g = &sig.generics;
        if self.p.traits.contains_key(&self.p.defs[def].parent) || sig.generator.is_some() || sig.ret.any(&mut |t| matches!(t.kind(), TyKind::MutRef(_))) || !args.iter().any(|t| self.is_loose(*t)) {
            return false;
        }
        let iter = self.p.lang.items.get(&sym::ITER).copied();
        let changes = |m: DefId| self.p.fns.get(&m).is_none_or(|f| f.params.iter().any(|q| q.mode == Mode::Mut && q.ty.any(&mut |t| matches!(t.kind(), TyKind::Param(0, _)))));
        let has_a_way = |t: DefId| self.p.traits.get(&t).is_none_or(|x| x.methods.iter().any(|m| !self.p.is_std(t) || changes(m.1)));
        let can_do = |t: DefId| Some(t) == iter || with_supers(self.p, Ty::UNIT, TraitRef { def: t, args: &[] }).iter().any(|t| has_a_way(t.def));
        let bound: Vec<Ty> = g.bounds.iter().filter(|b| can_do(b.trait_.def)).flat_map(|b| b.trait_.args.iter().copied().chain([b.ty])).chain(sig.needs.iter().copied()).collect();
        let iterators: Vec<Ty> = g.params.iter().enumerate().map(|(i, q)| Ty::param(i as u32, q.name)).filter(|t| self.is_iterator(g, *t)).collect();
        let mut starts = Starts { p: self.p, seen: vec![], out: vec![] };
        starts.of_sig(sig);
        self.open_in(g, args, [starts.out, bound, iterators].concat(), false).is_none()
    }

    fn moves_in(&mut self, def: DefId, args: Tys, running: u64, (generics, owner): (&Generics, DefId)) -> Found {
        let (p, flows) = (self.p, self.flows);
        let sig = p.sig(def);
        if matches!(sig.flavor, FnFlavor::Comptime | FnFlavor::Ghost | FnFlavor::Macro) || !args.iter().any(|t| self.is_loose(*t)) {
            return None;
        }
        let body = flows.bodies.body(def);
        if body.is_none() && p.left_out.contains(&def) {
            return None;
        }
        let Some(body) = body.filter(|b| self.shows_moves(def, b)) else { return self.starts_unseen(sig, args).map(|_| None) };
        let is_closed = !args.iter().any(|t| t.has(flags::PARAM));
        let none = Generics::default();
        let (generics, owner) = if is_closed { (&none, DefId::NONE) } else { (generics, owner) };
        let running = running & (1u64 << sig.params.len().min(63)) - 1;
        let key = (def, args, running, owner);
        if let Some(known) = flows.instance(&key) {
            return known;
        }
        let (is_open, depth) = OPEN.with_borrow_mut(|(open, again)| {
            let inside = open.contains(&key);
            *again |= inside;
            if !inside {
                open.push(key);
            }
            (inside, open.len())
        });
        if is_open {
            return None;
        }
        let ((found, reads), rests_on_known) = without_open_answers(|| tracked(|| {
            if depth > MOST_OPEN {
                return Some(None);
            }
            flows.bodies.body(def);
            let given: Vec<Ty> = args.iter().enumerate().map(|(i, t)| match sig.generics.params.get(i).map(|q| q.kind) {
                Some(GenericKind::Implicit(b)) if matches!(b.kind(), TyKind::Fn(_)) => b,
                _ => *t,
            }).collect();
            let given: Vec<Ty> = given.iter().map(|t| t.subst(&given)).collect();
            let mut of = |t: Ty| normalize_in(p, &generics.bounds, t.subst(&given));
            let body = body.with_types(&mut of);
            let mut own = sig.clone();
            own.params.iter_mut().for_each(|q| q.ty = of(q.ty));
            (own.ret, own.generator) = (of(own.ret), own.generator.map(&mut of));
            own.needs.iter_mut().chain(own.shared.iter_mut()).chain(own.fails.iter_mut()).for_each(|t| *t = of(*t));
            own.generics = generics.clone();
            let instance = Instance { sig: own, running, owner };
            let diags = flows.apart(|s| crate::check_instance(p, flows, s, def, &body, &instance));
            diags.iter().find(|d| d.code == "E0510").map(|d| Some(d.span))
        }));
        let sure = OPEN.with_borrow_mut(|(open, again)| {
            open.pop();
            *again &= !open.is_empty();
            !*again
        });
        if rests_on_known && (sure || found.is_some()) {
            flows.set_instance(key, found, reads);
        }
        found
    }
    fn shows_moves(&self, def: DefId, b: &Body) -> bool {
        !self.p.is_trusted(def) && !(self.p.is_std(def) && b.exprs.raw.iter().any(|x| matches!(x.ty.kind(), TyKind::Ptr(_))))
    }
    fn within(&self) -> (Generics, DefId) {
        (self.sig.map_or_else(Generics::default, |s| s.generics.clone()), self.instance.map_or(self.def, |i| i.owner))
    }
    pub fn check_starts(&mut self, callee: Callee, running: u64, span: Span) -> bool {
        if !self.reach {
            return false;
        }
        if let Callee::Service { method: def, args, .. } | Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } = callee {
            let g = &self.p.sig(def).generics;
            for (i, t) in args.iter().enumerate() {
                if g.params.get(i).is_some_and(|q| self.is_iterator(g, Ty::param(i as u32, q.name))) {
                    self.check_made_by_hand(*t, span);
                }
            }
        }
        if let Callee::Service { method, args, .. } = callee {
            let sig = self.p.sig(method);
            if let Some(t) = self.starts_unseen(sig, args) {
                self.report_may_start(callee, t, None, span);
            }
            return false;
        }
        let Some((def, args)) = self.resolved(callee) else {
            if let Callee::Fn { def, args } | Callee::Trait { method: def, args, .. } = callee
                && self.p.lang.items.get(&sym::ITER) != Some(&self.p.defs[def].parent)
                && args.iter().any(|t| self.is_loose(*t))
                && let Some(t) = self.starts_unseen(self.p.sig(def), args)
            {
                self.report_may_start(callee, t, None, span);
            }
            return false;
        };
        if !args.iter().any(|t| self.is_loose(*t)) {
            return false;
        }
        let (generics, owner) = self.within();
        match self.moves_in(def, args, running, (&generics, owner)) {
            Some(at) => {
                let t = args.iter().copied().find(|t| self.is_loose(*t)).unwrap_or(args[0]);
                self.report_may_start(callee, t, at, span);
                true
            }
            None => match self.flows.bodies.body(def) {
                Some(b) => self.shows_moves(def, b),
                None => self.p.left_out.contains(&def),
            },
        }
    }
    fn check_all_of(&mut self, t: Ty, of: DefId, args: Tys, methods: &[(Symbol, DefId)], span: Span) {
        let Some((im, given)) = find_impl(self.p, of, t, args) else { return };
        let own: Vec<Ty> = std::iter::once(t).chain(args.iter().copied()).collect();
        let in_trait = self.p.traits.contains_key(&of);
        for (name, method) in methods {
            let (def, known) = match self.p.impls[&im].methods.get(name) {
                Some(m) => (*m, given.to_vec()),
                None => (*method, if in_trait { own.clone() } else { args.to_vec() }),
            };
            let Some(sig) = self.p.fns.get(&def) else { continue };
            let rest = sig.generics.params.iter().enumerate().skip(known.len()).map(|(i, q)| Ty::param(i as u32, q.name));
            let all: Vec<Ty> = known.iter().copied().chain(rest).collect();
            let handler = if in_trait || known.len() == given.len() { None } else { Some(t) };
            let loose = args.iter().chain(&handler).chain(given.iter()).copied().find(|t| self.is_loose(*t));
            if let Some(at) = self.moves_in(def, intern_tys(&all), u64::MAX, (&sig.generics, def)) {
                return self.report_may_start(Callee::Fn { def, args: &[] }, loose.unwrap_or(t), at, span);
            }
        }
    }
    pub fn check_made_by_hand(&mut self, t: Ty, span: Span) {
        if !self.reach || matches!(t.kind(), TyKind::Opaque(..) | TyKind::Param(..) | TyKind::Assoc { .. }) || !self.is_loose(t) {
            return;
        }
        let Some(iter) = self.p.lang.items.get(&sym::ITER).copied() else { return };
        for (next, given) in dream_sema::resolve::methods_for(self.p, iter, t, sym::NEXT) {
            if let Some(at) = self.moves_in(next, given, u64::MAX, (&self.p.sig(next).generics, next)) {
                return self.report_may_start(Callee::Fn { def: next, args: &[] }, t, at, span);
            }
        }
    }
    pub fn check_starts_behind(&mut self, from: Ty, to: Ty, span: Span) {
        let of = |t: Ty| if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        let from = of(from);
        let TyKind::Any(parts) = of(to).kind() else { return };
        if !self.reach || matches!(from.kind(), TyKind::Any(_)) {
            return;
        }
        for (tr, _) in dream_sema::any::meets(self.p, parts).collect::<Vec<_>>() {
            for tr in with_supers(self.p, from, tr) {
                if let Some(t) = self.p.traits.get(&tr.def) {
                    self.check_all_of(from, tr.def, tr.args, &t.methods, span);
                }
            }
        }
    }
    pub fn check_starts_in_handler(&mut self, service: Ty, handler: Ty, span: Span) {
        let TyKind::Service(d, args) = service.kind() else { return };
        if !self.reach {
            return;
        }
        if let Some(sv) = self.p.services.get(&d) {
            self.check_all_of(handler, d, args, &sv.methods, span);
        }
        let release = self.p.lang.get("Release");
        if let Some((d, t)) = release.and_then(|d| Some((d, self.p.traits.get(&d)?))) {
            self.check_all_of(handler, d, &[], &t.methods, span);
        }
    }
    pub fn param_state(&self, i: usize, cell: Cell) -> Cell {
        let is_running = self.instance.is_none_or(|x| i > 62 || x.running >> i & 1 != 0);
        Cell { started: cell.started && is_running, ..cell }
    }
}
