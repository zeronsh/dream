use crate::check::Checker;
use dream_base::{Span, sym};
use dream_sema::resolve::{find_impl, normalize, promised, resolve_method};
use dream_thir::*;

const MOST_IMPLS: u32 = 4;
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
        if t.is_address() || !t.has(flags::PARAM) || self.seen.contains(&t) {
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
        if self.p.lang.items.get(&sym::ITER) == Some(&of.def) {
            return;
        }
        for tr in dream_sema::resolve::with_supers(self.p, t, of) {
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

impl Checker<'_> {
    fn is_loose(&mut self, t: Ty) -> bool {
        let t = if let TyKind::View(x) | TyKind::MutRef(x) = t.kind() { x } else { t };
        self.holds_iterator(t) && !self.can_move_running(t)
    }
    fn may_be_loose(&mut self, g: &Generics, args: Tys) -> bool {
        args.iter().any(|t| self.is_loose(*t))
            || g.bounds.iter().any(|b| {
                let names = self.p.traits.get(&b.trait_.def).map_or(&[][..], |t| &t.assoc);
                names.iter().any(|name| {
                    let t = normalize(self.p, Ty::new(TyKind::Assoc { of: b.ty.subst(args), trait_: b.trait_.def, args: subst_tys(b.trait_.args, args), name: *name }));
                    !matches!(t.kind(), TyKind::Assoc { .. }) && self.is_loose(t)
                })
            })
    }
    fn started_by(&mut self, sigs: &[&FnSig], g: &Generics, own: Option<(Ty, TraitRef)>, args: Tys, steps: u32) -> Option<Ty> {
        if steps == 0 || g.params.is_empty() || !self.may_be_loose(g, args) {
            return None;
        }
        let mut starts = Starts { p: self.p, seen: vec![], out: vec![] };
        sigs.iter().for_each(|s| starts.of_sig(s));
        g.bounds.iter().for_each(|b| starts.of_trait(b.ty, b.trait_));
        own.into_iter().for_each(|(t, of)| starts.of_trait(t, of));
        let mut open = vec![];
        for t in starts.out {
            t.any(&mut |x| {
                if matches!(x.kind(), TyKind::Assoc { .. }) || matches!(x.kind(), TyKind::Param(i, _) if (i as usize) < args.len()) {
                    open.push(x);
                }
                false
            });
        }
        for x in open {
            let given = normalize(self.p, x.subst(args));
            if !self.is_iterator(g, x) && self.is_loose(given) {
                return Some(given);
            }
        }
        for b in &g.bounds {
            if Some(&b.trait_.def) != self.p.lang.items.get(&sym::ITER)
                && let Some(found) = self.started_through(normalize(self.p, b.ty.subst(args)), b.trait_.def, subst_tys(b.trait_.args, args), steps - 1)
            {
                return Some(found);
            }
        }
        None
    }
    fn started_through(&mut self, t: Ty, of: DefId, args: Tys, steps: u32) -> Option<Ty> {
        let (im, given) = find_impl(self.p, of, t, args)?;
        let im = &self.p.impls[&im];
        let sigs: Vec<&FnSig> = im.methods.values().filter_map(|m| self.p.fns.get(m)).collect();
        self.started_by(&sigs, &im.generics, None, given, steps)
    }
    pub fn check_starts(&mut self, callee: Callee, sig: &FnSig, targs: Tys, span: Span) {
        if !self.reach || targs.is_empty() {
            return;
        }
        let found = match callee {
            Callee::Trait { method, .. } => {
                let trait_ = self.p.defs[method].parent;
                let is_iter = self.p.lang.items.get(&sym::ITER) == Some(&trait_);
                match resolve_method(self.p, method, targs) {
                    Some((made, _)) if made == method && is_iter => self.started_by(&[sig], &sig.generics, None, targs, MOST_IMPLS),
                    Some((made, args)) if made == method => {
                        let own: Vec<Ty> = sig.generics.params.iter().enumerate().map(|(i, q)| Ty::param(i as u32, q.name)).take(self.p.traits[&trait_].generics.params.len()).collect();
                        self.started_by(&[sig], &sig.generics, Some((own[0], TraitRef { def: trait_, args: intern_tys(&own[1..]) })), args, MOST_IMPLS)
                    }
                    Some((made, args)) => {
                        let sig = self.p.sig(made);
                        self.started_by(&[sig], &sig.generics, None, args, MOST_IMPLS)
                    }
                    None => None,
                }
            }
            _ => self.started_by(&[sig], &sig.generics, None, targs, MOST_IMPLS),
        };
        if let Some(t) = found {
            self.report_may_start(callee, t, span);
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
            if self.p.lang.items.get(&sym::ITER) == Some(&tr.def) {
                continue;
            }
            let has_bodies = dream_sema::resolve::with_supers(self.p, from, tr).iter().filter_map(|t| self.p.traits.get(&t.def)).flat_map(|t| &t.methods).any(|m| self.p.fns.get(&m.1).is_some_and(|s| s.has_body && s.params.first().is_some_and(|q| q.mode == Mode::Mut)));
            let found = if has_bodies && self.is_loose(from) { Some(from) } else { self.started_through(from, tr.def, tr.args, MOST_IMPLS) };
            if let Some(t) = found {
                return self.report_may_start(Callee::Value(ExprId::NONE), t, span);
            }
        }
    }
    pub fn check_starts_in_handler(&mut self, service: Ty, handler: Ty, span: Span) {
        let TyKind::Service(d, args) = service.kind() else { return };
        if self.reach
            && let Some(t) = self.started_through(handler, d, args, MOST_IMPLS)
        {
            self.report_may_start(Callee::Value(ExprId::NONE), t, span);
        }
    }
}
