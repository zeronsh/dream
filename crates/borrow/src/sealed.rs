use crate::flow::{Builder, MAX_PARAMS, PLACE, Sources, callback_type, leads_to_one, source};
use crate::props::{self, is_scalar};
use dream_base::sym;
use dream_sema::resolve;
use dream_thir::*;

#[derive(Clone, Copy, Default)]
struct Sealed {
    never_seen: u64,
    never_filled: u64,
    places: Sources,
}

const MOST: usize = 64;
const MOST_DEEP: u32 = 8;

fn named_in(t: Ty) -> u64 {
    let mut found = 0;
    t.any(&mut |x| {
        if let TyKind::Param(i, _) = x.kind() {
            found |= if (i as usize) < MOST { 1 << i } else { u64::MAX };
        }
        false
    });
    found
}

fn hides(p: &Program, t: Ty) -> bool {
    leads_to_one(p, t, &|t| matches!(t.kind(), TyKind::Any(_) | TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Assoc { .. } | TyKind::MutRef(_)))
}

fn views(p: &Program, t: Ty, deep: u32) -> bool {
    let Some(deep) = deep.checked_sub(1) else { return true };
    match t.kind() {
        TyKind::Str | TyKind::Slice(_) | TyKind::View(_) => true,
        TyKind::Array(x, _) | TyKind::Ptr(x) => views(p, x, deep),
        TyKind::Tuple(all) | TyKind::ErrorSet(all) => all.iter().any(|x| views(p, *x, deep)),
        TyKind::Adt(d, args) => {
            args.iter().any(|x| views(p, *x, deep)) || p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| views(p, f.ty.subst(args), deep)))
        }
        _ => false,
    }
}

impl Builder<'_> {
    fn sealed(&mut self, params: &[(Mode, Ty)], services: &[Ty], g: &Generics) -> Sealed {
        if g.params.len() > MOST || g.params.iter().any(|q| q.name == sym::SELF_TYPE) {
            return Sealed::default();
        }
        let is_open = |t: Ty| matches!(t.kind(), TyKind::Param(i, _) if matches!(g.params[i as usize].kind, GenericKind::Type));
        if !params.iter().any(|q| q.0 == Mode::Read && is_open(q.1)) {
            return Sealed::default();
        }
        let every = g.params.iter().enumerate().filter(|(_, q)| matches!(q.kind, GenericKind::Type)).fold(0, |a, (i, _)| a | 1u64 << i);
        let mut shown = services.iter().fold(0, |a, t| a | named_in(*t));
        for q in g.params.iter() {
            shown |= if let GenericKind::Implicit(t) = q.kind { named_in(t) } else { 0 };
        }
        for (_, t) in params.iter().filter(|q| callback_type(q.1, g).is_some() || hides(self.p, q.1)) {
            shown |= named_in(*t);
        }
        let (mut filled, mut given) = (shown, vec![]);
        for b in self.with_promises(&g.bounds) {
            let own = named_in(b.ty);
            for t in resolve::with_supers(self.p, b.ty, b.trait_) {
                let Some(of) = self.p.traits.get(&t.def) else { return Sealed::default() };
                let args: Vec<Ty> = std::iter::once(b.ty).chain(t.args.iter().copied()).collect();
                filled |= if of.assoc.is_empty() { 0 } else { own };
                for m in of.methods.iter().map(|m| m.1) {
                    if self.only_asks(m) {
                        continue;
                    }
                    let Some(sig) = self.p.fns.get(&m) else { return Sealed::default() };
                    let taken = sig.params.iter().skip(sig.has_self as usize);
                    shown |= own | taken.clone().fold(0, |a, q| a | named_in(q.ty.subst(&args)));
                    let is_plain = matches!(b.ty.kind(), TyKind::Param(..)) && sig.generics.params.len() == args.len() && sig.generator.is_none() && taken.clone().all(|q| is_scalar(q.ty));
                    let out: Vec<Ty> = std::iter::once(sig.ret).chain(sig.fails.iter().copied()).map(|t| t.subst(&args)).collect();
                    if is_plain && out.iter().all(|t| !self.may_view(*t)) {
                        given.push((own, out.iter().fold(0, |a, t| a | named_in(*t))));
                    } else {
                        filled |= own;
                    }
                }
            }
        }
        let never_seen = every & !shown;
        loop {
            let more = given.iter().filter(|(_, out)| out & !(never_seen | every & !filled) != 0).fold(0, |a, (own, _)| a | own);
            if more & !filled == 0 {
                break;
            }
            filled |= more;
        }
        let is_sealed = |q: &(Mode, Ty)| q.0 == Mode::Read && is_open(q.1) && named_in(q.1) & !never_seen == 0;
        let places = params.iter().enumerate().take(MAX_PARAMS).filter(|(_, q)| is_sealed(q)).fold(0, |a, (i, _)| a | source(i, PLACE));
        Sealed { never_seen, never_filled: every & !filled, places }
    }
    fn only_asks(&self, m: DefId) -> bool {
        self.p.fns.get(&m).is_some_and(|sig| {
            let is_read = |q: &Param| q.mode == Mode::Read && callback_type(q.ty, &sig.generics).is_none() && !hides(self.p, q.ty);
            sig.fails.is_empty() && sig.needs.is_empty() && sig.generator.is_none() && is_scalar(sig.ret) && !matches!(sig.ret.kind(), TyKind::Ptr(_)) && sig.params.iter().all(is_read)
        })
    }
    fn may_view(&mut self, t: Ty) -> bool {
        const KNOWN: u32 = props::O | props::LENDS | props::GROWS | props::REFS | props::LINKS | props::FILLED_BY_RUNS | props::RAW | props::PARTS | props::CONFINED | props::SHARED;
        let blank = t.subst(&[Ty::UNIT; MOST]);
        hides(self.p, t) || views(self.p, t, MOST_DEEP) || self.props.of(self.p, blank) & !KNOWN != 0
    }
    pub fn sealed_into(&mut self, params: &[(Mode, Ty)], services: &[Ty], g: &Generics, out: [Ty; 2], held: Sources) -> Vec<Sources> {
        let is_shown = |i: usize, q: &(Mode, Ty)| q.0 == Mode::Read && matches!(q.1.kind(), TyKind::Param(..)) && held & source(i, PLACE) != 0;
        if !params.iter().enumerate().take(MAX_PARAMS).any(|(i, q)| is_shown(i, q)) {
            return vec![];
        }
        let sealed = self.sealed(params, services, g);
        if sealed.places == 0 {
            return vec![];
        }
        let is_open = |t: Ty| named_in(t) & !(sealed.never_seen | sealed.never_filled) != 0;
        out.into_iter().chain(params.iter().map(|q| q.1)).map(|t| if is_open(t) || self.may_view(t) { 0 } else { sealed.places }).collect()
    }
}
