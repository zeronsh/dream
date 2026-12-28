use crate::check::Shared;
use crate::{Borrow, check_body};
use dream_base::{Diag, sym};
use dream_sema::owned::{Needs, is_owned_in};
use dream_thir::*;

const MOST_ASKED: usize = 6;

pub fn is_about_a_view(d: &Diag) -> bool {
    matches!(d.code, "E0502" | "E0503" | "E0504" | "E0505" | "E0520")
}

impl Borrow<'_> {
    fn errors_with(&self, shared: &mut Shared, def: DefId, body: &Body, bounds: Vec<Bound>) -> Vec<Diag> {
        shared.without = Some(bounds);
        let found = check_body(self.program, &self.flows, shared, def, body).diags;
        shared.without = None;
        found.into_iter().filter(Diag::is_error).collect()
    }

    pub(crate) fn warn_unneeded(&self, shared: &mut Shared, def: DefId, body: &Body, diags: &mut Vec<Diag>) {
        let p = self.program;
        let sig = p.sig(def);
        if p.is_trusted(def) && sig.from.iter().any(|o| o.is_filled()) {
            return;
        }
        let mut left = sig.generics.bounds.to_vec();
        let is_said_of = |of: Ty| sig.params.iter().enumerate().any(|(i, q)| Origin::asks(&sig.from, i) && q.ty.any(&mut |t| t == of));
        for ask in body.asks.iter().filter(|a| !is_said_of(a.bound.ty)) {
            let rest: Vec<Bound> = left.iter().filter(|b| **b != ask.bound).copied().collect();
            let needs = Needs { p, owner: def, env: &rest };
            if !needs.are_met(sig, body) {
                continue;
            }
            if !self.errors_with(shared, def, body, rest.clone()).is_empty() {
                continue;
            }
            left = rest;
            let shown = p.ty_str(ask.bound.ty);
            let d = Diag::warning("W0522", ask.at, format!("`{}` does not need `{shown}: Owned`", p.defs[def].name));
            diags.push(d.note(format!("without it `{shown}` may also be a type that borrows, and callers need not copy")).replace(ask.cut, ""));
        }
    }
    pub(crate) fn advise_owned(&self, shared: &mut Shared, def: DefId, body: &Body, diags: &mut Vec<Diag>) {
        let p = self.program;
        let Some(sig) = p.fns.get(&def) else { return };
        let Some(owned) = p.lang.items.get(&sym::OWNED).copied() else { return };
        let bounds = &sig.generics.bounds;
        let mut open: Vec<Ty> = vec![];
        for t in sig.params.iter().map(|q| q.ty).chain([sig.ret]).chain(sig.fails.iter().copied()).chain(body.exprs.raw.iter().map(|x| x.ty)) {
            t.any(&mut |x| {
                let is_type = match x.kind() {
                    TyKind::Param(i, _) => matches!(sig.generics.params[i as usize].kind, GenericKind::Type | GenericKind::Errors),
                    TyKind::Assoc { .. } => true,
                    _ => false,
                };
                if is_type && !open.contains(&x) && !is_owned_in(p, bounds, x) {
                    open.push(x);
                }
                false
            });
        }
        if open.is_empty() || open.len() > MOST_ASKED {
            return;
        }
        let with = |asked: &[Ty]| bounds.iter().copied().chain(asked.iter().map(|t| Bound { ty: *t, trait_: TraitRef { def: owned, args: &[] } })).collect::<Vec<_>>();
        let is_there = |d: &Diag, found: &[Diag]| found.iter().any(|f| (f.code, f.span) == (d.code, d.span));
        let best = self.errors_with(shared, def, body, with(&open));
        let mut wanted: Vec<(usize, Vec<Ty>)> = vec![];
        for (k, d) in diags.iter().enumerate().filter(|(_, d)| is_about_a_view(d) && !d.fix.iter().any(|f| f.1 == crate::silent::TAKES_NOTHING)) {
            if is_there(d, &best) {
                continue;
            }
            let mut asked = open.clone();
            for t in &open {
                let fewer: Vec<Ty> = asked.iter().filter(|x| *x != t).copied().collect();
                if !is_there(d, &self.errors_with(shared, def, body, with(&fewer))) {
                    asked = fewer;
                }
            }
            wanted.push((k, asked));
        }
        let mut gone = vec![];
        for (n, (k, asked)) in wanted.iter().enumerate() {
            if gone.contains(k) {
                continue;
            }
            let is_offered = asked.iter().all(|t| dream_sema::owned::refused(p, def, &sig.generics, *t).is_none());
            let is_met = is_offered && asked.iter().all(|t| self.is_given_owned(def, sig, *t));
            let same: Vec<usize> = wanted[n + 1..].iter().filter(|o| is_offered && o.1 == *asked).map(|o| o.0).collect();
            let has_its_own = !diags[*k].fix.is_empty() && same.iter().all(|o| diags[*o].fix == diags[*k].fix);
            let d = &mut diags[*k];
            asked.iter().for_each(|t| self.advise(d, def, sig, *t));
            if !is_offered {
                continue;
            }
            if !has_its_own && is_met {
                d.fix.clear();
                for t in asked {
                    *d = dream_sema::owned::with_bound(p, def, &sig.generics, *t, "Owned", std::mem::replace(d, Diag::error("", d.span, "")));
                }
            }
            if !same.is_empty() {
                d.notes.push(format!("{} more {} here with the same cause", same.len(), if same.len() == 1 { "error" } else { "errors" }));
            }
            gone.extend(same);
        }
        let mut k = 0;
        diags.retain(|_| {
            k += 1;
            !gone.contains(&(k - 1))
        });
    }

    fn is_given_owned(&self, def: DefId, sig: &FnSig, t: Ty) -> bool {
        let p = self.program;
        let TyKind::Param(i, _) = t.kind() else { return true };
        let is_asked = |c: DefId| c == def || i < sig.generics.parent_count && p.defs[c].parent == p.defs[def].parent;
        let is_met = |c: DefId, args: Tys| !is_asked(c) || args.get(i as usize).is_none_or(|a| a.has(flags::PARAM) || is_owned_in(p, &[], *a));
        p.defs.ids().filter(|d| !p.is_std(*d)).filter_map(|d| self.flows.bodies.body(d)).all(|b| {
            b.exprs.iter().all(|e| match e.kind {
                ExprKind::Call { callee: Callee::Fn { def, args }, .. } | ExprKind::FnItem(def, args) => is_met(def, args),
                _ => true,
            })
        })
    }
    fn advise(&self, d: &mut Diag, def: DefId, sig: &FnSig, t: Ty) {
        let p = self.program;
        let shown = p.ty_str(t);
        let (at, name) = match t.kind() {
            TyKind::Assoc { trait_, name, .. } => {
                let tr = &p.traits[&trait_];
                let at = tr.assoc.iter().position(|a| *a == name).map(|i| tr.assoc_at[i]).filter(|_| !p.is_std(trait_));
                (at, name)
            }
            TyKind::Param(0, sym::SELF_TYPE) => (Some(sig.generics.params[0].at.0), p.defs[p.defs[def].parent].name),
            TyKind::Param(i, name) => (Some(self.declared(def, i).unwrap_or(sig.generics.params[i as usize]).at.0), name),
            _ => return,
        };
        let why = format!("a `{shown}` may be a type that borrows");
        let Some(at) = at else {
            d.notes.push(format!("{why}: `where {shown}: Owned` in the signature asks for one that does not"));
            return;
        };
        if let Some(refused) = dream_sema::owned::refused(p, def, &sig.generics, t) {
            d.notes.push(format!("{why}; {refused}"));
            return;
        }
        let is_first = (at.hi - at.lo) as usize == name.as_str().len();
        d.labels.push((at, if is_first { format!("write `{name}: Owned` here") } else { "add `+ Owned` here".to_string() }));
        d.notes.push(format!("{why}: the bound `Owned` asks for one that does not"));
    }

    fn declared(&self, def: DefId, i: u32) -> Option<GenericParam> {
        let p = self.program;
        let of = p.impls.get(&p.defs[def].parent)?;
        let methods = match of.of {
            ImplOf::Trait(t) => &p.traits[&t.def].methods,
            ImplOf::Service(s, _) => &p.services[&s].methods,
            ImplOf::Inherent => return None,
        };
        let method = methods.iter().find(|m| m.0 == p.defs[def].name)?.1;
        let g = &p.fns[&method].generics;
        g.params.get((i as usize).checked_sub(of.generics.params.len())? + g.parent_count as usize).copied()
    }
}
