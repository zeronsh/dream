use crate::check::{Checker, Operand};
use crate::path::{Path, Step};
use crate::flow::{self, Builder, Flows, Sources, source};
use crate::props;
use crate::sets::Set;
use crate::shown::Question;
use crate::state::Val;
use crate::token::Token;
use dream_base::Span;
use dream_sema::resolve::candidates;
use dream_thir::reads::{Read, note};
use dream_thir::*;

pub fn is_open(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Param(..) | TyKind::Assoc { .. } | TyKind::Any(_) | TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..))
}

pub fn asks_every_body(p: &Program, of: Ty) -> bool {
    let of = if let TyKind::View(x) = of.kind() { x } else { of };
    is_open(of) && !matches!(of.kind(), TyKind::Opaque(f, _) if p.sig(f).generator.is_some())
}

pub fn bodies_of(p: &Program, method: DefId, of: Option<Ty>) -> Vec<DefId> {
    let parent = p.defs[method].parent;
    note(Read::around(parent));
    let name = p.defs[method].name;
    let body = |i: DefId| p.impls[&i].methods.get(&name).copied().unwrap_or(method);
    let of = of.map(|t| if let TyKind::View(x) = t.kind() { x } else { t });
    if let Some(TyKind::Opaque(f, _)) = of.map(|t| t.kind())
        && p.sig(f).generator.is_some()
    {
        return vec![f];
    }
    if let Some(t) = of.filter(|t| !is_open(*t)) {
        return candidates(p, parent, t).map(body).collect();
    }
    let impls = [&p.impls_of_trait, &p.impls_of_service].into_iter().filter_map(|m| m.get(&parent)).flatten();
    let mut all: Vec<DefId> = impls.map(|i| body(*i)).chain([method]).collect();
    all.sort_unstable();
    all.dedup();
    all
}

impl Flows<'_> {
    fn links_in_a_body(&self, p: &Program, method: DefId, of: Option<Ty>) -> bool {
        self.shown_by_its_bodies(p, method, of, Question::Links).links
    }
}

const SHARED: u32 = props::COPIED_OWNERS | props::SHARED | props::CHANNELS | props::LINKS;

impl Checker<'_> {
    pub fn never_given_out_by_a_body(&mut self, callee: Callee, result: u32) -> Sources {
        let Callee::Trait { method, self_ty, .. } = callee else { return 0 };
        if result & props::O == 0 || result & (props::REFS | props::CHANNELS) == 0 || result & (props::REFS | props::GENERIC) == props::REFS {
            return 0;
        }
        if asks_every_body(self.p, self_ty) { self.flows.given_out.ask(method, || self.never_given_out_by(method, None)) } else { self.never_given_out_by(method, Some(self_ty)) }
    }
    fn never_given_out_by(&mut self, method: DefId, of: Option<Ty>) -> Sources {
        let params = self.p.sig(method).params.iter().take(flow::MAX_PARAMS).enumerate();
        let mut never = params.filter(|(_, q)| q.mode == Mode::Read).fold(0, |all, (i, _)| all | source(i, flow::OWNED));
        for d in bodies_of(self.p, method, of) {
            if d == method {
                never = if self.flows.has_body(d) { 0 } else { never };
                continue;
            }
            let sig = self.p.sig(d);
            if never == 0 || self.s.props.of(self.p, sig.ret) & SHARED == 0 {
                continue;
            }
            for (i, q) in sig.params.iter().take(flow::MAX_PARAMS).enumerate() {
                if self.s.props.of(self.p, q.ty) & SHARED != 0 {
                    never &= !source(i, flow::OWNED);
                }
            }
        }
        never
    }
    pub fn kept_behind_views(&mut self, callee: Callee, result: Ty, first: usize) -> Sources {
        const SHARED: u32 = props::SHARED_OWNERS | props::SHARED | props::CHANNELS | props::LINKS;
        let (p, k) = (self.p, self.props(result));
        let Callee::Fn { def, .. } = callee else { return 0 };
        if k & props::O == 0 || k & props::GENERIC == 0 || p.is_trusted(def) || p.is_std(def) {
            return 0;
        }
        let sig = p.sig(def);
        let asks_nothing = sig.generics.bounds.is_empty() && sig.from.is_empty() && sig.needs.iter().all(|n| matches!(n.kind(), TyKind::Service(_, [])));
        let hides = |t: Ty| flow::callback_type(t, &sig.generics).is_some() || flow::holds_callback(p, t, false) || flow::holds_hidden(p, t) || t.any(&mut |t| matches!(t.kind(), TyKind::Assoc { .. }));
        let own = vec![Ty::UNIT; self.sig.map_or(0, |s| s.generics.params.len())];
        if !asks_nothing || sig.params.iter().any(|q| hides(q.ty)) || self.props(result.subst(&own)) & SHARED != 0 || flow::owns_an_open_type(p, result) {
            return 0;
        }
        let blank = vec![Ty::UNIT; sig.generics.params.len()];
        let mut never = 0;
        for (i, q) in sig.params.iter().take(flow::MAX_PARAMS).enumerate().filter(|(_, q)| q.mode == Mode::Read) {
            let given = self.pending[first + i].ty;
            if self.props(given.subst(&own)) & SHARED == 0 && self.s.props.of(p, q.ty.subst(&blank)) & (props::COPIED_OWNERS | props::SHARED) == 0 {
                never |= (flow::OWNED..=flow::PLACE).fold(0, |all, slot| all | source(i, slot));
            }
        }
        never
    }
    pub fn hands_cells_on(&mut self, callee: Callee, mode: Mode, i: usize) -> bool {
        match callee {
            Callee::Trait { .. } if i == 0 && mode != Mode::Mut => false,
            Callee::Trait { method, self_ty, .. } => self.flows.links_in_a_body(self.p, method, Some(self_ty)),
            Callee::Service { method, .. } => self.flows.links_in_a_body(self.p, method, None),
            _ => false,
        }
    }
    pub fn traits_asked(&mut self, callee: Callee, sig: Option<&FnSig>, op: &Operand, i: usize) -> Vec<(Ty, DefId)> {
        let mut asked: Vec<(Ty, DefId)> = vec![];
        let (Callee::Fn { args, .. } | Callee::Trait { args, .. } | Callee::Service { args, .. }) = callee else { return asked };
        if let Some(sig) = sig
            && let Some(q) = sig.params.get(i)
        {
            let traits = Builder { p: self.p, props: &mut self.s.props }.bounds_named(q.ty, &sig.generics);
            asked.extend(traits.into_iter().map(|b| (b.ty.subst(args), b.trait_.def)));
        }
        let from = self.behind_what_hides(op);
        let any = std::cell::RefCell::new(vec![]);
        flow::leads_to_one(self.p, op.ty, &|t| {
            if let TyKind::Any(ts) = t.kind() {
                let of = if t == op.ty { from } else { t };
                any.borrow_mut().extend(dream_sema::any::parts(ts).map(|x| (of, x.0)));
            }
            false
        });
        asked.extend(any.into_inner());
        let mut next = 0;
        while let Some((t, d)) = asked.get(next).copied() {
            next += 1;
            let Some(tr) = self.p.traits.get(&d) else { continue };
            for s in &tr.supers {
                if !asked.contains(&(t, s.def)) {
                    asked.push((t, s.def));
                }
            }
        }
        asked
    }
    pub fn hides_who_fills(&mut self, callee: Callee, sig: Option<&FnSig>, op: &Operand, i: usize) -> bool {
        for (t, d) in self.traits_asked(callee, sig, op, i) {
            let Some(tr) = self.p.traits.get(&d) else { continue };
            for (_, m) in &tr.methods {
                let sig = self.p.sig(*m);
                let shows = sig.params.iter().enumerate().any(|(i, q)| if i == 0 && sig.has_self { q.mode == Mode::Mut } else { flow::callback_type(q.ty, &sig.generics).is_none() && self.props(q.ty) & (props::REFS | props::GENERIC) != 0 });
                if shows && self.flows.shown_by_its_bodies(self.p, *m, Some(t), Question::LinksOfOurs).links {
                    return true;
                }
            }
        }
        false
    }
    pub fn check_parts(&mut self, callee: Callee, sig: Option<&FnSig>, i: usize, op: &Operand, is_told: bool, span: Span) {
        self.check_parts_where(op, span, &mut |c| {
            let of_a_trait = matches!(callee, Callee::Fn { def, .. } if (i > 0 || op.mode == Mode::Mut) && Flows::contract(c.p, def).0 != def && c.flows.links_by_its_body(c.p, def));
            of_a_trait || is_told && (c.fills_cells_on_its_own(callee) || c.hands_cells_on(callee, op.mode, i)) || c.hides_who_fills(callee, sig, op, i)
        });
    }
    pub fn check_parts_where(&mut self, op: &Operand, span: Span, are_filled: &mut dyn FnMut(&mut Self) -> bool) {
        let ty = self.behind_what_hides(op);
        let given = *op;
        let op = Operand { ty, ..given };
        let k = self.props(ty);
        if !self.reach || k & props::REFS == 0 || k & props::GENERIC != 0 && (ty.has(flags::PARAM) || !self.leads_to_any(ty)) || k & (props::LINKS | props::V1) == 0 {
            return;
        }
        let (mixes, puts_views) = {
            let mut b = Builder { p: self.p, props: &mut self.s.props };
            (b.may_mix_cells(ty), k & props::V1 != 0 && b.has_views_for_cells(ty))
        };
        let hides = self.leads_to_any(ty);
        let mut parts = match mixes || puts_views {
            true => self.parts_in_one_argument(op.val),
            false if hides => Val { deep: self.views_of_plain_params(op.val), ..Val::NONE },
            false => Val::NONE,
        };
        if mixes || hides {
            let lent = self.locals_seen_by_parts(ty, op.val);
            parts.deep = self.union(parts.deep, lent);
        }
        if mixes && k & props::VIEWS_OWNED != 0 {
            let behind = parts.views(&mut self.s.sets);
            let behind = self.regions(behind);
            parts.owned = self.union(parts.owned, behind);
        }
        if k & props::GROWS != 0 || k & props::LINKS == 0 && op.val.owned.is_empty() {
            parts = self.apart_from_smears(parts);
        }
        if !puts_views && !hides {
            parts = Val { top: self.that_may_hold_cells(parts.top), deep: self.that_may_hold_cells(parts.deep), ..parts };
        }
        parts.owned = self.that_may_hold_cells(parts.owned);
        let mixes = mixes || hides;
        if !mixes && !puts_views {
            return;
        }
        let homes = self.cells_of_two(&op).filter(|_| mixes);
        let views = Val { top: op.val.top, deep: op.val.deep, ..Val::NONE };
        if homes.is_none() && parts.is_none() && (!puts_views || views.is_none()) {
            return;
        }
        if !are_filled(self) {
            return;
        }
        let of_two = homes.map(|all| Val { owned: all, deep: all, ..Val::NONE });
        for v in of_two.into_iter().chain([parts]).chain(puts_views.then_some(views)) {
            if !self.link(&op, v, span) {
                return;
            }
        }
    }
    fn views_of_plain_params(&mut self, v: Val) -> Set {
        let views = v.views(&mut self.s.sets);
        let mut kept = self.s.sets.get(views).to_vec();
        kept.retain(|t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, slot } if self.param_index(local).is_some() && [flow::TOP, flow::DEEP].contains(&(slot as usize)) => {
                let t = self.b.locals[local].ty;
                self.props(t) & (props::REFS | props::GENERIC) == 0 && !self.leads_to_any(t)
            }
            _ => false,
        });
        self.s.sets.intern(&kept)
    }
    fn locals_seen_by_parts(&mut self, ty: Ty, v: Val) -> Set {
        let views = v.views(&mut self.s.sets);
        let lent: Vec<u32> = self.s.sets.get(views).iter().copied().filter(|t| matches!(self.s.tokens.all[*t as usize], Token::Loan { .. })).collect();
        if lent.is_empty() {
            return Set::EMPTY;
        }
        let Some(cells) = Builder { p: self.p, props: &mut self.s.props }.contents_of_cells(ty) else {
            return self.s.sets.intern(&lent);
        };
        let cells: Vec<Ty> = cells.into_iter().filter(|c| self.props(*c) & (props::V0 | props::V1) != 0).collect();
        let seen: Vec<std::sync::Arc<flow::Viewed>> = cells.into_iter().map(|c| self.viewed(c)).collect();
        let mut kept = lent;
        if self.leads_to_any(ty) {
            return self.s.sets.intern(&kept);
        }
        kept.retain(|t| {
            let owners: Vec<Ty> = match self.s.tokens.all[*t as usize] {
                Token::Loan { root, path, .. } if self.is_body_local(root) => vec![self.type_at(self.b.locals[LocalId(root)].ty, path)],
                Token::Loan { site, .. } => self.b.exprs.iter().filter(|x| x.span == site).map(|x| x.ty).collect(),
                _ => vec![],
            };
            owners.is_empty() || owners.into_iter().any(|t| seen.iter().any(|v| v.may_look_beside_cells(self.p, t)))
        });
        self.s.sets.intern(&kept)
    }
    pub fn type_at(&self, root: Ty, path: Path) -> Ty {
        path.steps().filter(|_| path.is_known()).try_fold(root, |t, step| match (step, t.kind()) {
            (Step::Field(i), TyKind::Tuple(ts)) => ts.get(i as usize).copied(),
            (Step::Field(i), TyKind::Adt(d, args)) => self.p.adts.get(&d).filter(|a| a.variants.len() == 1).and_then(|a| a.variants[0].fields.get(i as usize)).map(|f| f.ty.subst(args)),
            (Step::Index(_), TyKind::Array(x, _)) => Some(x),
            _ => None,
        }).unwrap_or(root)
    }
    fn apart_from_smears(&mut self, v: Val) -> Val {
        let [owned, top, deep] = [(v.owned, flow::DEEP), (v.top, flow::OWNED), (v.deep, flow::OWNED)].map(|(set, slot)| self.without_slot_of_cells(set, slot));
        Val { owned, top, deep, home: v.home, beside: v.beside }
    }
    pub fn without_slot_of_cells(&mut self, set: Set, slot: usize) -> Set {
        let mut kept = self.s.sets.get(set).to_vec();
        kept.retain(|t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, slot: of } if of as usize == slot => {
                let k = self.props(self.b.locals[local].ty);
                k & props::REFS == 0 || k & (props::VIEWS_OWNED | props::GROWS | props::CHANNELS | props::GENERIC | props::V0) != 0
            }
            _ => true,
        });
        self.s.sets.intern(&kept)
    }
    pub fn leads_to_any(&self, t: Ty) -> bool {
        flow::leads_to_one(self.p, t, &|t| matches!(t.kind(), TyKind::Any(_)))
    }
    pub fn check_parts_of_items(&mut self, iter: ExprId, (next, args): (DefId, Tys), val: Val) {
        let ty = self.ty(iter);
        let op = Operand { place: None, mode: Mode::Mut, sliced: false, running: false, val, expr: iter, ty, linear: false, called: false, poison: 0 };
        self.check_parts(Callee::Fn { def: next, args: &[] }, None, 0, &op, false, self.span(iter));
        self.check_mixed(Callee::Fn { def: next, args }, Some(self.p.sig(next)), args, &[op], self.span(iter));
    }
    pub fn check_release(&mut self, value: ExprId, val: Val) {
        let ty = self.ty(value);
        let Some((im, args)) = self.p.lang.get("Release").and_then(|tr| self.impl_of(tr, ty, &[])) else { return };
        let op = Operand { place: None, mode: Mode::Mut, sliced: false, running: false, val, expr: value, ty, linear: false, called: false, poison: 0 };
        for m in self.p.impls[&im].methods.values().copied().collect::<Vec<_>>() {
            self.check_parts(Callee::Fn { def: m, args }, None, 0, &op, false, self.span(value));
            self.check_mixed(Callee::Fn { def: m, args }, Some(self.p.sig(m)), args, &[op], self.span(value));
        }
    }
    pub fn behind_what_hides(&self, op: &Operand) -> Ty {
        let mut from = op.expr;
        while from.is_some() && let ExprKind::Coerce(Coercion::Behind | Coercion::Boxed, x) = self.b.exprs[from].kind {
            from = x;
        }
        if from.is_some() && matches!(op.ty.kind(), TyKind::Any(_)) { self.ty(from) } else { op.ty }
    }
    pub fn links_in(&mut self, callee: Callee, i: usize, first: usize) -> bool {
        let op = self.pending[i];
        self.may_link(op.ty) && self.links_through(callee, i - first, op.mode)
    }
    pub fn may_link(&mut self, t: Ty) -> bool {
        self.props(t) & (props::REFS | props::GENERIC) != 0
    }
    pub fn links_through(&mut self, callee: Callee, i: usize, mode: Mode) -> bool {
        match callee {
            Callee::Fn { def, .. } => self.flows.links_by_its_body(self.p, def),
            _ => !self.p.is_std(self.def) && self.hands_cells_on(callee, mode, i),
        }
    }
}
