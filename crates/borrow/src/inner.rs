use crate::check::Checker;
use crate::flow::{self, DEEP, Flow, TOP};
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::token::Token;
use dream_base::Span;
use dream_thir::*;
use std::cell::RefCell;

impl<'a> Checker<'a> {
    fn shows_places(&mut self, g: &Generics, t: Ty) -> bool {
        let contents = RefCell::new(vec![]);
        let seen = |x: Ty| {
            if let TyKind::MutRef(c) = x.kind() {
                contents.borrow_mut().push(if let TyKind::Slice(item) = c.kind() { item } else { c });
            }
            false
        };
        flow::leads_to_one(self.p, t, &seen);
        if let Some(item) = self.item_given(g, t) {
            flow::leads_to_one(self.p, item, &seen);
        }
        contents.into_inner().into_iter().any(|c| self.props(c) & props::SLOTS != 0)
    }
    fn stores_in_itself(&self, t: DefId) -> bool {
        let into_a_changed_one = |s: &FnSig| s.from.iter().any(|o| s.params.get(o.into as usize).is_some_and(|q| q.mode == Mode::Mut));
        let mut all = vec![t];
        let mut next = 0;
        while let Some(t) = all.get(next).copied() {
            next += 1;
            let Some(known) = self.p.traits.get(&t) else { continue };
            if known.methods.iter().any(|m| self.p.fns.get(&m.1).is_some_and(into_a_changed_one)) {
                return true;
            }
            all.extend(known.supers.iter().map(|s| s.def).filter(|s| !all.contains(s)).collect::<Vec<_>>());
        }
        false
    }
    fn hides_places(&self, g: &Generics, t: Ty) -> bool {
        flow::leads_to_one(self.p, t, &|x| match x.kind() {
            TyKind::Any(ts) => dream_sema::any::parts(ts).any(|x| self.stores_in_itself(x.0)),
            TyKind::Param(..) | TyKind::Assoc { .. } => g.bounds.iter().any(|b| b.ty == x && self.stores_in_itself(b.trait_.def)),
            _ => false,
        })
    }
    fn holds_places(&mut self, t: Ty) -> bool {
        let none = Generics::default();
        let g = self.sig.map_or(&none, |s| &s.generics);
        self.hides_places(g, t) || self.shows_places(g, t)
    }

    fn places_in(&mut self, held: Val) -> Set {
        let all = held.all(&mut self.s.sets);
        let mut kept = vec![];
        for t in self.s.sets.get(all).to_vec() {
            let is_place = match self.s.tokens.all[t as usize] {
                Token::Loan { exclusive, .. } => exclusive,
                Token::Param { local, slot } if matches!(slot as usize, TOP | DEEP) => self.holds_places(self.b.locals[local].ty),
                _ => false,
            };
            if is_place {
                kept.push(t);
            }
        }
        self.s.sets.filter(all, |t| kept.contains(&t))
    }

    pub fn store_in_places_held(&mut self, held: Val, mut given: Val, moves_its_own: bool, span: Span) {
        let places = self.places_in(held);
        if places.is_empty() {
            return;
        }
        self.lent.takes_all();
        if moves_its_own {
            let sets = &mut self.s.sets;
            let lent = sets.get(places).to_vec();
            let tokens = &self.s.tokens;
            let other = |t: u32| !lent.contains(&t) || matches!(tokens.all[t as usize], Token::Param { .. });
            let own = Val { owned: held.owned, top: sets.filter(held.top, other), deep: sets.filter(held.deep, other), home: Set::EMPTY, beside: held.beside };
            given = self.join(given, own);
        }
        if !given.is_none() {
            self.store_through(places, given, span, &mut vec![]);
        }
    }

    pub fn store_in_places_provided(&mut self, value: ExprId, held: Val) {
        if self.holds_places(self.ty(value)) {
            self.store_in_places_held(held, Val::NONE, true, self.span(value));
        }
    }

    pub fn writes_in_places(&mut self, sig: &FnSig, contract: &Flow, i: usize) -> bool {
        let Some(q) = sig.params.get(i).filter(|q| q.mode != Mode::Read) else { return false };
        let of_itself = contract.sources(i as u32).is_some() && self.hides_places(&sig.generics, q.ty);
        of_itself || self.shows_places(&sig.generics, q.ty)
    }

    pub fn check_places_of_param(&mut self, t: u32, v: Val, span: Span) {
        let Token::Param { local: l, slot } = self.s.tokens.all[t as usize] else { return };
        let Some(i) = self.param_index(l) else { return };
        if !matches!(slot as usize, TOP | DEEP) || self.is_handler_self(l) || !self.holds_places(self.b.locals[l].ty) {
            return;
        }
        let known = self.diags.len();
        self.check_param_store(l, v, span);
        if self.diags.len() == known && self.flow.is_some_and(|f| !f.gives_itself(i as u32)) {
            let all = v.all(&mut self.s.sets);
            let own = self.s.sets.get(all).iter().copied().find(|t| matches!(self.s.tokens.all[*t as usize], Token::Param { local, .. } if local == l));
            if let Some(own) = own {
                self.report_stored(own, l, DEEP, span);
            }
        }
    }
}
