use crate::check::{Checker, Shared};
use crate::flow::Flows;
use crate::token::{NOWHERE, Token};
use dream_base::sym;
use dream_thir::reads::tracked;
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<Vec<DefId>> = const { RefCell::new(vec![]) };
}

pub fn generator_is_pinned(p: &Program, flows: &Flows<'_>, f: DefId) -> bool {
    if let Some(known) = flows.pinned(f) {
        return known;
    }
    let Some(body) = flows.bodies.body(f) else { return true };
    if OPEN.with_borrow(|o| o.contains(&f)) {
        return true;
    }
    OPEN.with_borrow_mut(|o| o.push(f));
    let (pinned, reads) = tracked(|| {
        flows.bodies.body(f);
        crate::check_body(p, flows, &mut Shared::default(), f, body).pinned
    });
    let outermost = OPEN.with_borrow_mut(|o| {
        o.pop();
        o.is_empty()
    });
    if !pinned || outermost {
        flows.set_pinned(f, pinned, reads);
    }
    pinned
}

impl Checker<'_> {
    pub fn can_move_running(&self, t: Ty) -> bool {
        !t.any(&mut |x| match x.kind() {
            TyKind::Opaque(f, args) => match self.p.sig(f).generator {
                Some(_) => generator_is_pinned(self.p, self.flows, f),
                None => self.flows.bodies.hidden(f).is_none_or(|h| !self.can_move_running(h.subst(args))),
            },
            TyKind::Param(..) => self.is_iterator_param(x),
            _ => false,
        })
    }
    pub fn is_iterator_param(&self, t: Ty) -> bool {
        let (TyKind::Param(i, _), Some(sig)) = (t.kind(), self.sig) else { return false };
        let iter = self.p.lang.items.get(&sym::ITER).copied();
        let g = &sig.generics;
        matches!(g.params.get(i as usize).map(|q| q.kind), Some(GenericKind::Implicit(b)) if matches!(b.kind(), TyKind::Adt(d, _) if Some(d) == iter)) || iter.is_some() && g.bounds.iter().any(|b| b.ty == t && Some(b.trait_.def) == iter)
    }
    pub fn note_suspension(&mut self) {
        if self.pinned {
            return;
        }
        let views_own_frame = |c: &Self, set, holder: u32| {
            c.s.sets.get(set).iter().any(|t| match c.s.tokens.all[*t as usize] {
                Token::Loan { root, .. } => root != holder && !matches!(c.kind_of(root), Some(LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow)),
                _ => false,
            })
        };
        let held = self.holders.iter().any(|h| {
            let c = self.s.state.cells[*h as usize];
            c.poison == 0 && [c.place, c.val.top, c.val.deep].into_iter().any(|s| views_own_frame(self, s, *h))
        });
        let in_own_frame = |c: &Self, root: u32| root != NOWHERE && !matches!(c.kind_of(root), Some(LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow | LocalKind::Borrow));
        let waiting = self.pending.iter().any(|op| {
            [op.val.top, op.val.deep].into_iter().any(|s| views_own_frame(self, s, NOWHERE)) || op.place.is_some_and(|p| views_own_frame(self, p.lent, NOWHERE) || in_own_frame(self, p.root))
        });
        self.pinned = held || waiting;
    }
}
