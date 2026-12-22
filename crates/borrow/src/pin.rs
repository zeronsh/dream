use crate::check::{Checker, Late, Place, Shared};
use crate::state::{Cell, Val};
use crate::flow::Flows;
use crate::token::{Death, Event, NOWHERE, Token};
use dream_base::{Span, sym};
use dream_thir::reads::tracked;
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<(Vec<DefId>, bool)> = const { RefCell::new((vec![], false)) };
}

#[derive(Clone, Copy, Default)]
pub struct Generator {
    pub pinned: bool,
    pub closes: bool,
}

pub fn generator(p: &Program, flows: &Flows<'_>, f: DefId) -> Generator {
    if let Some(known) = flows.generator(f) {
        return known;
    }
    let Some(body) = flows.bodies.body(f) else { return Generator { pinned: true, closes: true } };
    let open = OPEN.with_borrow_mut(|(open, again)| {
        let inside = open.contains(&f);
        *again |= inside;
        if !inside {
            open.push(f);
        }
        inside
    });
    if open {
        return Generator { pinned: true, closes: false };
    }
    let (found, reads) = tracked(|| {
        flows.bodies.body(f);
        let found = crate::check_body(p, flows, &mut Shared::default(), f, body).generator;
        let alloc = p.lang.items.get(&sym::ALLOC).copied();
        let allocates = p.sig(f).needs.iter().any(|s| matches!(s.kind(), TyKind::Service(d, _) if Some(d) == alloc));
        Generator { closes: found.closes || allocates && dream_thir::cycles::names_itself(flows.bodies, f), ..found }
    });
    let sure = OPEN.with_borrow_mut(|(open, again)| {
        open.pop();
        *again &= !open.is_empty();
        !*again
    });
    if sure {
        flows.set_generator(f, found, reads);
    }
    found
}

impl Checker<'_> {
    pub fn can_move_running(&self, t: Ty) -> bool {
        !t.any(&mut |x| match x.kind() {
            TyKind::Opaque(f, args) => match self.p.sig(f).generator {
                Some(_) => {
                    let g = generator(self.p, self.flows, f);
                    g.pinned || g.closes
                }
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
    fn closes_itself(&self, t: Ty) -> bool {
        t.any(&mut |x| match x.kind() {
            TyKind::Opaque(f, args) => match self.p.sig(f).generator {
                Some(_) => generator(self.p, self.flows, f).closes,
                None => self.flows.bodies.hidden(f).is_none_or(|h| self.closes_itself(h.subst(args))),
            },
            _ => false,
        })
    }
    fn may_close(&self, t: Ty) -> bool {
        t.any(&mut |x| self.is_iterator_param(x)) || self.closes_itself(t)
    }
    fn waits_to_close(&self) -> bool {
        self.defers.iter().any(|d| match d.what {
            Late::Run(_) => true,
            Late::Close(l) => self.s.state.cells[l.0 as usize].started && self.closes_itself(self.b.locals[l].ty),
        }) || !self.provides.is_empty()
            || self.iterated.iter().any(|x| self.closes_itself(self.ty(x.iter)))
    }
    pub fn check_closed(&mut self, l: LocalId, span: Span) {
        let c = self.s.state.cells[l.0 as usize];
        let ty = self.b.locals[l].ty;
        if !c.started || !self.reach || c.poison == 0 && c.val.is_none() || !self.may_close(ty) {
            return;
        }
        if c.poison != 0 {
            return self.report_closed(self.b.locals[l].span, c.poison, span);
        }
        let after = self.locals.iter().position(|x| *x == l.0).map_or(&[][..], |i| &self.locals[i + 1..]);
        let views = c.val.all(&mut self.s.sets);
        let later = self.s.sets.get(views).iter().copied().find(|t| matches!(self.s.tokens.all[*t as usize], Token::Loan { root, .. } if after.contains(&root)));
        if let Some(token) = later {
            self.events.push(Event { death: Death::ScopeEnd, span, token, callee: DefId::NONE });
            self.report_closed(self.b.locals[l].span, self.events.len() as u32 - 1, span);
        }
    }
    pub fn check_replaced(&mut self, pl: &Place, t: Ty, span: Span) {
        if pl.root == NOWHERE || !self.reach || !self.is_body_local(pl.root) {
            return;
        }
        let c = self.s.state.cells[pl.root as usize];
        if c.started && c.poison != 0 && self.may_close(t) {
            self.report_closed(self.b.locals[LocalId(pl.root)].span, c.poison, span);
        }
    }
    pub fn check_iterated(&mut self, scope: usize, span: Span) {
        for k in (0..self.iterated.len()).rev() {
            let x = self.iterated[k];
            let poison = self.s.state.cells[x.cell as usize].poison;
            if x.scope as usize == scope && self.reach && poison != 0 && self.may_close(self.ty(x.iter)) {
                self.report_closed(self.span(x.iter), poison, span);
            }
        }
    }
    pub fn note_handed_out(&mut self, v: Val) {
        let cell = self.b.locals.len();
        let c = self.s.state.cells[cell];
        let v = Val { top: v.top, deep: v.deep, ..Val::NONE };
        let val = self.join(c.val, v);
        self.s.state.set(cell, Cell { val, ..c });
    }
    pub fn check_handed_out(&mut self) {
        if !self.reach || self.sig.is_none_or(|s| s.generator.is_none()) {
            return;
        }
        let cell = self.b.locals.len();
        let c = self.s.state.cells[cell];
        if c.poison != 0 {
            self.report_handed_out(c.poison);
            self.s.state.set(cell, Cell { poison: 0, ..c });
        }
    }
    pub fn note_suspension(&mut self) {
        self.closes = self.closes || self.waits_to_close();
        if self.pinned {
            return;
        }
        let views_own_frame = |c: &Self, set, holder: u32| {
            c.s.sets.get(set).iter().any(|t| match c.s.tokens.all[*t as usize] {
                Token::Loan { root, .. } => root != holder && !matches!(c.kind_of(root), Some(LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow)),
                _ => false,
            })
        };
        let handed_out = self.b.locals.len() as u32;
        let held = self.holders.iter().filter(|h| **h != handed_out).any(|h| {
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
