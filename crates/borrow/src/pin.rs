use crate::call::is_iterator;
use crate::check::{Checker, Late, Place, Shared};
use crate::state::{Cell, Val};
use crate::flow::Flows;
use crate::token::{Death, Event, NOWHERE, Token};
use dream_base::{Diag, Span, sym};
use dream_thir::reads::tracked;
use dream_thir::*;
use std::cell::RefCell;

thread_local! {
    static OPEN: RefCell<(Vec<DefId>, bool)> = const { RefCell::new((vec![], false)) };
}

const MOST_STEPS: u32 = 16;

#[derive(Clone, Copy)]
pub struct Generator {
    pub pinned: bool,
    pub closes: bool,
    pub is_open: bool,
    pub lent: u32,
    pub asks: Tys,
}
impl Default for Generator {
    fn default() -> Generator {
        Generator { pinned: false, closes: false, is_open: false, lent: 0, asks: &[] }
    }
}

enum Held {
    Made(DefId, Tys),
    Unknown(Ty),
}

pub fn generator(p: &Program, flows: &Flows<'_>, f: DefId) -> Generator {
    if let Some(known) = flows.generator(f) {
        return known;
    }
    let Some(body) = flows.bodies.body(f) else { return Generator { pinned: true, closes: true, ..Generator::default() } };
    let open = OPEN.with_borrow_mut(|(open, again)| {
        let inside = open.contains(&f);
        *again |= inside;
        if !inside {
            open.push(f);
        }
        inside
    });
    if open {
        return Generator { pinned: true, is_open: true, ..Generator::default() };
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

pub struct Pins<'a> {
    pub p: &'a Program,
    pub flows: &'a Flows<'a>,
    pub generics: Option<&'a Generics>,
}
impl Pins<'_> {
    pub fn can_move_running(&self, t: Ty) -> bool {
        self.moves_after(t, MOST_STEPS)
    }
    fn moves_after(&self, t: Ty, steps: u32) -> bool {
        steps > 0
            && !self.any_iterator(t, steps, &mut |held| match held {
                Held::Made(f, args) => {
                    let g = generator(self.p, self.flows, f);
                    g.pinned || g.closes || self.takes_running(f, args, steps) || args_lent(g, args).any(|a| !is_a_value(a)) || g.asks.iter().any(|a| !self.moves_after(a.subst(args), steps - 1))
                }
                Held::Unknown(x) => matches!(x.kind(), TyKind::Opaque(..)) || self.is_iterator_param(x),
            })
    }
    fn takes_running(&self, f: DefId, args: Tys, steps: u32) -> bool {
        let generics = &self.p.sig(f).generics;
        generics.params.iter().zip(args).enumerate().any(|(i, (q, a))| !is_iterator(self.p, generics, Ty::param(i as u32, q.name)) && !self.moves_after(*a, steps - 1))
    }
    fn any_iterator(&self, t: Ty, steps: u32, is: &mut dyn FnMut(Held) -> bool) -> bool {
        t.any(&mut |x| match x.kind() {
            TyKind::Opaque(f, args) => {
                let is_promised = self.p.traits.contains_key(&self.p.defs[f].parent);
                let found = if is_promised { dream_sema::resolve::resolve_method(self.p, f, args) } else { Some((f, args)) };
                let Some((made, given)) = found else { return is(Held::Unknown(x)) };
                if self.p.sig(made).generator.is_some() {
                    return is(Held::Made(made, given));
                }
                let hidden = if made == f { self.flows.bodies.hidden(f) } else { Some(self.p.sig(made).ret) };
                match hidden.filter(|_| steps > 0) {
                    Some(h) => self.any_iterator(h.subst(given), steps - 1, is),
                    None => is(Held::Unknown(x)),
                }
            }
            TyKind::Assoc { .. } => match dream_sema::resolve::normalize(self.p, x) {
                known if known != x && steps > 0 => self.any_iterator(known, steps - 1, is),
                _ => is(Held::Unknown(x)),
            },
            TyKind::Param(..) => is(Held::Unknown(x)),
            _ => false,
        })
    }
    fn is_iterator_param(&self, t: Ty) -> bool {
        self.generics.is_some_and(|g| is_iterator(self.p, g, t))
    }
}

impl Checker<'_> {
    fn pins(&self) -> Pins<'_> {
        Pins { p: self.p, flows: self.flows, generics: self.sig.map(|s| &s.generics) }
    }
    pub fn can_move_running(&self, t: Ty) -> bool {
        self.pins().can_move_running(t)
    }
    fn any_iterator(&self, t: Ty, steps: u32, is: &mut dyn FnMut(Held) -> bool) -> bool {
        self.pins().any_iterator(t, steps, is)
    }
    pub fn is_iterator_param(&self, t: Ty) -> bool {
        self.sig.is_some_and(|sig| self.is_iterator(&sig.generics, t))
    }
    pub fn closes_itself(&self, t: Ty) -> bool {
        self.closes_after(t, true, MOST_STEPS)
    }
    fn closes_after(&self, t: Ty, unless_known: bool, steps: u32) -> bool {
        steps == 0
            || self.any_iterator(t, steps, &mut |held| match held {
                Held::Made(f, args) => {
                    let g = generator(self.p, self.flows, f);
                    g.closes || g.asks.iter().any(|a| self.closes_after(a.subst(args), unless_known, steps - 1))
                }
                Held::Unknown(x) => unless_known && matches!(x.kind(), TyKind::Opaque(..)),
            })
    }
    pub fn check_errors_are_here(&mut self, value: ExprId, handler: &str, at: Span) {
        let fails = |f: DefId| !self.p.sig(f).fails.is_empty();
        let fails_later = self.any_iterator(self.ty(value), MOST_STEPS, &mut |held| match held {
            Held::Made(f, _) => fails(f),
            Held::Unknown(x) => match x.kind() {
                TyKind::Opaque(f, _) => fails(f),
                _ => self.is_iterator_param(x),
            },
        });
        if fails_later {
            let d = Diag::error("E0304", at, format!("an iterator may fail while it runs, after `{handler}` has looked at it"));
            self.report(d.note("pass its errors on with `?`, and handle them where the whole loop is called: `(|| { for x in items()? { .. } })() catch { .. }`"));
        }
    }
    fn note_running(&mut self, t: Ty, steps: u32) {
        let mut inside = vec![];
        self.any_iterator(t, steps, &mut |held| {
            inside.push(held);
            false
        });
        for held in inside {
            match held {
                Held::Made(f, args) => {
                    let g = generator(self.p, self.flows, f);
                    self.pinned |= g.pinned && !g.is_open || steps == 0;
                    for a in args_lent(g, args) {
                        self.note_lent(a);
                    }
                    if steps > 0 {
                        g.asks.iter().for_each(|a| self.note_running(a.subst(args), steps - 1));
                    }
                }
                Held::Unknown(x) if matches!(x.kind(), TyKind::Opaque(..)) || !matches!(x.kind(), TyKind::Param(..)) && self.is_iterator_param(x) => {
                    if !self.asks.contains(&x) {
                        self.asks.push(x);
                    }
                }
                Held::Unknown(_) => {}
            }
        }
    }
    fn note_lent(&mut self, t: Ty) {
        match t.kind() {
            TyKind::Param(i, _) if i < 32 => self.generics_lent |= 1 << i,
            _ => self.pinned |= !is_a_value(t),
        }
    }
    fn may_close(&self, t: Ty) -> bool {
        t.any(&mut |x| self.is_iterator_param(x)) || self.closes_itself(t)
    }
    fn waits_to_close(&self) -> bool {
        self.defers.iter().any(|d| match d.what {
            Late::Run(_) => true,
            Late::Close(l) => self.s.state.cells[l.0 as usize].started && self.closes_after(self.b.locals[l].ty, false, MOST_STEPS),
        }) || !self.provides.is_empty()
            || self.iterated.iter().any(|x| self.closes_after(self.ty(x.iter), false, MOST_STEPS))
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
            self.events.push(Event { death: Death::ScopeEnd, span, token, callee: DefId::NONE, in_content: false, of_a_part: false });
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
        let started = self.locals.iter().filter_map(|l| self.b.locals.raw.get(*l as usize).filter(|_| self.s.state.cells[*l as usize].started)).map(|l| l.ty);
        let running: Vec<Ty> = self.iterated.iter().map(|x| self.ty(x.iter)).chain(started).collect();
        for t in running {
            self.note_running(t, MOST_STEPS);
        }
        if self.pinned {
            return;
        }
        let views_own_frame = |c: &mut Self, set, holder: u32| {
            for i in 0..c.s.sets.get(set).len() {
                let t = c.s.sets.get(set)[i];
                if let Token::Loan { root, .. } = c.s.tokens.all[t as usize]
                    && root != holder
                    && !matches!(c.kind_of(root), Some(LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow))
                {
                    match c.b.locals.raw.get(root as usize).filter(|l| !l.mutable).map(|l| l.ty) {
                        Some(t) if matches!(t.kind(), TyKind::Param(..)) => c.note_lent(t),
                        _ => return true,
                    }
                }
            }
            false
        };
        let handed_out = self.b.locals.len() as u32;
        let mut held = false;
        for h in self.holders.clone().into_iter().filter(|h| *h != handed_out) {
            let c = self.s.state.cells[h as usize];
            held |= c.poison == 0 && [c.place, c.val.top, c.val.deep].into_iter().any(|s| views_own_frame(self, s, h));
        }
        let in_own_frame = |c: &Self, root: u32| root != NOWHERE && !matches!(c.kind_of(root), Some(LocalKind::Param(Mode::Mut) | LocalKind::MutBorrow | LocalKind::Borrow));
        let mut waiting = false;
        for op in self.pending.clone() {
            waiting |= [op.val.top, op.val.deep].into_iter().any(|s| views_own_frame(self, s, NOWHERE)) || op.place.is_some_and(|p| views_own_frame(self, p.lent, NOWHERE) || in_own_frame(self, p.root));
        }
        self.pinned |= held || waiting;
    }
}

fn args_lent(g: Generator, args: Tys) -> impl Iterator<Item = Ty> {
    (0..32).filter(move |i| g.lent >> i & 1 != 0).filter_map(|i| args.get(i as usize).copied())
}
fn is_a_value(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Str | TyKind::Slice(_) | TyKind::View(_))
}
