use crate::check::Checker;
use crate::keeps::Kept;
use crate::flow::{self, ALLOC, DEEP, Flow, Flows, MAX_PARAMS, OWNED, PLACE, Sink, TOP, callback_type, narrowed, source};
use crate::linear::is_by_hand;
use crate::props;
use crate::sets::Set;
use crate::state::Val;
use crate::token::{NOWHERE, Token};
use crate::unseen::{asks_every_body, bodies_of};
use crate::{Asks, Borrow};
use dream_base::par::par_map;
use dream_base::{FxHashSet, FxHashMap, Symbol};
use dream_thir::reads::{Read, Reads, What, replay, separately, tracked};
use dream_thir::*;
use std::cell::RefCell;

const GROWN: usize = 8;

#[derive(Clone, Copy, Default, PartialEq, Debug)]
pub struct Lent {
    pub of: [u32; 4],
}
impl Lent {
    pub const OPEN: Lent = Lent { of: [u32::MAX; 4] };
    fn one(slot: usize, i: usize) -> Lent {
        let mut of = [0; 4];
        of[slot] = 1 << i;
        Lent { of }
    }
    fn with(self, other: Lent) -> Lent {
        Lent { of: std::array::from_fn(|slot| self.of[slot] | other.of[slot]) }
    }
    fn without_itself(self) -> Lent {
        if self.of.iter().any(|s| s & 1 != 0) { Lent::OPEN } else { Lent { of: self.of.map(|s| s >> 1) } }
    }
}

#[derive(Clone, Copy, Default, PartialEq)]
pub struct Shown {
    pub result: u32,
    pub error: u32,
    pub fills_cells: bool,
    pub links: bool,
    pub mixes: bool,
    pub by_hand: bool,
    pub own: u32,
    pub lends: u32,
    pub grown: [u32; GROWN],
    pub lent: [Lent; GROWN],
    pub keeps: Kept,
    pub hands_on: u8,
}

const ALL: Shown = Shown { result: u32::MAX, error: u32::MAX, fills_cells: true, links: true, mixes: false, by_hand: false, own: 0, lends: u32::MAX, grown: [u32::MAX; GROWN], lent: [Lent::OPEN; GROWN], keeps: Kept::OPEN, hands_on: u8::MAX };

#[derive(Clone, Copy)]
pub enum Asked {
    ForItself,
    ToTell,
}
impl Asked {
    pub fn ask<R>(self, ask: impl FnOnce() -> R) -> R {
        match self {
            Asked::ForItself => ask(),
            Asked::ToTell => aside(ask),
        }
    }
}
fn is_told_to_tell() -> bool {
    ROUND.with_borrow(|r| !r.is_empty())
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Node {
    By(DefId),
    ByEach(DefId, Question),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Question {
    Links,
    LinksOfOurs,
    Mixes,
    MixesOfOurs,
    InItself,
    WhatItGives,
    Fills,
    Lends,
    Keeps,
    IsThere,
}
pub const QUESTIONS: usize = 10;

#[derive(Default)]
struct Round {
    open: Vec<(Node, usize)>,
    found: FxHashMap<Node, Shown>,
    seen: Vec<(Node, usize)>,
    back: FxHashMap<Node, usize>,
    has_grown: bool,
    rests_on: Option<usize>,
    assumed: usize,
}

thread_local! {
    static ROUND: RefCell<Round> = RefCell::default();
    static ASIDE: RefCell<Vec<Read>> = RefCell::default();
}

pub fn aside<R>(ask: impl FnOnce() -> R) -> R {
    let (found, reads) = separately(ask);
    ASIDE.with_borrow_mut(|a| a.extend_from_slice(&reads));
    found
}

impl Round {
    fn is_empty(&self) -> bool {
        self.open.is_empty()
    }
    fn met(&mut self, node: Node) -> Option<Shown> {
        let at = self.back.get(&node).copied()?;
        self.leads_back_to(at);
        self.assumed += 1;
        self.rests_on = Some(self.rests_on.map_or(at, |x| x.min(at)));
        Some(self.found[&node])
    }
    fn leads_back_to(&mut self, at: usize) {
        if let Some(o) = self.open.last_mut() {
            o.1 = o.1.min(at);
        }
    }
    fn start(&mut self, node: Node) {
        self.found.entry(node).or_default();
        self.back.insert(node, self.open.len());
        self.open.push((node, usize::MAX));
    }
    fn forget_from(&mut self, first: usize) -> Vec<(Node, usize)> {
        let gone = self.seen.split_off(first);
        gone.iter().for_each(|(node, _)| _ = self.back.remove(node));
        gone
    }
    fn note(&mut self, node: Node, shown: Shown) {
        let known = self.found.get_mut(&node).unwrap();
        self.has_grown |= shown.with(*known) != *known;
        *known = shown.with(*known);
    }
}

pub fn without_open_answers<R>(find: impl FnOnce() -> R) -> (R, bool) {
    let (before, depth) = ROUND.with_borrow_mut(|r| (r.rests_on.take(), r.open.len()));
    let found = find();
    let is_sure = ROUND.with_borrow_mut(|r| {
        let own = r.rests_on;
        r.rests_on = own.into_iter().chain(before).min();
        own.is_none_or(|at| at >= depth)
    });
    (found, is_sure)
}

impl Shown {
    pub fn puts_nothing_of(self, from: usize, into: usize) -> bool {
        self.grown.get(into).is_some_and(|all| all >> from & 1 == 0)
    }
    fn with(self, other: Shown) -> Shown {
        Shown { result: self.result | other.result, error: self.error | other.error, fills_cells: self.fills_cells || other.fills_cells, links: self.links || other.links, mixes: self.mixes || other.mixes, by_hand: self.by_hand || other.by_hand, own: self.own | other.own, lends: self.lends | other.lends, grown: std::array::from_fn(|i| self.grown[i] | other.grown[i]), lent: std::array::from_fn(|i| self.lent[i].with(other.lent[i])), keeps: self.keeps.with(other.keeps), hands_on: self.hands_on | other.hands_on }
    }
}

fn is_only_declared(p: &Program, def: DefId) -> bool {
    let parent = p.defs[def].parent;
    p.traits.contains_key(&parent) || p.services.contains_key(&parent) || Flows::contract(p, def).0 != def
}
pub fn tells_by_its_body(p: &Program, def: DefId) -> bool {
    !is_only_declared(p, def) && has_a_plain_body(p, def)
}
fn is_plain(s: &FnSig) -> bool {
    s.flavor == FnFlavor::Normal && s.has_body && !s.keeps
}
fn has_a_plain_body(p: &Program, def: DefId) -> bool {
    p.fns.get(&def).is_some_and(|s| s.generator.is_none() && is_plain(s))
}

fn kept_or_handed_on(p: &Program, def: DefId, body: &Body, followed: &[ExprId]) -> u32 {
    let sig = p.sig(def);
    let holds_code = |t: Ty| gives_what_it_makes(t, &sig.generics) || t.any(&mut |t| callback_type(t, &sig.generics).is_some());
    let holding = (0..body.params.len().min(sig.params.len()).min(Origin::MOST)).filter(|i| holds_code(sig.params[*i].ty)).fold(0u32, |a, i| a | 1 << i);
    if holding == 0 {
        return 0;
    }
    let at = |e: ExprId| match body.exprs[e].kind {
        ExprKind::Local(l) => body.params.iter().take(Origin::MOST).position(|q| *q == l).filter(|i| holding >> i & 1 != 0),
        _ => None,
    };
    let mut is_only_called: FxHashSet<ExprId> = FxHashSet::default();
    for x in &body.exprs.raw {
        if let ExprKind::Field(of, _) = x.kind && !holds_code(x.ty) {
            is_only_called.insert(held_in(body, of));
        }
        let ExprKind::Call { callee, args, fails, .. } = &x.kind else { continue };
        match callee {
            Callee::Value(f) => {
                let filled = body.args[*args].iter().filter(|a| a.mode == Mode::Mut).map(|a| body.exprs[a.value].ty);
                if !filled.chain([x.ty, *fails]).any(holds_code) {
                    is_only_called.insert(held_in(body, *f));
                }
            }
            Callee::Fn { def: d, .. } if *d == def => is_only_called.extend(body.args[*args].iter().enumerate().filter(|(i, a)| at(a.value) == Some(*i)).map(|(_, a)| a.value)),
            _ => {}
        }
    }
    let others = (0..body.exprs.len()).map(|e| ExprId(e as u32)).filter(|e| !is_only_called.contains(e) && !followed.contains(e));
    others.filter_map(at).fold(0, |a, i| a | 1 << i)
}
fn held_in(body: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) = body.exprs[e].kind {
        e = x;
    }
    e
}
fn gives_what_it_makes(t: Ty, own: &Generics) -> bool {
    callback_type(t, own).is_some() || t.any(&mut |t| matches!(t.kind(), TyKind::Fn(_) | TyKind::Any(_) | TyKind::Opaque(..) | TyKind::Closure(..)))
}
fn left_open(p: &Program, def: DefId, body: &Body, followed: &[ExprId]) -> Shown {
    let sig = p.sig(def);
    let by_hand = is_by_hand(p, def, body);
    let hides_the_result = by_hand || sig.ret.has(flags::OPAQUE | flags::CLOSURE);
    let of_callbacks = sig.params.iter().enumerate().take(Origin::MOST).filter(|(_, q)| gives_what_it_makes(q.ty, &sig.generics)).fold(0, |a, (i, _)| a | 1 << i);
    let kept = kept_or_handed_on(p, def, body, followed);
    let lent = |i: usize| if by_hand || kept >> i & 1 != 0 { Lent::OPEN } else { Lent::default() };
    Shown { result: if hides_the_result { ALL.result } else { of_callbacks }, error: of_callbacks, fills_cells: by_hand, links: false, mixes: false, by_hand, own: 0, lends: if by_hand { u32::MAX } else { kept_or_handed_on(p, def, body, &[]) }, grown: [if by_hand { u32::MAX } else { of_callbacks }; GROWN], lent: std::array::from_fn(lent), keeps: Kept::default(), hands_on: 0 }
}

const BY_HAND: u32 = 1;
const FILLS_CELLS: u32 = 2;
const LINKS: u32 = 4;
const MIXES: u32 = 8;
const OWN: u32 = 4;

fn known_of_std(p: &Program, def: DefId) -> Option<Shown> {
    let all = &p.library.shown;
    let [result, error, k] = all[all.binary_search_by_key(&def, |x| x.0).ok()?].1;
    Some(Shown { result, error, fills_cells: k & FILLS_CELLS != 0, links: k & LINKS != 0, mixes: k & MIXES != 0, by_hand: k & BY_HAND != 0, own: k >> OWN, lends: u32::MAX, grown: ALL.grown, lent: ALL.lent, keeps: Kept::default(), hands_on: 0 })
}

pub fn shown_by_std(p: &Program) -> Vec<(DefId, [u32; 3])> {
    let borrow = Borrow::new(p);
    let mut all: Vec<DefId> = p.fns.keys().copied().filter(|d| p.is_std(*d) && tells_by_its_body(p, *d)).collect();
    all.sort_unstable();
    par_map(all.len(), 16, |i| borrow.flows.shown_by(p, all[i]));
    let rests_on_std = |r: &Read| matches!(r.what(), What::Body(d) | What::Summary(d) if p.is_std(d));
    let found = all.into_iter().filter_map(|d| {
        let (Shown { result, error, fills_cells, links, mixes, by_hand, own, .. }, reads) = borrow.flows.shown.get(d.0 as usize)?;
        let k = if *fills_cells { FILLS_CELLS } else { 0 } | if *links { LINKS } else { 0 } | if *mixes { MIXES } else { 0 } | if *by_hand { BY_HAND } else { 0 } | *own << OWN;
        reads.iter().all(rests_on_std).then_some((d, [*result, *error, k]))
    });
    found.collect()
}

impl Flows<'_> {
    fn lent_by(&self, p: &Program, def: DefId) -> u32 {
        if is_only_declared(p, def) || !p.fns.get(&def).is_some_and(is_plain) { u32::MAX } else { self.shown_in_its_body(p, def).lends }
    }
    fn lent_in_its_body(&self, p: &Program, def: DefId, i: usize) -> Lent {
        if i >= GROWN || !has_a_plain_body(p, def) { Lent::OPEN } else { self.shown_in_its_body(p, def).lent[i] }
    }
    pub fn shown_by(&self, p: &Program, def: DefId) -> Shown {
        if tells_by_its_body(p, def) { self.shown_in_its_body(p, def) } else { ALL }
    }
    fn kept_by_a_constant(&self, p: &Program, def: DefId) -> Kept {
        if let Some(known) = self.shown(def) {
            return known.keeps;
        }
        if let Some(assumed) = ROUND.with_borrow_mut(|r| r.met(Node::By(def))) {
            return assumed.keeps;
        }
        let find = || {
            let given = if p.traits.contains_key(&p.defs[def].parent) { bodies_of(p, def, None) } else { vec![] };
            let is_kept = given.into_iter().any(|d| d != def && !self.kept_by_a_constant(p, d).is_none());
            let own = self.bodies.body(def).map(|body| self.apart(|s| crate::check_with(p, self, s, def, body, Asks { cells: true, ..Asks::default() })).shown.keeps);
            Shown { keeps: own.unwrap_or_default().with(if is_kept { Kept::OPEN } else { Kept::default() }), ..Shown::default() }
        };
        self.settled(Node::By(def), find, |_, _| {}).keeps
    }
    pub fn kept_by(&self, p: &Program, def: DefId) -> (Kept, u8) {
        if p.consts.contains_key(&def) {
            return (self.kept_by_a_constant(p, def), 0);
        }
        let Shown { keeps, hands_on, .. } = if p.fns.get(&def).is_some_and(is_plain) { self.shown_in_its_body(p, def) } else { ALL };
        (if keeps.is_open && !crate::keeps::may_give_out(p, def) { Kept::default() } else { keeps }, hands_on)
    }
    pub fn links_by_its_body(&self, p: &Program, def: DefId) -> bool {
        if !p.sig(def).has_body {
            return false;
        }
        let shown = if p.fns.get(&def).is_some_and(is_plain) { self.shown_in_its_body(p, def) } else { ALL };
        shown.links && !shown.by_hand
    }
    fn fills_by_its_body(&self, p: &Program, def: DefId) -> bool {
        p.sig(def).has_body && if p.fns.get(&def).is_some_and(is_plain) { self.shown_in_its_body(p, def).fills_cells } else { true }
    }
    pub fn mixes_by_its_body(&self, p: &Program, def: DefId) -> bool {
        p.fns.get(&def).is_some_and(|s| s.has_body && !s.generics.params.is_empty() && is_plain(s)) && {
            let shown = self.shown_in_its_body(p, def);
            shown.mixes && !shown.by_hand
        }
    }
    pub fn links_in_itself(&self, p: &Program, def: DefId) -> u32 {
        if p.sig(def).has_body && p.fns.get(&def).is_some_and(is_plain) { self.shown_in_its_body(p, def).own } else { 0 }
    }
    pub fn links_what_it_gives(&self, p: &Program, def: DefId) -> u32 {
        if !p.sig(def).has_body {
            return 0;
        }
        let taken = p.sig(def).params.iter().enumerate().take(28).filter(|(_, q)| q.mode == Mode::Mut).fold(0, |a, (i, _)| a | 1 << i);
        if taken == 0 {
            return 0;
        }
        taken & if p.fns.get(&def).is_some_and(is_plain) { self.shown_in_its_body(p, def).own } else { u32::MAX }
    }
    fn shown_in_its_body(&self, p: &Program, def: DefId) -> Shown {
        if let Some(known) = self.shown(def).or_else(|| known_of_std(p, def)) {
            return known;
        }
        if let Some(assumed) = ROUND.with_borrow_mut(|r| r.met(Node::By(def))) {
            return assumed;
        }
        let Some(body) = self.bodies.body(def).filter(|b| p.is_std(def) || !is_by_hand(p, def, b)) else { return if p.left_out.contains(&def) { Shown::default() } else { ALL } };
        let look = RefCell::new(None);
        let find = || {
            let seen = self.apart(|s| crate::check_with(p, self, s, def, body, Asks { cells: true, ..Asks::default() }));
            let found = seen.shown.with(left_open(p, def, body, &seen.followed));
            look.replace(Some(seen));
            found
        };
        self.settled(Node::By(def), find, |look_is_whole, reads| {
            if let Some(look) = look.take().filter(|look| look_is_whole && !look.knows_more) {
                self.keep_look(def, look, reads);
            }
        })
    }
    fn settled(&self, node: Node, mut find: impl FnMut() -> Shown, keep: impl FnOnce(bool, Reads)) -> Shown {
        let (at, first, assumed) = ROUND.with_borrow_mut(|r| {
            r.start(node);
            (r.open.len() - 1, r.seen.len(), r.assumed)
        });
        let around = ASIDE.take();
        let (leads_out, reads) = tracked(|| {
            if let Node::By(def) = node {
                self.bodies.body(def);
            }
            loop {
                let had_grown = ROUND.with_borrow_mut(|r| std::mem::take(&mut r.has_grown));
                let found = find();
                let back = ROUND.with_borrow_mut(|r| {
                    r.note(node, found);
                    let back = r.open[at].1;
                    let is_settled = back != at || !r.has_grown;
                    if !is_settled {
                        r.forget_from(first);
                    }
                    r.has_grown |= had_grown;
                    is_settled.then_some(back)
                });
                if let Some(back) = back {
                    return back < at;
                }
            }
        });
        let aside = ASIDE.replace(around);
        let (_, all) = tracked(|| {
            replay(&reads);
            replay(&aside);
        });
        keep(ROUND.with_borrow(|r| r.assumed == assumed), reads);
        let reads = all;
        ROUND.with_borrow_mut(|r| {
            let (_, back) = r.open.pop().unwrap();
            let shown = r.found[&node];
            if leads_out {
                r.back.insert(node, back);
                r.seen.push((node, back));
                r.leads_back_to(back);
                return shown;
            }
            for (member, _) in r.forget_from(first) {
                self.set_node(member, r.found.remove(&member).unwrap(), reads.clone());
            }
            r.back.remove(&node);
            r.found.remove(&node);
            if r.open.is_empty() {
                r.found.clear();
            }
            self.set_node(node, shown, reads);
            shown
        })
    }
    fn set_node(&self, node: Node, shown: Shown, reads: Reads) {
        match node {
            Node::By(def) => self.set_shown(def, shown, reads),
            Node::ByEach(method, asked) => self.set_shown_by_each(method, asked, shown, reads),
        }
    }
    fn shown_by_one(&self, p: &Program, method: DefId, d: DefId, asked: Question) -> Shown {
        let of = Shown::default();
        match asked {
            Question::Links => Shown { links: self.links_by_its_body(p, d), ..of },
            Question::LinksOfOurs => Shown { links: !p.is_std(d) && self.links_by_its_body(p, d), ..of },
            Question::Mixes => Shown { mixes: self.mixes_by_its_body(p, d), ..of },
            Question::MixesOfOurs => Shown { mixes: !p.is_std(d) && self.mixes_by_its_body(p, d), ..of },
            Question::InItself => Shown { own: self.links_in_itself(p, d), ..of },
            Question::WhatItGives => Shown { own: self.links_what_it_gives(p, d), ..of },
            Question::Fills => Shown { fills_cells: self.fills_by_its_body(p, d), ..of },
            Question::IsThere => Shown { links: !p.is_std(d) && p.sig(d).has_body, ..of },
            Question::Keeps if p.is_std(d) || !p.sig(d).has_body => of,
            Question::Keeps => {
                let keeps = self.kept_if_it_may_fill(p, d);
                let is_one = !keeps.is_none() && !keeps.is_open;
                Shown { keeps: if is_one { Kept::only(&[Ty::UNIT]) } else { keeps }, ..of }
            }
            Question::Lends => {
                let asks_for_itself = p.services.contains_key(&p.defs[method].parent) && p.sig(d).has_self && !p.sig(method).has_self;
                let of_a_body = |i: usize| match asks_for_itself {
                    true => self.lent_in_its_body(p, d, i + 1).without_itself(),
                    false => self.lent_in_its_body(p, d, i),
                };
                Shown { lent: std::array::from_fn(of_a_body), ..of }
            }
        }
    }
    fn shown_by_all(&self, p: &Program, method: DefId, of: Option<Ty>, asked: Question) -> Shown {
        let is_declared = |d: DefId| p.traits.contains_key(&p.defs[d].parent) || p.services.contains_key(&p.defs[d].parent);
        let mut found = Shown::default();
        let mut has_one = false;
        for d in bodies_of(p, method, of) {
            if asked == Question::Lends && !p.sig(d).has_body && is_declared(d) {
                continue;
            }
            has_one = true;
            found = found.with(self.shown_by_one(p, method, d, asked));
            if found.links || found.mixes || found.fills_cells || found.keeps.is_open {
                break;
            }
        }
        match asked {
            Question::Lends if !has_one => Shown { lent: [Lent::OPEN; GROWN], ..found },
            Question::Fills if !has_one => Shown { fills_cells: true, ..found },
            _ => found,
        }
    }
    pub fn shown_by_its_bodies(&self, p: &Program, method: DefId, of: Option<Ty>, asked: Question) -> Shown {
        if of.is_some_and(|t| !asks_every_body(p, t)) {
            return self.shown_by_all(p, method, of, asked);
        }
        if let Some(known) = self.known_by_each(method, asked) {
            return known;
        }
        let node = Node::ByEach(method, asked);
        if let Some(assumed) = ROUND.with_borrow_mut(|r| r.met(node)) {
            return assumed;
        }
        self.settled(node, || self.shown_by_all(p, method, None, asked), |_, _| {})
    }
}

impl Checker<'_> {
    pub fn note_shown(&mut self, v: Val, failing: bool) {
        if v.top.is_empty() && v.deep.is_empty() {
            return;
        }
        let found = self.shown_in([v.top, v.deep]);
        *(if failing { &mut self.shown.error } else { &mut self.shown.result }) |= found;
    }
    fn dies_here(&self, t: u32) -> bool {
        matches!(self.s.tokens.all[t as usize], Token::Loan { root, .. } if self.is_of_this_body(root))
    }
    fn is_of_this_body(&self, root: u32) -> bool {
        root != NOWHERE && ((root as usize) >= self.b.locals.len() || self.param_index(LocalId(root)).is_none())
    }
    pub fn may_fill_cells(&mut self, callee: Callee) -> bool {
        !matches!(callee, Callee::Fn { def, .. } if !self.flows.shown_by(self.p, def).fills_cells)
    }
    pub fn may_fill_cells_by_its_bodies(&mut self, callee: Callee) -> bool {
        let (method, of) = match callee {
            Callee::Trait { method, self_ty, .. } => (method, Some(self_ty)),
            Callee::Service { method, .. } => (method, None),
            _ => return self.may_fill_cells(callee),
        };
        self.flows.shown_by_its_bodies(self.p, method, of, Question::Fills).fills_cells
    }
    pub fn fills_cells_on_its_own(&mut self, callee: Callee) -> bool {
        matches!(callee, Callee::Fn { def, .. } if { let shown = self.flows.shown_by(self.p, def); shown.fills_cells && !shown.by_hand })
    }
    pub fn note_grown(&mut self, own: usize, v: Val) {
        if !self.tells_cells || own >= GROWN || v.owned.is_empty() && v.top.is_empty() && v.deep.is_empty() {
            return;
        }
        let set = [v.top, v.deep, v.owned];
        let is_borrowed = |t: &u32| matches!(self.s.tokens.all[*t as usize], Token::Loan { root, .. } if self.is_body_local(root) && self.kind_of(root) == Some(LocalKind::MutBorrow));
        let is_open = set.iter().any(|s| self.s.sets.get(*s).iter().any(is_borrowed));
        self.shown.grown[own] |= if is_open { u32::MAX } else { self.shown_in([v.top, v.deep]) | self.shown_in([v.owned, Set::EMPTY]) & !Origin::ALLOC };
    }
    fn shown_in(&self, set: [Set; 2]) -> u32 {
        let of_params = (0..self.b.params.len().min(Origin::MOST)).map(|i| 1 << i).filter(|from| self.unlisted(set, !from).is_some());
        of_params.fold(if set.into_iter().any(|s| self.has_memory_of_a_handler(s)) { Origin::ALLOC } else { 0 }, |a, from| a | from)
    }
    fn has_memory_of_a_handler(&self, set: Set) -> bool {
        self.s.sets.get(set).iter().any(|t| matches!(self.s.tokens.all[*t as usize], Token::Caller { .. } | Token::Region { .. }))
    }
    pub fn brings_what_may_end(&self, v: Val, i: usize) -> Option<Asked> {
        let own = self.pending[i].val;
        let says_from = self.flow.is_some_and(|f| !f.from.is_empty());
        let is_allocs = |t: u32| matches!(self.s.tokens.all[t as usize], Token::Caller { .. } | Token::Region { .. });
        let brings = |of_allocs: bool| {
            let any = |(new, known): (Set, Set)| self.s.sets.get(new).iter().any(|t| !self.s.sets.get(known).contains(t) && (of_allocs || !is_allocs(*t)));
            [(v.owned, own.owned), (v.top, own.top), (v.deep, own.deep)].into_iter().any(any)
        };
        if brings(says_from) { Some(Asked::ForItself) } else { Some(Asked::ToTell).filter(|_| is_told_to_tell() && brings(true)) }
    }
    pub fn only_what_its_body_puts_in(&mut self, callee: Callee, contract: &Flow, sink: Sink, first: usize, i: usize, asked: Asked) -> Sink {
        let Callee::Fn { def, .. } = callee else { return sink };
        let others = !(source(i.min(MAX_PARAMS), OWNED) | source(i.min(MAX_PARAMS), TOP) | source(i.min(MAX_PARAMS), DEEP) | source(i.min(MAX_PARAMS), PLACE));
        let is_told = i >= GROWN || contract.sources(i as u32).is_some() || (sink[OWNED] & !ALLOC | sink[TOP] | sink[DEEP]) & others == 0 || self.p.is_std(def);
        if is_told || (first..self.pending.len()).any(|k| self.props(self.pending[k].ty) & (props::REFS | props::CHANNELS | props::LINKS) != 0) {
            return sink;
        }
        let shown = asked.ask(|| self.flows.shown_by(self.p, def)).grown[i];
        if shown == u32::MAX {
            return sink;
        }
        let [_, top, deep] = narrowed(sink, shown | 1 << i, false, 0);
        let found = contract.with_what_goes_in([sink[OWNED] & !flow::sources_of(!(shown | 1 << i)), top, deep]);
        self.knows_more_to_tell |= matches!(asked, Asked::ToTell) && found != sink;
        found
    }
    pub fn note_lent_to_callback(&mut self, f: ExprId, first: usize) {
        let ExprKind::Local(l) = self.b.exprs[held_in(self.b, f)].kind else { return };
        let Some(i) = self.param_index(l).filter(|i| self.tells_cells && self.reach && *i < Origin::MOST) else { return };
        let lends = |c: &mut Self, op: &crate::check::Operand| op.sliced || c.props(op.ty) & (crate::props::V0 | crate::props::V1) != 0;
        let mut lent = vec![];
        for op in self.pending[first..].to_vec() {
            if lends(self, &op) {
                lent.extend([TOP, DEEP, PLACE].map(|slot| self.slot(&op, slot, false, false)));
            }
        }
        let is_given = |t: &u32| match self.s.tokens.all[*t as usize] {
            Token::Param { local, slot } => self.param_index(local).is_some() && (matches!(slot as usize, TOP | DEEP) || self.is_a_place_of_the_caller(local.0)),
            Token::Loan { root, .. } => self.is_a_place_of_the_caller(root),
            Token::Caller { .. } | Token::Behind { .. } => true,
            Token::Region { .. } => false,
        };
        let is_all_given = lent.into_iter().all(|s| self.s.sets.get(s).iter().all(is_given));
        if !is_all_given {
            self.shown.lends |= 1 << i;
        }
    }
    pub fn lent_by_its_bodies(&self, callee: Callee, i: usize) -> Lent {
        let (method, of) = match callee {
            Callee::Fn { def, .. } => return self.flows.lent_in_its_body(self.p, def, i),
            Callee::Trait { method, self_ty, .. } => (method, Some(self_ty)),
            Callee::Service { method, .. } => (method, None),
            Callee::Value(_) => return Lent::OPEN,
        };
        if i >= GROWN { Lent::OPEN } else { self.flows.shown_by_its_bodies(self.p, method, of, Question::Lends).lent[i] }
    }
    pub fn note_given_to_callback(&mut self, l: LocalId, sets: [Set; 3]) {
        let Some(i) = self.param_index(l).filter(|i| self.tells_cells && self.reach && *i < GROWN) else { return };
        let mut all = self.shown.lent[i];
        let tokens: Vec<(usize, u32)> = sets.into_iter().enumerate().flat_map(|(slot, s)| self.s.sets.get(s).iter().map(move |t| (slot, *t))).collect();
        for (slot, t) in tokens {
            all = all.with(self.lent_of_the_callers(t, slot == OWNED));
        }
        self.shown.lent[i] = all;
    }
    fn lent_of_the_callers(&mut self, t: u32, is_owned: bool) -> Lent {
        const OF_CELLS: u32 = props::REFS | props::CHANNELS | props::LINKS;
        let (local, slot) = match self.s.tokens.all[t as usize] {
            Token::Param { local, slot } => (local, if slot as usize == OWNED && !is_owned { PLACE } else { slot as usize }),
            Token::Loan { root, .. } if self.is_body_local(root) => (LocalId(root), PLACE),
            _ => return Lent::OPEN,
        };
        let Some(i) = self.param_index(local).filter(|i| *i < Origin::MOST) else { return Lent::OPEN };
        let ty = self.b.locals[local].ty;
        let is_kept_as_it_is = !matches!(self.kind_of(local.0), Some(LocalKind::Param(Mode::Mut))) && self.props(ty) & OF_CELLS == 0;
        let own = Generics::default();
        if !is_kept_as_it_is || gives_what_it_makes(ty, self.sig.map_or(&own, |s| &s.generics)) {
            return Lent::OPEN;
        }
        match slot {
            PLACE if !self.is_a_place_of_the_caller(local.0) || !self.lends(ty) => Lent::OPEN,
            TOP | DEEP if self.props(ty) & props::GENERIC != 0 => Lent::one(TOP, i).with(Lent::one(DEEP, i)),
            _ => Lent::one(slot, i),
        }
    }
    fn is_a_place_of_the_caller(&self, root: u32) -> bool {
        let i = if self.is_body_local(root) { self.param_index(LocalId(root)) } else { None };
        i.is_some_and(|i| matches!(self.kind_of(root), Some(LocalKind::Param(Mode::Read | Mode::Mut))) && !self.ends_with_the_iterator(i))
    }
    pub fn lends_of_its_own(&mut self, callee: Callee, i: usize, first: usize) -> bool {
        let Callee::Fn { def, .. } = callee else { return true };
        let asked = self.is_asked(first).unwrap_or(Asked::ForItself);
        let lends = i >= Origin::MOST || self.p.is_std(def) || asked.ask(|| self.flows.lent_by(self.p, def)) >> i & 1 != 0;
        self.knows_more_to_tell |= matches!(asked, Asked::ToTell) && !lends;
        lends
    }
    fn is_asked(&self, first: usize) -> Option<Asked> {
        let dies = |s: Set| self.s.sets.get(s).iter().any(|t| self.dies_here(*t));
        let lies_here = |op: &crate::check::Operand| op.place.is_some_and(|pl| self.is_of_this_body(pl.root) || dies(pl.lent)) || dies(op.val.top) || dies(op.val.deep);
        let is_for_itself = self.flow.is_some_and(|f| !f.from.is_empty()) || self.pending[first..].iter().any(lies_here);
        if is_for_itself { Some(Asked::ForItself) } else { Some(Asked::ToTell).filter(|_| is_told_to_tell()) }
    }
    pub fn only_what_its_body_shows(&mut self, callee: Callee, contract: &Flow, first: usize, failing: bool) -> Option<Sink> {
        let Callee::Fn { def, .. } = callee else { return None };
        let (into, declared) = if failing { (Origin::ERROR, contract.error) } else { (Origin::RESULT, contract.result) };
        if contract.sources(into).is_some() || !failing && (self.p.is_std(def) && !self.p.is_std(self.def) || contract.views_from(into) == 0) {
            return None;
        }
        let asked = self.is_asked(first)?;
        let shown = asked.ask(|| self.flows.shown_by(self.p, def));
        let shown = if failing { shown.error } else { shown.result };
        if shown == u32::MAX {
            return None;
        }
        let found = contract.with_what_goes_in(narrowed(declared, shown, false, 0));
        self.knows_more_to_tell |= matches!(asked, Asked::ToTell) && found != declared;
        Some(found)
    }
}

pub fn names_shown(p: &Program, flows: &Flows, props: &mut crate::props::Props, def: DefId, into: u32) -> Vec<Symbol> {
    let contract = flows.of(p, props, def);
    let declared = contract.views_from(into);
    if contract.sources(into).is_some() || declared == 0 {
        return vec![];
    }
    let shown = flows.shown_by(p, def);
    let shown = declared & if into == Origin::ERROR { shown.error } else { shown.result };
    p.sig(def).params.iter().enumerate().take(Origin::MOST).filter(|(i, _)| shown >> i & 1 != 0).map(|(_, q)| q.name).collect()
}
