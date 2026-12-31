use crate::apart::Touched;
use crate::behind::Behind;
use crate::beside::Given;
use crate::call::{Entered, Keepers};
use crate::flow::{self, Flow, Flows, Sources};
use crate::path::{Path, Step};
use crate::props::{self, LENDS, Props, is_scalar};
use crate::regions::{EndsWith, Leaving};
use crate::runs::once_params;
use crate::sets::{Set, Sets};
use crate::keeps::Kept;
use crate::shown::Shown;
use crate::state::{Cell, Delta, Mark, State, Val};
use crate::token::{Death, Event, Gone, ITSELF, NOWHERE, Token, Tokens};
use dream_base::{BitSet, Diag, FxHashMap, FxHashSet, List, Span};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    Read,
    Write,
    Borrow,
    Move,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reach {
    Owned,
    Shared,
    Exclusive,
}

#[derive(Clone, Copy)]
pub enum Lasting {
    Field(dream_sema::owned::Field),
    Param { of: DefId, index: usize, ty: Ty },
}
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub root: u32,
    pub path: Path,
    pub skipped: Option<u64>,
    pub lent: Set,
    pub val: Val,
    pub reach: Reach,
    pub behind: bool,
    pub viewed: bool,
    pub sliced: bool,
    pub lasting: bool,
    pub expr: ExprId,
}

#[derive(Clone, Copy)]
pub struct Operand {
    pub place: Option<Place>,
    pub mode: Mode,
    pub sliced: bool,
    pub running: bool,
    pub val: Val,
    pub expr: ExprId,
    pub ty: Ty,
    pub linear: bool,
    pub called: bool,
    pub poison: u32,
}

#[derive(Clone, Copy)]
pub struct Scope {
    pub locals: u32,
    pub defers: u32,
    pub linears: u32,
    pub holders: u32,
    pub provides: u32,
}

#[derive(Clone, Copy)]
pub enum Late {
    Run(ExprId),
    Close(LocalId),
}
#[derive(Clone, Copy)]
pub struct Deferred {
    pub what: Late,
    pub locals: u32,
    pub provided: u32,
}
#[derive(Clone, Copy)]
pub struct Iterated {
    pub cell: u32,
    pub iter: ExprId,
    pub scope: u32,
}

pub struct Loop {
    pub id: LoopId,
    pub mark: Mark,
    pub scope: u32,
    pub pending: u32,
    pub given: u32,
    pub scratch: u32,
    pub breaks: Option<Delta>,
    pub continues: Option<Delta>,
    pub value: Val,
}

pub struct Run {
    pub callbacks: Callbacks,
    pub entered: Option<Entered>,
    pub provides: u32,
    pub closure: ClosureId,
    pub born: u32,
    pub mark: Mark,
    pub scope: u32,
    pub pending: u32,
    pub log: Vec<(u32, Path, bool, bool)>,
    pub written: Vec<u32>,
    pub behind: Vec<u32>,
    pub scratch: u32,
    pub ended: Vec<u32>,
    pub returns: Option<Delta>,
    pub value: Val,
    pub error: Val,
    pub given: Set,
    pub filled: Set,
    pub begun: Vec<Val>,
    pub away: Vec<LocalId>,
    pub lent: Vec<Set>,
    pub homes_of_params: Vec<(u32, Set)>,
    pub body: Flow,
}

#[derive(Default)]
pub struct Shared {
    pub props: Props,
    pub state: State,
    pub sets: Sets,
    pub tokens: Tokens,
    pub callbacks: FxHashMap<(Ty, bool), std::sync::Arc<Flow>>,
    pub viewed: FxHashMap<Ty, std::sync::Arc<crate::flow::Viewed>>,
    pub handed_out: FxHashMap<Ty, (std::sync::Arc<[Ty]>, dream_thir::reads::Reads)>,
    pub without: Option<Vec<Bound>>,
    pub asks_what_closures_show: bool,
    pub tells_nobody: bool,
    pub given: Option<Vec<crate::linear::Given>>,
    pub with_copies: FxHashMap<(DefId, u64), std::sync::Arc<Flow>>,
}

pub struct Checker<'a> {
    pub p: &'a Program,
    pub flows: &'a Flows<'a>,
    pub b: &'a Body,
    pub def: DefId,
    pub sig: Option<&'a FnSig>,
    pub instance: Option<&'a crate::starts::Instance>,
    pub idle: bool,
    pub copied: Vec<Ty>,
    pub flow: Option<&'a Flow>,
    pub checks_contract: bool,
    pub hands_on: Option<ExprId>,
    pub s: &'a mut Shared,
    pub told: Option<Box<Props>>,
    pub reach: bool,
    pub known_places: Option<Set>,
    pub raised: bool,
    pub ran_now: Vec<u32>,
    pub ran_through: Vec<u32>,
    pub pointers_in: FxHashMap<ExprId, Vec<Val>>,
    pub quits_test: bool,
    pub must_hold: bool,
    pub names_stay: ExprId,
    pub only_reads: bool,
    pub only_states: ExprId,
    pub stated: Vec<(LocalId, ExprId)>,
    pub stored_through: (ExprId, Option<Operand>),
    pub addressed: ExprId,
    pub events: Vec<Event>,
    pub pending: Vec<Operand>,
    pub floor: usize,
    pub siblings: usize,
    pub holders: Vec<u32>,
    pub bound: Vec<u32>,
    pub apart: usize,
    pub scopes: Vec<Scope>,
    pub locals: Vec<u32>,
    pub defers: Vec<Deferred>,
    pub linears: Vec<LocalId>,
    pub provides: Vec<(Ty, LocalId)>,
    pub alloc_handlers: Vec<LocalId>,
    pub makers: Vec<(LocalId, bool)>,
    pub hollow: Option<Props>,
    pub makes_outside: Option<bool>,
    pub facts: Vec<crate::apart::Fact>,
    pub named: FxHashMap<u32, crate::apart::Named>,
    pub names: BitSet,
    pub given: BitSet,
    pub disturbed: BitSet,
    pub copied_before: BitSet,
    pub of_no_origin: BitSet,
    pub acts: u32,
    pub parts: crate::parts::Parts,
    pub lent: crate::parts::Lent,
    pub touched: Touched,
    pub passed: ExprId,
    pub handed: List<Arg>,
    pub loops: Vec<Loop>,
    pub heads: Vec<(LoopId, Vec<(u32, Cell)>)>,
    pub runs: Vec<Run>,
    pub scratch: Vec<u32>,
    pub temps: FxHashMap<ExprId, u32>,
    pub ends_with: FxHashMap<ExprId, EndsWith>,
    pub text_roots: FxHashMap<ExprId, u32>,
    pub roots_born: FxHashMap<u32, u32>,
    pub boxes_that_end: Vec<ExprId>,
    pub items: FxHashMap<ExprId, u32>,
    pub behind: Vec<Behind>,
    pub pointer_lets: std::cell::OnceCell<FxHashMap<LocalId, ExprId>>,
    pub params: Vec<u8>,
    pub mutated: BitSet,
    pub sliced: BitSet,
    pub single_use: BitSet,
    pub made_by: Vec<Set>,
    pub held_by: Vec<Set>,
    pub lent_inside: Vec<[Set; 3]>,
    pub owned_by: Vec<Set>,
    pub items_by: Vec<Option<Set>>,
    pub shows: Vec<[Sources; 2]>,
    pub places_shown: Vec<Option<(LocalId, Path, Span, bool)>>,
    pub shows_what_it_took: Vec<Vec<LocalId>>,
    pub keepers: Keepers,
    pub shown_by_closures: Vec<[Sources; 2]>,
    pub takes_nothing: std::cell::RefCell<FxHashMap<Span, bool>>,
    pub stateful: BitSet,
    pub served: Vec<(ClosureId, Ty)>,
    pub keeps_alloc: Option<ClosureId>,
    pub called_here: Option<ClosureId>,
    pub asked: Vec<(ExprId, Val)>,
    pub own: Given,
    pub joining: bool,
    pub pinned: bool,
    pub closes: bool,
    pub generics_lent: u32,
    pub asks: Vec<Ty>,
    pub iterated: Vec<Iterated>,
    pub once_params: u64,
    pub ran: Vec<Span>,
    pub skipped: u64,
    pub shown: Shown,
    pub keeps: Kept,
    pub fills_by_a_value: bool,
    pub hands_on_callbacks: u8,
    pub lets_callbacks_out: bool,
    pub followed: Vec<ExprId>,
    pub tells_cells: bool,
    pub tasks_run: bool,
    pub knows_more_to_tell: bool,
    pub stored_by_a_call: bool,
    pub filled_by_a_call: bool,
    pub fills_only_itself: bool,
    pub stores_in: Option<(Ty, bool)>,
    pub is_written: bool,
    pub handed_out: FxHashMap<Ty, (std::sync::Arc<[Ty]>, dream_thir::reads::Reads)>,
    pub lenders_of_channels: Vec<u32>,
    pub lasts_forever: bool,
    pub shown_behind: FxHashSet<u32>,
    pub callee: DefId,
    pub diags: Vec<Diag>,
    pub moves: Vec<Span>,
    pub stored: Vec<Origin>,
    pub owners_stored: Vec<(u32, Set)>,
    pub unsure: Vec<crate::shared::Unsure>,
    pub put_through: Vec<crate::puts::Put>,
    pub told_late: Vec<Diag>,
    pub filled: Vec<(LocalId, Set)>,
    pub is_closed: Option<bool>,
    pub unannounced: Vec<(usize, u32, u32)>,
    pub silent: Vec<crate::silent::Lent>,
    pub reported: FxHashSet<(&'static str, Span)>,
    pub region: LocalId,
    pub when: Leaving,
    pub fails: bool,
    pub outlived: Option<u32>,
    pub homes: Option<crate::regions::Homes>,
    pub lent_alloc: bool,
    pub in_cells: InCells,
}

use crate::in_cells::InCells;

pub const NOT_A_PARAM: u8 = u8::MAX;

fn is_closure(b: &Body, local: u32) -> bool {
    b.locals.raw.get(local as usize).is_some_and(|l| matches!(l.ty.kind(), TyKind::Closure(..)))
}

fn closure_of(b: &Body, local: u32) -> Option<&Closure> {
    let TyKind::Closure(_, i, _) = b.locals.raw.get(local as usize)?.ty.kind() else { return None };
    b.closures.raw.get(i as usize)
}

fn numbers_for_copied(p: &Program, g: &Generics) -> Vec<Ty> {
    let param = |(i, q): (usize, &GenericParam)| {
        let t = Ty::param(i as u32, q.name);
        if q.kind == GenericKind::Type && dream_sema::resolve::is_copy_in(p, &g.bounds, t) { Ty::U8 } else { t }
    };
    g.params.iter().enumerate().map(param).collect()
}
impl<'a> Checker<'a> {
    pub fn new(p: &'a Program, flows: &'a Flows<'a>, s: &'a mut Shared, def: DefId, b: &'a Body, instance: Option<&'a crate::starts::Instance>) -> Self {
        let n = b.locals.len();
        s.state.reset(n);
        s.sets.clear();
        s.tokens.clear(n);
        let sig = instance.map_or_else(|| p.fns.get(&def), |i| Some(&i.sig));
        let flow = sig.map(|_| flows.of(p, &mut s.props, def));
        let copied = sig.map_or(vec![], |s| numbers_for_copied(p, &s.generics));
        let bounds = s.without.as_deref().unwrap_or(instance.map_or_else(|| p.bounds_of(def), |i| &i.sig.generics.bounds));
        let told = flows.tell_more(p, bounds).then(|| Box::new(s.props.within(bounds.to_vec())));
        Checker {
            p,
            flows,
            told,
            b,
            def,
            sig,
            instance,
            idle: false,
            copied,
            flow,
            checks_contract: Flows::contract(p, def).0 != def,
            hands_on: None,
            s,
            reach: true,
            known_places: None,
            raised: true,
            ran_now: vec![],
            ran_through: vec![],
            pointers_in: FxHashMap::default(),
            quits_test: false,
            must_hold: false,
            names_stay: ExprId::NONE,
            only_reads: false,
            only_states: ExprId::NONE,
            stated: vec![],
            stored_through: (ExprId::NONE, None),
            addressed: ExprId::NONE,
            events: vec![Event { death: Death::Read, span: Span::NONE, token: 0, callee: DefId::NONE, in_content: false, of_a_part: false, by_pointer: false }],
            pending: vec![],
            floor: 0,
            siblings: usize::MAX,
            holders: vec![],
            bound: vec![],
            apart: usize::MAX,
            scopes: vec![],
            locals: vec![],
            defers: vec![],
            linears: vec![],
            provides: vec![],
            alloc_handlers: vec![],
            makers: vec![],
            hollow: None,
            makes_outside: None,
            facts: vec![],
            named: FxHashMap::default(),
            names: BitSet::default(),
            given: BitSet::default(),
            disturbed: BitSet::default(),
            copied_before: BitSet::default(),
            of_no_origin: BitSet::default(),
            acts: 0,
            parts: Default::default(),
            lent: Default::default(),
            touched: Touched::Unknown,
            passed: ExprId::NONE,
            handed: List::default(),
            loops: vec![],
            heads: vec![],
            runs: vec![],
            scratch: vec![],
            temps: FxHashMap::default(),
            ends_with: FxHashMap::default(),
            text_roots: FxHashMap::default(),
            roots_born: FxHashMap::default(),
            boxes_that_end: vec![],
            items: FxHashMap::default(),
            behind: vec![],
            pointer_lets: std::cell::OnceCell::new(),
            params: vec![NOT_A_PARAM; n],
            mutated: BitSet::new(n),
            sliced: BitSet::new(n),
            single_use: BitSet::new(b.closures.len()),
            made_by: vec![Set::EMPTY; b.closures.len()],
            held_by: vec![Set::EMPTY; b.closures.len()],
            lent_inside: vec![[Set::EMPTY; 3]; b.closures.len()],
            owned_by: vec![Set::EMPTY; b.closures.len()],
            items_by: vec![None; b.closures.len()],
            shows: vec![[0; 2]; b.closures.len()],
            places_shown: vec![None; b.closures.len()],
            shows_what_it_took: vec![vec![]; b.closures.len()],
            keepers: Keepers::of(b),
            shown_by_closures: vec![],
            takes_nothing: Default::default(),
            stateful: BitSet::new(b.closures.len()),
            served: vec![],
            keeps_alloc: None,
            called_here: None,
            asked: vec![],
            own: if sig.is_some() { flows.given(p, Callee::Fn { def, args: &[] }) } else { Given::NOTHING },
            joining: false,
            pinned: false,
            closes: false,
            generics_lent: 0,
            asks: vec![],
            iterated: vec![],
            once_params: once_params(sig),
            ran: vec![],
            skipped: 0,
            shown: Shown::default(),
            followed: vec![],
            tells_cells: false,
            tasks_run: false,
            knows_more_to_tell: false,
            keeps: Kept::default(),
            fills_by_a_value: false,
            hands_on_callbacks: 0,
            lets_callbacks_out: false,
            stored_by_a_call: false,
            filled_by_a_call: false,
            fills_only_itself: false,
            stores_in: None,
            is_written: false,
            handed_out: FxHashMap::default(),
            lenders_of_channels: vec![],
            shown_behind: FxHashSet::default(),
            lasts_forever: p.defs[def].kind == DefKind::Const || sig.is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro)),
            callee: DefId::NONE,
            diags: vec![],
            moves: vec![],
            stored: vec![],
            owners_stored: vec![],
            unsure: vec![],
            put_through: vec![],
            told_late: vec![],
            filled: vec![],
            is_closed: None,
            unannounced: vec![],
            silent: vec![],
            reported: FxHashSet::default(),
            region: LocalId::NONE,
            when: Leaving::Anyhow,
            fails: false,
            outlived: None,
            homes: None,
            lent_alloc: false,
            in_cells: InCells::default(),
        }
    }

    pub fn ty(&self, e: ExprId) -> Ty {
        self.b.exprs[e].ty
    }
    pub fn span(&self, e: ExprId) -> Span {
        self.b.exprs[e].span
    }
    #[inline]
    pub fn props(&mut self, t: Ty) -> u32 {
        let p = self.p;
        self.props_for(t).of(p, t)
    }
    #[inline]
    pub fn props_for(&mut self, t: Ty) -> &mut Props {
        match &mut self.told {
            Some(props) if t.has(flags::PARAM) => props,
            _ => &mut self.s.props,
        }
    }
    pub fn is_linear(&mut self, t: Ty) -> bool {
        self.props(t) & props::LINEAR != 0
    }
    pub fn is_copy(&self, t: Ty) -> bool {
        t.always_copy() || dream_sema::resolve::is_copy_in(self.p, self.instance.map_or_else(|| self.p.bounds_of(self.def), |i| &i.sig.generics.bounds), t)
    }
    pub fn join(&mut self, a: Val, b: Val) -> Val {
        a.join(b, &mut self.s.sets)
    }
    #[inline]
    pub fn join_apart(&mut self, a: Val, b: Val) -> Val {
        if self.s.state.has_cells { self.join_beside_cells(a, b) } else { self.join(a, b) }
    }
    fn join_beside_cells(&mut self, a: Val, b: Val) -> Val {
        let v = a.join_apart(b, &mut self.s.sets);
        if v.beside.is_empty() {
            return v;
        }
        let known = self.s.sets.union(a.beside, b.beside);
        let (in_a, in_b) = (a.views(&mut self.s.sets), b.views(&mut self.s.sets));
        let tokens = &self.s.tokens;
        let of = |s: Set| self.s.sets.get(s).iter().filter_map(|t| if let Token::Loan { root, path, .. } = tokens.all[*t as usize] { Some((root, path)) } else { None }).collect::<Vec<_>>();
        let (in_a, in_b) = (of(in_a), of(in_b));
        let in_both = |t: u32| matches!(tokens.all[t as usize], Token::Loan { root, path, .. } if in_a.contains(&(root, path)) && in_b.contains(&(root, path)));
        if in_a.is_empty() || in_b.is_empty() || !self.s.sets.get(v.beside).iter().any(|t| in_both(*t)) {
            return v;
        }
        let kept: Vec<u32> = self.s.sets.get(v.beside).iter().copied().filter(|t| self.s.sets.get(known).contains(t) || !in_both(*t)).collect();
        Val { beside: self.s.sets.intern(&kept), ..v }
    }
    pub fn union(&mut self, a: Set, b: Set) -> Set {
        self.s.sets.union(a, b)
    }
    pub fn mask(&mut self, v: Val, t: Ty) -> Val {
        if v == Val::NONE {
            return v;
        }
        let k = self.props(t);
        self.s.state.has_cells |= k & props::MAY_HOLD_CELLS != 0;
        let pick = |s: Set, bit: u32| if k & bit != 0 { s } else { Set::EMPTY };
        let mut out = Val { owned: pick(v.owned, props::O), top: pick(v.top, props::V0), deep: pick(v.deep, props::V1), home: pick(v.home, props::GROWS | props::HOLDS_RUNS), beside: v.beside };
        if !out.deep.is_empty() && k & props::VIEWS_BEHIND == 0 {
            out.deep = self.regions(out.deep);
        }
        if k & props::REFS != 0 && !out.owned.is_empty() {
            out.owned = self.only_homes_of_cells(out.owned, t);
        }
        if self.s.tokens.has_ties() { self.without_ties(out, k) } else { out }
    }
    pub fn without_ties(&mut self, v: Val, props: u32) -> Val {
        let tokens = &self.s.tokens;
        let mut untied = |s: Set| self.s.sets.filter(s, |t| !tokens.is_tie(t));
        let v = Val { owned: untied(v.owned), ..v };
        if props & props::MAY_HOLD_TASKS != 0 { v } else { Val { top: untied(v.top), deep: untied(v.deep), ..v } }
    }
    pub fn token(&mut self, t: Token) -> Set {
        let id = self.s.tokens.id(t);
        self.s.sets.one(id)
    }

    pub fn is_body_local(&self, root: u32) -> bool {
        (root as usize) < self.b.locals.len()
    }
    pub fn kind_of(&self, root: u32) -> Option<LocalKind> {
        self.is_body_local(root).then(|| self.b.locals[LocalId(root)].kind)
    }

    pub fn declare(&mut self, l: LocalId, mut c: Cell) {
        let i = l.0 as usize;
        if self.joining && self.s.state.born[i] != u32::MAX && self.locals.contains(&l.0) {
            let old = self.s.state.cells[i];
            c.val = self.join_apart(c.val, old.val);
            c.place = self.union(c.place, old.place);
            c.poison = if c.poison == 0 { old.poison } else { c.poison };
            self.s.state.set(i, c);
            return;
        }
        self.s.state.declare(i, c);
        self.locals.push(l.0);
        if self.homes.is_some() {
            self.note_declared(i);
        }
        let local = &self.b.locals[l];
        let k = self.props(local.ty);
        self.s.state.has_cells |= k & props::MAY_HOLD_CELLS != 0;
        if k & props::SLOTS != 0 || !c.place.is_empty() || !c.val.is_none() {
            self.holders.push(l.0);
        }
        if local.mutable && matches!(local.kind, LocalKind::Var) && self.holds_iterator(local.ty) {
            self.wait_for_the_end(Late::Close(l));
        }
        if k & props::STORES_LINEAR != 0 && self.reach {
            self.report_linear_storage(l);
        }
        if k & props::LINEAR != 0 && matches!(local.kind, LocalKind::Var | LocalKind::Param(Mode::Move)) {
            self.linears.push(l);
        }
    }

    pub fn temp_root(&mut self, e: ExprId, scratch: bool) -> u32 {
        let r = match self.temps.get(&e) {
            Some(r) => *r,
            None => {
                let r = self.s.tokens.new_root();
                self.temps.insert(e, r);
                r
            }
        };
        if scratch { self.scratch.push(r) } else { self.locals.push(r) }
        r
    }

    pub fn open_texts_of(&mut self, statement: ExprId) {
        if !self.ends_with.values().any(|x| matches!(x, EndsWith::BlockOf { root, .. } if *root == statement)) {
            return;
        }
        let root = match self.text_roots.get(&statement) {
            Some(r) => *r,
            None => self.s.tokens.new_root(),
        };
        self.text_roots.insert(statement, root);
        let now = self.s.state.tick();
        self.roots_born.insert(root, now);
        self.locals.push(root);
    }
    pub fn end_of_a_box(&mut self, e: ExprId) -> Option<Set> {
        let Some(EndsWith::BlockOf { root, .. }) = self.ends_with.get(&e).copied() else { return None };
        let Some(root) = self.text_roots.get(&root).copied().filter(|r| self.locals.contains(r)) else {
            self.report(Diag::error("E0502", self.span(e), "this closure is not made in a block that ends"));
            return None;
        };
        if !self.boxes_that_end.contains(&e) {
            self.boxes_that_end.push(e);
        }
        Some(self.token(Token::Region { handler: LocalId(root) }))
    }
    pub fn free_text(&mut self, from: usize, span: Span) {
        for i in from..self.scratch.len() {
            self.kill(self.scratch[i], Path::ROOT, Death::StatementEnd, span);
        }
    }
    pub fn end_text(&mut self, from: usize, span: Span) {
        self.free_text(from, span);
        self.scratch.truncate(from);
    }

    pub fn loan(&self, pl: &Place, exclusive: bool) -> Token {
        let site = if pl.expr.is_some() { self.span(pl.expr) } else { Span::NONE };
        Token::Loan { root: pl.root, path: pl.path, exclusive, site, within: self.closure_run() }
    }
    pub fn borrow(&mut self, pl: &Place, exclusive: bool) -> Set {
        if exclusive && pl.lasting && self.reach {
            self.report_lasting_lent(self.place_text(pl), self.span(pl.expr));
        }
        let mut s = self.lent_as_a_part(pl);
        if pl.root != NOWHERE && (pl.reach != Reach::Shared || exclusive) {
            let t = self.token(self.loan(pl, exclusive));
            s = self.union(s, t);
        }
        self.union(s, pl.val.owned)
    }
    pub fn as_view(&mut self, pl: &Place, content: Ty, exclusive: bool) -> Val {
        let top = self.borrow(pl, exclusive);
        let deep = self.kept_behind(pl.val, content);
        let is_followed = exclusive || self.props(content) & props::HOLDS_RUNS != 0;
        Val { owned: Set::EMPTY, top, deep, home: if is_followed { pl.val.home } else { Set::EMPTY }, beside: pl.val.beside }
    }
    pub fn kept_behind(&mut self, v: Val, content: Ty) -> Set {
        if self.props(content) & props::O != 0 { v.all(&mut self.s.sets) } else { v.views(&mut self.s.sets) }
    }
    pub fn inside(&mut self, v: Val, t: Ty) -> Val {
        let owners = self.who_may_own(v.deep);
        let owned = self.union(v.owned, owners);
        let hidden = self.owners_of_what_is_hidden(v.top, t);
        Val { owned: self.union(owned, hidden), top: v.deep, ..v }
    }
    pub fn owners_of_what_is_hidden(&mut self, shown: Set, t: Ty) -> Set {
        if shown.is_empty() {
            return Set::EMPTY;
        }
        let t = crate::shared::content(t);
        let k = self.props(t);
        if k & props::O == 0 || k & (props::REFS | props::CHANNELS) == 0 || !self.leads_to_any(t) {
            return Set::EMPTY;
        }
        let tokens = &self.s.tokens;
        self.s.sets.filter(shown, |t| match tokens.all[t as usize] {
            Token::Param { slot, .. } => slot as usize == flow::OWNED,
            Token::Region { .. } | Token::Caller { .. } => true,
            Token::Loan { .. } | Token::Behind { .. } => false,
        })
    }
    fn who_may_own(&mut self, views: Set) -> Set {
        const OWNERS: u32 = props::O | props::REFS | props::CHANNELS | props::GENERIC | props::RAW | props::SHARED | props::VIEWS_OWNED | props::GROWS | props::CONFINED;
        let only_views: Vec<u32> = self.s.sets.get(views).to_vec().into_iter().filter(|t| match self.s.tokens.all[*t as usize] {
            Token::Param { local, slot } => [flow::TOP, flow::DEEP].contains(&(slot as usize)) && self.props(self.b.locals[local].ty) & OWNERS == 0,
            _ => false,
        }).collect();
        if only_views.is_empty() { views } else { self.s.sets.filter(views, |t| !only_views.contains(&t)) }
    }
    pub fn behind(&mut self, v: Val) -> Val {
        let deep = v.deep;
        Val { top: deep, ..v }
    }

    pub fn access(&mut self, pl: &Place, how: Access, span: Span) {
        if pl.root == NOWHERE || !self.reach {
            return;
        }
        if self.is_body_local(pl.root) {
            let c = self.s.state.cells[pl.root as usize];
            let whole_write = how == Access::Write && pl.path.is_root() && self.b.locals[LocalId(pl.root)].kind != LocalKind::MutBorrow;
            if !whole_write {
                if !c.gone.is_empty() && let Some(g) = self.gone_at(c.gone, pl.path, how == Access::Write) {
                    self.report_gone(pl, g, span);
                } else if c.poison != 0 {
                    self.report_poisoned(LocalId(pl.root), c.poison, span);
                }
            }
            if how != Access::Read && how != Access::Move {
                self.mutated.insert(pl.root as usize);
            }
        }
        if self.only_reads {
            return;
        }
        self.touched = if pl.expr.is_some() { Touched::Place(pl.expr) } else { Touched::Unknown };
        self.disturb(pl.root, pl.path, how, span);
        self.touched = Touched::Unknown;
        if how != Access::Read && is_closure(self.b, pl.root) {
            self.run_kept(pl.root, span);
        }
    }
    fn waits_to_run(&self, op: &Operand) -> bool {
        op.called || op.mode == Mode::Mut && op.place.is_some() && matches!(op.ty.kind(), TyKind::Closure(..))
    }
    fn closure_behind(&self, op: &Operand) -> u32 {
        match (op.place, self.b.exprs[op.expr].kind) {
            (Some(p), _) => p.root,
            (_, ExprKind::Local(l)) => l.0,
            _ => NOWHERE,
        }
    }
    fn run_kept(&mut self, closure: u32, span: Span) {
        let mut ran = vec![closure];
        let mut changed: Vec<(u32, u32, Path)> = vec![];
        let mut through = vec![];
        let mut k = 0;
        while k < ran.len() {
            let c = self.s.state.cells[ran[k] as usize];
            for t in [c.place, c.val.top, c.val.deep, c.val.owned].into_iter().flat_map(|s| self.s.sets.get(s)) {
                let Token::Loan { root, path, exclusive: true, .. } = self.s.tokens.all[*t as usize] else { continue };
                if self.s.tokens.is_address(*t) {
                    continue;
                }
                through.push(*t);
                if !changed.iter().any(|c| c.0 == *t) {
                    changed.push((*t, root, path));
                    if is_closure(self.b, root) && !ran.contains(&root) {
                        ran.push(root);
                    }
                }
            }
            k += 1;
        }
        let captured: Vec<u32> = ran.iter().filter_map(|c| closure_of(self.b, *c)).flat_map(|c| &c.captures).map(|q| q.local.0).collect();
        let mut behind = vec![];
        for l in captured.iter().filter(|l| !is_closure(self.b, **l)) {
            let c = self.s.state.cells[*l as usize];
            if c.poison != 0 {
                continue;
            }
            behind.extend([c.place, c.val.top, c.val.deep, c.val.owned].into_iter().flat_map(|s| self.s.sets.get(s)));
        }
        changed.retain(|(t, root, _)| captured.contains(root) || !behind.contains(t));
        through.retain(|t| !captured.contains(&self.s.tokens.root(*t)));
        self.ran_now = ran;
        self.ran_through = through;
        for (_, root, path) in changed {
            self.copy_beside(root, path);
            self.kill(root, path, Death::Ran, span);
        }
        self.ran_now.clear();
        self.ran_through.clear();
    }
    pub fn copy_beside(&mut self, root: u32, path: Path) {
        for k in self.siblings.min(self.pending.len())..self.pending.len() {
            let op = self.pending[k];
            if let Some(p) = op.place
                && op.poison == 0
                && op.mode == Mode::Read
                && !op.sliced
                && p.root == root
                && p.path.overlaps(path)
                && self.is_copy(op.ty)
            {
                self.copied_before.insert(op.expr.0 as usize);
                let val = self.load(&p, op.expr);
                let copied = self.temp_place(op.expr, val);
                (self.pending[k].place, self.pending[k].val) = (Some(copied), val);
            }
        }
    }
    fn gone_at(&self, gone: Set, path: Path, store: bool) -> Option<Gone> {
        self.s.sets.get(gone).iter().map(|g| self.s.tokens.gone[*g as usize]).find(|g| if store { g.path != path && g.path.covers(path) } else { g.path.overlaps(path) })
    }
    #[inline]
    pub fn disturb(&mut self, root: u32, path: Path, how: Access, span: Span) {
        if !self.runs.is_empty() {
            self.log_capture(root, path, how, span);
        }
        let lent = if how == Access::Read { self.s.tokens.is_lent_exclusively(root) } else { self.s.tokens.is_lent(root) };
        if lent || how != Access::Read && (self.pending.len() > self.floor || !self.parts.none_are_watched()) {
            let death = match how {
                Access::Read => Death::Read,
                Access::Write => Death::Written,
                Access::Borrow => Death::Borrowed,
                Access::Move => Death::Moved,
            };
            self.kill(root, path, death, span);
        }
    }
    fn log_capture(&mut self, root: u32, path: Path, how: Access, span: Span) {
        let exclusive = how != Access::Read;
        if !self.is_body_local(root) {
            return;
        }
        let born = self.s.state.born[root as usize];
        let mut overlap = Callbacks::IN_TURN;
        let mut kept = false;
        for r in self.runs.iter_mut().rev() {
            if born > r.born {
                break;
            }
            let closure = &self.b.closures[r.closure];
            let is_lent_to_be_changed = |l: LocalId| closure.captures.iter().any(|q| q.local == l && q.mode == Mode::Mut);
            kept |= closure.moves && matches!(how, Access::Write | Access::Borrow) && !is_lent_to_be_changed(LocalId(root));
            if self.b.closures[r.closure].kind != FnKind::Once {
                overlap = overlap.and(r.callbacks);
            }
            let by_pointer = self.s.tokens.only_views;
            if !by_pointer && matches!(how, Access::Write | Access::Borrow) && !r.written.contains(&root) {
                r.written.push(root);
            }
            if !r.log.contains(&(root, path, exclusive, by_pointer)) {
                r.log.push((root, path, exclusive, by_pointer));
            }
        }
        if self.s.tokens.only_views {
            return;
        }
        if kept {
            self.report_kept_change(LocalId(root), span);
        } else if exclusive && overlap.meets_itself() {
            self.report_shared_change(LocalId(root), overlap, span);
        }
    }

    pub fn is_home(&mut self, home: Set) -> bool {
        let here = self.alloc_region();
        self.union(home, here) == here
    }

    pub fn kill(&mut self, root: u32, path: Path, death: Death, span: Span) {
        if !self.reach || root == self.region.0 && self.when == Leaving::ByFailing && !self.fails {
            return;
        }
        if !self.parts.none_are_watched() {
            self.parts_change(root, path, death);
        }
        let b = self.b;
        let is_lent = self.s.tokens.is_lent(root);
        let holders = if is_lent { self.holders.len() } else { 0 };
        let ends = matches!(death, Death::ScopeEnd | Death::StatementEnd);
        let waits: Vec<usize> = (self.floor..self.pending.len()).filter(|k| self.waits_to_run(&self.pending[*k]) && (death == Death::Read || self.ran_now.contains(&self.closure_behind(&self.pending[*k])))).collect();
        let is_filled = |l: u32| b.locals.raw.get(l as usize).is_some_and(|l| l.kind == LocalKind::Param(Mode::Mut));
        let ends_with_the_body = death == Death::ScopeEnd && b.locals.raw.get(root as usize).is_some_and(|l| matches!(l.kind, LocalKind::Param(Mode::Read | Mode::Mut)));
        let known_apart = self.touched != Touched::Unknown && !self.named.is_empty();
        let mut spared: Vec<(u32, u32)> = if known_apart { self.holders[..holders].iter().filter_map(|h| Some((*h, self.untouched(*self.named.get(h)?, vec![], self.touched, root)?))).collect() } else { vec![] };
        if self.only_states.is_some() && death == Death::Read {
            let seen: Vec<(u32, u32)> = self.holders[..holders].iter().flat_map(|h| self.loans_that_proofs_follow(*h).into_iter().map(|t| (*h, t))).collect();
            self.stated.extend(seen.iter().map(|x| (LocalId(x.0), self.only_states)));
            spared.splice(0..0, seen);
        }
        let spared_operands: Vec<Option<u32>> = if known_apart { self.pending.iter().map(|op| self.untouched_operand(&op.place?, self.touched, root)).collect() } else { vec![] };
        let of_a_part = matches!(self.touched, Touched::Place(e) if self.is_a_part(e));
        let s = &mut *self.s;
        let through = &self.ran_through[..];
        let by_pointer = s.tokens.only_views;
        let running: Vec<u32> = if by_pointer { self.runs.iter().map(|r| r.closure.0).collect() } else { vec![] };
        let mut made = [0; 2];
        let mut handed = vec![];
        let mut poison = |token: u32, events: &mut Vec<Event>, callee: DefId, in_content: bool| {
            let event = &mut made[in_content as usize];
            if *event == 0 {
                *event = events.len() as u32;
                events.push(Event { death, span, token, callee, in_content, of_a_part, by_pointer });
            }
            *event
        };
        if self.region.is_some() && root == self.region.0 && death == Death::ScopeEnd {
            let begun = s.state.born[root as usize];
            self.outlived = self.outlived.or_else(|| {
                self.holders[..holders].iter().copied().find(|h| {
                    let c = s.state.cells[*h as usize];
                    s.state.born[*h as usize] < begun && [c.place, c.val.top, c.val.deep, c.val.owned, c.val.home].into_iter().any(|x| s.tokens.hit(&s.sets, x, root, path, death).is_some())
                })
            });
        }
        for i in 0..holders {
            let h = self.holders[i];
            if self.bound.get(self.apart..).is_some_and(|b| b.contains(&h)) {
                continue;
            }
            if self.ran_now.contains(&h) || death == Death::Read && is_closure(b, h) || ends_with_the_body && is_filled(h) {
                continue;
            }
            let c = s.state.cells[h as usize];
            if by_pointer && is_closure(b, h) && s.tokens.changes_by_pointer(&s.sets, c.val.top, root) {
                continue;
            }
            let known = c.poison != 0;
            if known && !self.events[c.poison as usize].in_content || !ends && self.b.locals.raw.get(h as usize).is_some_and(|l| matches!(l.ty.kind(), TyKind::Ptr(_))) {
                continue;
            }
            let views_last = death == Death::ScopeEnd && is_filled(h) && b.locals.raw.get(root as usize).is_some_and(|l| l.kind == LocalKind::Param(Mode::Move));
            let mut hit = |sets: [Set; 2], spared: &[u32]| sets.into_iter().find_map(|x| s.tokens.hit_apart_from(&s.sets, x, root, path, death, spared, views_last));
            let not_meant: Vec<u32> = spared.iter().filter(|x| x.0 == h).map(|x| x.1).collect();
            let memory = match not_meant[..] {
                [] => hit([c.place, c.val.owned], through),
                _ => hit([c.place, Set::EMPTY], &not_meant).or_else(|| hit([c.val.owned, Set::EMPTY], through)),
            };
            if let Some(t) = memory.or_else(|| hit([c.val.top, c.val.deep], through)).filter(|_| !known || memory.is_some()) {
                let poison = poison(t, &mut self.events, self.callee, memory.is_none());
                s.state.set(h as usize, Cell { poison, ..c });
                if !ends && (self.names.contains(h as usize) || self.given.contains(h as usize)) {
                    self.disturbed.insert(h as usize);
                }
                if !ends && self.alloc_handlers.contains(&LocalId(h)) {
                    handed.push(h);
                }
            }
        }
        for (k, op) in self.pending.iter_mut().enumerate().skip(self.floor) {
            if op.poison != 0 || !ends && matches!(op.ty.kind(), TyKind::Ptr(_)) || waits.contains(&k) {
                continue;
            }
            if by_pointer && let TyKind::Closure(_, c, _) = op.ty.kind() && (running.contains(&c) || s.tokens.changes_by_pointer(&s.sets, op.val.top, root)) {
                continue;
            }
            let place = op.place.map_or(Set::EMPTY, |p| p.lent);
            let lent = match spared_operands.get(k) {
                _ if !is_lent => None,
                Some(Some(t)) => s.tokens.hit_apart_from(&s.sets, place, root, path, death, &[*t], false),
                _ => s.tokens.hit_apart_from(&s.sets, place, root, path, death, through, false),
            };
            let mut hit = lent.or_else(|| if is_lent { [op.val.top, op.val.deep, op.val.owned].into_iter().find_map(|x| s.tokens.hit_apart_from(&s.sets, x, root, path, death, through, false)) } else { None });
            let may_be_hit = if k < self.siblings { op.mode != Mode::Mut || op.place.is_some_and(|p| p.behind) } else { death == Death::Ran };
            if hit.is_none() && may_be_hit && let Some(p) = op.place && p.root == root && p.path.overlaps(path) && death != Death::Read {
                hit = Some(ITSELF);
            }
            if let Some(t) = hit {
                op.poison = poison(t, &mut self.events, self.callee, false);
            }
        }
        for h in handed {
            self.kill(h, Path::ROOT, Death::Handed, span);
        }
    }

    fn is_of_a_slice(&self, mut e: ExprId) -> bool {
        while !matches!(self.ty(e).kind(), TyKind::Slice(_)) {
            let (ExprKind::Index(x, _) | ExprKind::Field(x, _) | ExprKind::Coerce(_, x)) = self.b.exprs[e].kind else { return false };
            e = x;
        }
        true
    }
    pub fn move_out(&mut self, pl: &Place, ty: Ty, span: Span) -> Val {
        let val = self.mask(pl.val, ty);
        if pl.root == NOWHERE {
            if pl.reach != Reach::Owned && self.reach {
                self.report_move_from_borrow(pl, ty, span);
            }
            return Val { owned: Set::EMPTY, ..val };
        }
        let is_named = self.is_body_local(pl.root);
        if if is_named { pl.reach != Reach::Owned || pl.behind || !pl.path.is_exact() } else { self.is_of_a_slice(pl.expr) } {
            self.access(pl, Access::Read, span);
            if self.reach {
                self.report_move_from_borrow(pl, ty, span);
            }
            return Val { owned: Set::EMPTY, ..val };
        }
        if !is_named {
            return val;
        }
        if self.reach {
            self.stays_in_place(&val, pl, span);
        }
        self.access(pl, Access::Move, span);
        self.moves.push(span);
        let i = pl.root as usize;
        if self.runs.last().is_some_and(|r| self.s.state.born[i] <= r.born) {
            self.runs_within(val, ty, pl.expr);
        }
        let mut c = self.s.state.cells[i];
        if c.started && self.reach && self.holds_iterator(ty) && !self.can_move_running(ty) {
            self.report_started(pl, span);
        }
        self.take(&mut c, pl.path, span, false);
        self.s.state.set(i, c);
        if let Some(homes) = self.homes.as_mut()
            && !std::mem::take(&mut homes.moving)
        {
            homes.lasting.insert(i);
        }
        val
    }
    pub fn stays_in_place(&mut self, v: &Val, moved: &Place, span: Span) {
        let s = &mut *self.s;
        if let Some(t) = [v.top, v.deep, v.owned].into_iter().find_map(|x| s.tokens.hit(&s.sets, x, moved.root, moved.path, Death::Moved)) {
            self.report_moved_with_view(moved, t, span);
        }
    }
    pub fn take(&mut self, c: &mut Cell, path: Path, span: Span, unset: bool) {
        let g = self.s.tokens.gone_id(Gone { path, span, unset });
        let g = self.s.sets.one(g);
        c.gone = self.union(c.gone, g);
        let d = self.s.tokens.path_id(path);
        let d = self.s.sets.one(d);
        c.done = self.union(c.done, d);
    }
    pub fn holds_iterator(&mut self, t: Ty) -> bool {
        if is_scalar(t) || !t.has(flags::PARAM | flags::OPAQUE) && self.props(t) & props::ITERATOR == 0 {
            return false;
        }
        t.any(&mut |x| matches!(x.kind(), TyKind::Opaque(..)) || self.is_iterator_param(x))
    }

    pub fn store(&mut self, pl: &Place, v: Val, whole: bool, span: Span) {
        if !self.reach {
            return;
        }
        if pl.root != NOWHERE && self.is_body_local(pl.root) {
            let l = LocalId(pl.root);
            let i = pl.root as usize;
            let v = self.taken_out(v, pl.root);
            let mut c = self.s.state.cells[i];
            if whole && pl.path.is_root() {
                c.val = self.mask(v, self.b.locals[l].ty);
                (c.gone, c.done, c.poison, c.started) = (Set::EMPTY, Set::EMPTY, 0, false);
            } else {
                if whole && !c.gone.is_empty() {
                    self.refill(&mut c, pl.path);
                }
                let t = self.b.locals[l].ty;
                let shifted = if pl.behind { self.sink_down(v, t) } else { v };
                let v = self.mask(shifted, t);
                c.val = self.join_apart(c.val, v);
            }
            self.s.state.set(i, c);
            if self.b.locals[l].kind == LocalKind::Param(Mode::Mut) || self.is_handler_self(l) {
                self.check_param_store(l, v, span);
            }
        }
        if !v.is_none() && !pl.lent.is_empty() {
            self.store_through(pl.lent, v, span, &mut vec![]);
        }
    }
    pub fn is_handler_self(&self, l: LocalId) -> bool {
        self.params[l.0 as usize] == 0 && self.flow.is_some() && Flows::contract(self.p, self.def).1
    }
    fn refill(&mut self, c: &mut Cell, path: Path) {
        let tokens = &self.s.tokens;
        c.gone = self.s.sets.filter(c.gone, |g| !path.covers(tokens.gone[g as usize].path));
        c.done = self.s.sets.filter(c.done, |d| !path.covers(tokens.paths[d as usize]));
    }
    pub fn taken_out(&mut self, v: Val, into: u32) -> Val {
        let mut owned = v.owned;
        for t in self.s.sets.get(v.owned).to_vec() {
            let Token::Param { local, slot } = self.s.tokens.all[t as usize] else { continue };
            let Some((r, i)) = self.closure_param(local).filter(|_| slot as usize == flow::OWNED) else { continue };
            let run = &self.runs[r];
            let home = run.lent.get(i).copied().unwrap_or(Set::EMPTY);
            if !home.is_empty() && self.s.state.born[into as usize] <= run.born {
                let left = self.s.sets.filter(owned, |x| x != t);
                owned = self.union(left, home);
            }
        }
        Val { owned, ..v }
    }
    fn sink_down(&mut self, v: Val, holder: Ty) -> Val {
        let deep = if self.props(holder) & props::O == 0 { v.all(&mut self.s.sets) } else { v.views(&mut self.s.sets) };
        Val { top: Set::EMPTY, deep, ..v }
    }
    pub fn store_by_pointer(&mut self, places: Set, v: Val, span: Span, seen: &mut Vec<u32>) {
        if places.is_empty() || v.is_none() {
            return;
        }
        let views = [v.owned, v.top, v.deep].map(|s| self.s.sets.filter(s, |t| matches!(self.s.tokens.all[t as usize], Token::Loan { .. })));
        let v = Val { owned: views[0], top: views[1], deep: views[2], home: Set::EMPTY, beside: Set::EMPTY };
        let roots = self.each_token(places, |c, t| match c.s.tokens.all[t as usize] {
            Token::Loan { root, path, exclusive, site, within } => c.s.tokens.id(Token::Loan { root, path, exclusive, site, within }),
            _ => t,
        });
        self.store_through(roots, v, span, seen);
    }
    pub fn store_through(&mut self, lent: Set, v: Val, span: Span, seen: &mut Vec<u32>) {
        let lent = if self.s.tokens.any_through() {
            let through = self.s.sets.filter(lent, |t| self.s.tokens.is_through(t));
            self.store_by_pointer(through, v, span, seen);
            self.s.sets.filter(lent, |t| !self.s.tokens.is_through(t))
        } else {
            lent
        };
        for t in self.s.sets.get(lent).to_vec() {
            self.check_places_of_param(t, v, span);
        }
        let targets: Vec<u32> = self
            .s
            .sets
            .get(lent)
            .iter()
            .filter_map(|t| match self.s.tokens.all[*t as usize] {
                Token::Loan { root, .. } => Some(root),
                Token::Param { local, slot } if slot as usize == flow::PLACE || slot as usize == flow::TOP => Some(local.0),
                _ => None,
            })
            .collect();
        for root in targets {
            if !self.is_body_local(root) || seen.contains(&root) {
                continue;
            }
            seen.push(root);
            let l = LocalId(root);
            let v = self.taken_out(v, root);
            let mut c = self.s.state.cells[root as usize];
            let t = self.b.locals[l].ty;
            let spread = self.sink_down(v, t);
            let more = self.mask(Val { top: spread.deep, ..spread }, t);
            c.val = self.join_apart(c.val, more);
            self.s.state.set(root as usize, c);
            let kind = self.b.locals[l].kind;
            if kind == LocalKind::Param(Mode::Mut) || self.is_handler_self(l) {
                self.check_param_store(l, v, span);
            }
            if !c.place.is_empty() {
                self.store_through(c.place, v, span, seen);
            }
        }
    }

    pub fn param_index(&self, l: LocalId) -> Option<usize> {
        let i = self.params[l.0 as usize];
        (i != NOT_A_PARAM).then_some(i as usize)
    }
    pub fn closure_param(&self, l: LocalId) -> Option<(usize, usize)> {
        self.runs.iter().enumerate().rev().find_map(|(r, run)| {
            let c = &self.b.closures[run.closure];
            Some((r, c.params.iter().position(|q| q.local == l)?))
        })
    }

    pub fn maybe<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
        let m = self.s.state.mark();
        let before = self.reach;
        let r = f(self);
        let d = self.reach.then(|| self.s.state.capture(m));
        self.s.state.undo(m);
        self.reach = before;
        if let Some(d) = d {
            self.s.state.widen(d, &mut self.s.sets);
        }
        self.s.state.unmark();
        r
    }

    pub fn is_written_text(&self, l: LocalId) -> bool {
        let asks = match self.closure_param(l) {
            Some((r, i)) => Origin::asks(&self.b.closures[self.runs[r].closure].from, i),
            None => self.param_index(l).is_some_and(|i| self.sig.is_some_and(|s| Origin::asks(&s.from, i))),
        };
        asks && dream_sema::owned::never_written(self.p, self.p.bounds_of(self.def), self.b.locals[l].ty).is_none()
    }
    pub fn param_cell(&mut self, l: LocalId, mode: Mode) -> Cell {
        let t = self.b.locals[l].ty;
        let k = self.props(t);
        let mut slot = |bit: u32, slot: usize| if k & bit != 0 { self.token(Token::Param { local: l, slot: slot as u8 }) } else { Set::EMPTY };
        let val = Val { owned: slot(props::O, flow::OWNED), top: slot(props::V0, flow::TOP), deep: slot(props::V1, flow::DEEP), home: Set::EMPTY, beside: Set::EMPTY };
        let val = if self.is_written_text(l) { Val::NONE } else { val };
        let val = Val { home: if k & (props::GROWS | props::HOLDS_RUNS) != 0 { self.param_home(l, mode) } else { Set::EMPTY }, ..val };
        let val = if mode == Mode::Move && k & props::SHARED != 0 && k & props::PASSES == 0 {
            let known = self.known_when_shared(t);
            self.join(val, known)
        } else {
            val
        };
        let started = mode == Mode::Mut && self.holds_iterator(t);
        let place = if mode != Mode::Read || is_scalar(t) {
            Set::EMPTY
        } else if self.runs.is_empty() && self.sig.is_some_and(|s| s.generator.is_some()) && self.is_copy(t) {
            self.token(Token::Loan { root: l.0, path: Path::ROOT, exclusive: false, site: Span::NONE, within: self.closure_run() })
        } else {
            self.token(Token::Param { local: l, slot: flow::PLACE as u8 })
        };
        Cell { val, place, started, ..Cell::default() }
    }

    pub fn lends(&mut self, t: Ty) -> bool {
        self.props(t) & (LENDS | props::PARTS) != 0
    }
    pub fn lends_nothing_of_its_own(&mut self, op: &Operand) -> bool {
        self.props(op.ty) & (LENDS | props::PARTS) == props::PARTS && op.mode == Mode::Read && op.place.is_none_or(|pl| pl.val.owned.is_empty()) && op.val.owned.is_empty()
    }

    pub fn runs_while_compiling(&self) -> bool {
        self.sig.is_some_and(|s| matches!(s.flavor, FnFlavor::Comptime | FnFlavor::Macro))
    }
    pub fn allows_service_memory(&self, mask: Sources, alloc: bool) -> bool {
        mask & if alloc { flow::ALLOC } else { flow::SERVICES } != 0 || !self.checks_contract && mask & flow::PARAMETRIC != 0 || self.sig.is_none() || self.runs_while_compiling()
    }
    pub fn ends_with_the_iterator(&self, param: usize) -> bool {
        self.sig.filter(|s| s.generator.is_some()).and_then(|s| s.params.get(param).map(|q| flow::lives_in_the_iterator(self.p, &s.generics, q.mode, q.ty))).unwrap_or(false)
    }
    pub fn allowed(&self, mask: Sources, param: usize, slot: usize) -> bool {
        if slot == flow::PLACE && self.ends_with_the_iterator(param) {
            return false;
        }
        mask & flow::source(param, slot) != 0
            || self.sig.is_some_and(|s| s.flavor == FnFlavor::Macro)
            || self.checks_contract && slot == flow::TOP && mask & flow::source(param, flow::DEEP) != 0 && self.flow.is_some_and(|f| f.are_views.checked_shr(param as u32).is_none_or(|v| v & 1 == 0))
            || !self.checks_contract && slot != flow::PLACE && mask & flow::PARAMETRIC != 0
    }

    pub fn step(&mut self, pl: &Place, step: Step) -> Place {
        let step = match step {
            Step::Index(at) => Step::Index(at.zip(pl.skipped).and_then(|(at, skipped)| at.checked_add(skipped))),
            field => field,
        };
        Place { path: if pl.root == NOWHERE { Path::ROOT } else { pl.path.push(step) }, skipped: Some(0), sliced: false, ..*pl }
    }
}
