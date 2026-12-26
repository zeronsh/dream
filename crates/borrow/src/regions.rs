use crate::Undisturbed;
use crate::check::{Checker, Place};
use crate::flow;
use crate::path::{Path, Step};
use crate::props::Props;
use crate::sets::Set;
use crate::{Asks, Borrow, Outcome};
use dream_base::{BitSet, Diag, List, Symbol};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaving {
    Anyhow,
    ByFailing,
}

pub enum Outlives {
    Local(LocalId),
    Other(Diag),
}

#[derive(Default)]
pub struct Noticed {
    pub undisturbed: Undisturbed,
    pub copied_before: BitSet,
    pub parts_that_stay: BitSet,
}

impl Noticed {
    pub(crate) fn of(out: &mut Outcome) -> Noticed {
        let copied_before = std::mem::take(&mut out.copied_before);
        match out.diags.iter().any(|d| d.is_error() && d.code != "E0519") {
            true => Noticed { copied_before, ..Noticed::default() },
            false => Noticed { undisturbed: std::mem::take(&mut out.undisturbed), copied_before, parts_that_stay: std::mem::take(&mut out.parts) },
        }
    }
}

impl Borrow<'_> {
    pub fn ends_with(&self, def: DefId, block: ExprId, when: Leaving) -> Result<(), Outlives> {
        let lang = &self.program.lang;
        let (Some(body), Some(alloc), Some(arena)) = (self.flows.bodies.body(def), lang.get("Alloc"), lang.get("Arena")) else { return Err(Outlives::Local(LocalId::NONE)) };
        let (inside, handler) = within_an_arena(body, block, alloc, arena);
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, &inside, Asks { region: Some((handler, when)), ..Asks::default() }));
        if let Some(l) = out.outlived {
            return Err(Outlives::Local(if (l as usize) < body.locals.len() { LocalId(l) } else { LocalId::NONE }));
        }
        out.diags.into_iter().find(Diag::is_error).map_or(Ok(()), |d| Err(Outlives::Other(d)))
    }
    pub fn homes(&self, def: DefId) -> Option<Homes> {
        self.homes_in(def, self.flows.bodies.body(def)?, false)
    }
    pub fn hands_out_memory(&self, def: DefId) -> bool {
        let flow = self.flows.of(self.program, &mut Props::default(), def);
        (flow.result[flow::TOP] | flow.result[flow::DEEP]) & flow::ALLOC != 0
    }
    pub fn homes_with_a_lent_alloc(&self, def: DefId) -> Option<Homes> {
        self.homes_in(def, self.flows.bodies.body(def)?, true)
    }
    pub fn noticed(&self, def: DefId) -> Noticed {
        let Some(body) = self.flows.bodies.body(def) else { return Noticed::default() };
        Noticed::of(&mut self.with_shared(|shared| crate::check_body(self.program, &self.flows, shared, def, body)))
    }
    fn homes_in(&self, def: DefId, body: &Body, lent_alloc: bool) -> Option<Homes> {
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks { homes: true, lent_alloc, ..Asks::default() }));
        out.homes.filter(|_| !out.diags.iter().any(|d| d.is_error() && d.code != "E0519"))
    }
    pub fn stays(&self, t: Ty) -> bool {
        !crate::pin::Pins { p: self.program, flows: &self.flows, generics: None }.can_move_running(t)
    }
    pub fn homes_within(&self, def: DefId, block: ExprId) -> Option<Homes> {
        let lang = &self.program.lang;
        let (inside, _) = within_an_arena(self.flows.bodies.body(def)?, block, lang.get("Alloc")?, lang.get("Arena")?);
        self.homes_in(def, &inside, false)
    }
}

pub(crate) struct Look {
    pub l: LocalId,
    pub may_stay: bool,
    was: [bool; 2],
}

#[derive(Default, Debug)]
pub struct Homes {
    pub(crate) lasting: BitSet,
    made: BitSet,
    foreign: BitSet,
    alive: BitSet,
    moved: BitSet,
    left: BitSet,
    away: BitSet,
    parted: BitSet,
    parts: Vec<(LocalId, Path, Vec<u32>)>,
    emptied: Vec<(PatId, LocalId, Vec<u32>)>,
    opened: Option<PatId>,
    way: Vec<u32>,
    unsure: BitSet,
    lending: BitSet,
    keeping: BitSet,
    looked_at: BitSet,
    elsewhere: BitSet,
    given_up: Vec<(ExprId, LocalId)>,
    refilled: BitSet,
    pub(crate) moving: bool,
}
pub const VARIANT: u32 = 1 << 31;

impl Homes {
    pub fn dies(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize) && !self.lasting.contains(l.0 as usize)
    }
    pub fn may_be_from_elsewhere(&self, l: LocalId) -> bool {
        self.elsewhere.contains(l.0 as usize)
    }
    pub fn is_left(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize)
    }
    pub fn may_be_away(&self, l: LocalId) -> bool {
        self.away.contains(l.0 as usize)
    }
    pub fn leaves(&self, l: LocalId) -> bool {
        self.left.contains(l.0 as usize)
    }
    pub fn takes_away(&self, e: ExprId) -> bool {
        self.moved.contains(e.0 as usize)
    }
    pub fn takes_a_part(&self, e: ExprId) -> bool {
        self.parted.contains(e.0 as usize)
    }
    pub fn parts_of(&self, l: LocalId) -> impl Iterator<Item = &Vec<u32>> {
        self.parts.iter().filter(move |p| p.0 == l).map(|p| &p.2)
    }
    pub fn emptied_by(&self, pat: PatId) -> impl Iterator<Item = (LocalId, &Vec<u32>)> {
        self.emptied.iter().filter(move |p| p.0 == pat).map(|p| (p.1, &p.2))
    }
    pub fn stays_beside_a_closure(&self, l: LocalId) -> bool {
        self.looked_at.contains(l.0 as usize)
    }
    pub fn given_up(&self) -> impl Iterator<Item = &(ExprId, LocalId)> {
        self.given_up.iter()
    }
    pub fn fills_what_was_taken_outside(&self, e: ExprId) -> bool {
        self.refilled.contains(e.0 as usize)
    }
    pub(crate) fn give_up(&mut self, e: ExprId, l: LocalId) {
        if !self.given_up.contains(&(e, l)) {
            self.given_up.push((e, l));
        }
    }
    pub(crate) fn begin_to_look(&mut self, l: LocalId, may_stay: bool) -> Look {
        let i = l.0 as usize;
        let was = [&self.left, &self.lasting].map(|set| set.contains(i));
        self.left.remove(i);
        if may_stay {
            self.moving = true;
            self.lasting.remove(i);
        }
        Look { l, may_stay, was }
    }
    pub(crate) fn end_look(&mut self, Look { l, may_stay, was }: Look) -> bool {
        let i = l.0 as usize;
        let is_taken = self.left.contains(i) || may_stay && self.lasting.contains(i);
        if may_stay && !is_taken {
            self.looked_at.insert(i);
        } else {
            self.lasting.insert(i);
        }
        for (set, was) in [&mut self.left, &mut self.lasting].into_iter().zip(was) {
            if was {
                set.insert(i);
            }
        }
        is_taken
    }
    pub fn is_ours_if_alive(&self, e: ExprId) -> bool {
        self.unsure.contains(e.0 as usize) && self.is_ours(e)
    }
    pub fn may_lend_the_alloc(&self, call: ExprId) -> bool {
        self.lending.contains(call.0 as usize) && !self.keeping.contains(call.0 as usize)
    }
    pub fn is_ours(&self, e: ExprId) -> bool {
        self.made.contains(e.0 as usize) && !self.foreign.contains(e.0 as usize)
    }
}

fn fields_in(path: Path) -> Vec<u32> {
    path.steps().map_while(|s| if let Step::Field(i) = s { Some(i) } else { None }).collect()
}

impl Checker<'_> {
    pub fn note_made(&mut self, e: ExprId, home: Set) {
        self.note(e, true, home);
    }
    fn note(&mut self, e: ExprId, whole: bool, home: Set) {
        let ours = whole && self.is_home(home);
        let homes = self.homes.as_mut().unwrap();
        homes.made.insert(e.0 as usize);
        if !ours {
            homes.foreign.insert(e.0 as usize);
        }
    }
    pub fn note_lending(&mut self, e: ExprId, is_lent: bool) {
        let homes = self.homes.as_mut().unwrap();
        if is_lent { homes.lending.insert(e.0 as usize) } else { homes.keeping.insert(e.0 as usize) };
    }
    fn is_made_for_this(&self, e: ExprId, pl: &Place) -> bool {
        self.temps.get(&e) == Some(&pl.root) && pl.path.is_root() && !pl.behind && pl.lent.is_empty()
    }
    pub fn note_filled(&mut self, root: u32, homes: Set) {
        if self.homes.is_none() || !self.reach {
            return;
        }
        if let Some(e) = self.temps.iter().find(|t| *t.1 == root).map(|t| *t.0) {
            self.note(e, true, homes);
        }
    }
    pub fn note_changed(&mut self, e: ExprId, pl: &Place) {
        if self.is_made_for_this(e, pl) {
            return self.note(e, true, pl.val.home);
        }
        let is_local = self.is_body_local(pl.root);
        let home = if is_local { self.s.state.cells[pl.root as usize].val.home } else { pl.val.home };
        if !is_local || !home.is_empty() {
            self.note(e, is_local, home);
        }
    }
    pub fn note_written(&mut self, e: ExprId, pl: &Place, shared: bool) {
        if !shared && pl.lent.is_empty() && !pl.val.home.is_empty() && self.temps.values().any(|r| *r == pl.root) {
            return self.note(e, true, pl.val.home);
        }
        if shared || !self.is_body_local(pl.root) {
            return self.note(e, false, Set::EMPTY);
        }
        let c = self.s.state.cells[pl.root as usize];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).filter(|p| p.overlaps(pl.path)).collect();
        let is_named = matches!(self.b.exprs[e].kind, ExprKind::Assign { place, .. } if pl.path.is_exact() && self.is_field_of(place, pl.root));
        let is_lasting = self.homes.as_ref().unwrap().lasting.contains(pl.root as usize);
        if !gone.is_empty()
            && let Some(run) = self.runs.last()
            && run.away.contains(&LocalId(pl.root))
        {
            self.homes.as_mut().unwrap().refilled.insert(e.0 as usize);
        }
        if !gone.is_empty() && is_named && !is_lasting && gone.iter().all(|p| self.is_followed(pl.root as usize, *p)) {
            let homes = self.homes.as_mut().unwrap();
            homes.unsure.insert(e.0 as usize);
            homes.alive.insert(pl.root as usize);
            if gone.iter().any(|p| p.is_root()) {
                homes.away.insert(pl.root as usize);
            }
            return self.note(e, true, c.val.home);
        }
        self.note(e, gone.is_empty(), c.val.home);
    }
    pub fn note_moving(&mut self, pl: &Place, e: ExprId) {
        if !self.is_body_local(pl.root) {
            return;
        }
        let is_whole = pl.path.is_root() && matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l.0 == pl.root);
        let is_part = !pl.path.is_root() && pl.path.is_exact() && self.is_field_of(e, pl.root);
        let path = self.path_of(e);
        let Some(homes) = self.homes.as_mut().filter(|_| is_whole || is_part) else { return };
        homes.moving = true;
        homes.left.insert(pl.root as usize);
        if is_whole {
            homes.moved.insert(e.0 as usize);
        } else if homes.parted.insert(e.0 as usize) {
            homes.parts.push((LocalId(pl.root), path, fields_in(path)));
        }
    }
    pub fn note_part_moving(&mut self, part: &Place) {
        if !self.is_body_local(part.root) || part.path.is_root() || !part.path.is_exact() {
            return;
        }
        let Some(homes) = self.homes.as_mut() else { return };
        let (root, way) = (LocalId(part.root), fields_in(part.path));
        homes.moving = true;
        homes.left.insert(part.root as usize);
        if !homes.parts.iter().any(|p| p.0 == root && p.2 == way) {
            homes.parts.push((root, part.path, way));
        }
    }
    pub fn note_emptying(&mut self, pl: &Place) {
        let is_ours = self.is_body_local(pl.root) && (pl.path.is_root() || pl.path.is_exact());
        let Some(homes) = self.homes.as_mut().filter(|_| is_ours) else { return };
        let Some(pat) = homes.opened else { return };
        if !fields_in(pl.path).iter().eq(homes.way.iter().filter(|s| **s & VARIANT == 0)) {
            return;
        }
        let (root, part) = (LocalId(pl.root), (pat, LocalId(pl.root), homes.way.clone()));
        homes.moving = true;
        homes.left.insert(pl.root as usize);
        if !homes.emptied.contains(&part) {
            if !pl.path.is_root() && !homes.parts.iter().any(|p| p.0 == root && p.2 == part.2) {
                homes.parts.push((root, pl.path, part.2.clone()));
            }
            homes.emptied.push(part);
        }
    }
    pub fn bind_opened(&mut self, pat: PatId, pl: Place, owned: bool) {
        let is_followed = !owned && self.homes.is_some() && self.is_opened_by_fields(pat);
        if let Some(homes) = self.homes.as_mut().filter(|_| is_followed) {
            homes.opened = Some(pat);
            homes.way = fields_in(pl.path);
        }
        self.bind(pat, pl, owned);
        if let Some(homes) = self.homes.as_mut() {
            homes.opened = None;
        }
    }
    pub fn a_step_in<R>(&mut self, step: u32, run: impl FnOnce(&mut Self) -> R) -> R {
        if let Some(homes) = self.homes.as_mut() {
            homes.way.push(step);
        }
        let r = run(self);
        if let Some(homes) = self.homes.as_mut() {
            homes.way.pop();
        }
        r
    }
    fn is_opened_by_fields(&self, pat: PatId) -> bool {
        let b = self.b;
        match b.pats[pat].kind {
            PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => true,
            PatKind::Bind { sub, .. } => sub.is_none(),
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().all(|f| self.is_opened_by_fields(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) => b.pat_lists[l].iter().all(|p| self.is_opened_by_fields(*p)),
            _ => false,
        }
    }
    fn is_field_of(&self, mut e: ExprId, root: u32) -> bool {
        while let ExprKind::Field(x, _) = self.b.exprs[e].kind {
            e = x;
        }
        matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l.0 == root)
    }
    fn is_followed(&self, l: usize, path: Path) -> bool {
        path.is_root() || path.is_exact() && self.homes.as_ref().is_some_and(|h| h.parts.iter().any(|p| p.0.0 as usize == l && p.1 == path))
    }
    fn path_of(&self, e: ExprId) -> Path {
        match self.b.exprs[e].kind {
            ExprKind::Field(x, i) => self.path_of(x).push(Step::Field(i)),
            _ => Path::ROOT,
        }
    }
    fn note_end(&mut self, l: usize) {
        let c = self.s.state.cells[l];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).collect();
        let is_over = self.s.sets.get(c.done).iter().any(|d| self.s.tokens.paths[*d as usize].is_root());
        let is_followed = gone.iter().all(|p| self.is_followed(l, *p));
        let homes = self.homes.as_mut().unwrap();
        if !is_followed {
            homes.lasting.insert(l);
        }
        if !is_over || homes.looked_at.contains(l) {
            homes.alive.insert(l);
        }
        if gone.iter().any(|p| p.is_root()) {
            homes.away.insert(l);
        }
    }
    pub fn note_ending(&mut self, ending: std::ops::Range<usize>) -> Vec<Set> {
        for k in ending.clone() {
            let l = self.locals[k] as usize;
            if l >= self.b.locals.len() {
                continue;
            }
            let c = self.s.state.cells[l];
            if !self.is_home(c.val.home) {
                let homes = self.homes.as_mut().unwrap();
                homes.lasting.insert(l);
                if !c.val.home.is_empty() {
                    homes.elsewhere.insert(l);
                }
            }
            self.note_end(l);
        }
        ending.map(|k| if self.is_body_local(self.locals[k]) { self.s.state.cells[self.locals[k] as usize].val.home } else { Set::EMPTY }).collect()
    }
    pub fn note_deferred(&mut self, ending: std::ops::Range<usize>, homes_before: &[Set]) {
        for (k, before) in ending.zip(homes_before) {
            let l = self.locals[k] as usize;
            if l >= self.b.locals.len() {
                continue;
            }
            let c = self.s.state.cells[l];
            if c.val.home != *before {
                self.homes.as_mut().unwrap().lasting.insert(l);
            }
            self.note_end(l);
        }
    }
}

fn within_an_arena(body: &Body, block: ExprId, alloc: DefId, arena: DefId) -> (Body, LocalId) {
    let mut b = body.clone();
    let whole = b.exprs[block];
    let of = Ty::adt(arena, &[]);
    let handler = b.locals.push(Local { name: Symbol::intern("arena"), ty: of, mutable: false, kind: LocalKind::Var, span: whole.span });
    let tail = b.exprs.push(whole);
    let value = b.exprs.push(Expr { kind: ExprKind::Adt { variant: 0, fields: List::EMPTY, base: ExprId::NONE }, ty: of, span: whole.span });
    let provide = Stmt { kind: StmtKind::Provide { service: Ty::new(TyKind::Service(alloc, &[])), handler, value }, span: whole.span };
    let stmts = b.stmts.extend([provide]);
    b.exprs[block] = Expr { kind: ExprKind::Block { stmts, tail }, ..whole };
    (b, handler)
}
