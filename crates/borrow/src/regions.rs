use crate::check::{Checker, Place};
use crate::path::{Path, Step};
use crate::sets::Set;
use crate::{Asks, Borrow};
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
        self.homes_in(def, self.flows.bodies.body(def)?)
    }
    pub fn undisturbed(&self, def: DefId) -> BitSet {
        let Some(body) = self.flows.bodies.body(def) else { return BitSet::default() };
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks::default()));
        if out.diags.iter().any(|d| d.is_error() && d.code != "E0519") { BitSet::default() } else { out.undisturbed }
    }
    pub fn copied_before(&self, def: DefId) -> BitSet {
        let Some(body) = self.flows.bodies.body(def) else { return BitSet::default() };
        self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks::default())).copied_before
    }
    fn homes_in(&self, def: DefId, body: &Body) -> Option<Homes> {
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks { homes: true, ..Asks::default() }));
        out.homes.filter(|_| !out.diags.iter().any(|d| d.is_error() && d.code != "E0519"))
    }
    pub fn stays(&self, t: Ty) -> bool {
        !crate::pin::Pins { p: self.program, flows: &self.flows, generics: None }.can_move_running(t)
    }
    pub fn homes_within(&self, def: DefId, block: ExprId) -> Option<Homes> {
        let lang = &self.program.lang;
        let (inside, _) = within_an_arena(self.flows.bodies.body(def)?, block, lang.get("Alloc")?, lang.get("Arena")?);
        self.homes_in(def, &inside)
    }
}

#[derive(Default, Debug)]
pub struct Homes {
    pub(crate) lasting: BitSet,
    made: BitSet,
    foreign: BitSet,
    alive: BitSet,
    moved: BitSet,
    away: BitSet,
    parted: BitSet,
    parts: Vec<(LocalId, Path)>,
    emptied: Vec<(ExprId, LocalId, Path)>,
    pub(crate) opened: Option<ExprId>,
    unsure: BitSet,
    pub(crate) moving: bool,
}
impl Homes {
    pub fn dies(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize) && !self.lasting.contains(l.0 as usize)
    }
    pub fn is_left(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize)
    }
    pub fn may_be_away(&self, l: LocalId) -> bool {
        self.away.contains(l.0 as usize)
    }
    pub fn takes_away(&self, e: ExprId) -> bool {
        self.moved.contains(e.0 as usize)
    }
    pub fn takes_a_part(&self, e: ExprId) -> bool {
        self.parted.contains(e.0 as usize)
    }
    pub fn parts_of(&self, l: LocalId) -> impl Iterator<Item = Vec<u32>> {
        self.parts.iter().filter(move |p| p.0 == l).map(|p| fields_in(p.1))
    }
    pub fn emptied_by(&self, init: ExprId) -> impl Iterator<Item = (LocalId, Vec<u32>)> {
        self.emptied.iter().filter(move |p| p.0 == init).map(|p| (p.1, fields_in(p.2)))
    }
    pub fn is_ours_if_alive(&self, e: ExprId) -> bool {
        self.unsure.contains(e.0 as usize) && self.is_ours(e)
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
    pub fn note_changed(&mut self, e: ExprId, pl: &Place) {
        let is_local = self.is_body_local(pl.root);
        let home = if is_local { self.s.state.cells[pl.root as usize].val.home } else { pl.val.home };
        if !is_local || !home.is_empty() {
            self.note(e, is_local, home);
        }
    }
    pub fn note_written(&mut self, e: ExprId, pl: &Place, shared: bool) {
        if shared || !self.is_body_local(pl.root) {
            return self.note(e, false, Set::EMPTY);
        }
        let c = self.s.state.cells[pl.root as usize];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).filter(|p| p.overlaps(pl.path)).collect();
        if !gone.is_empty() && pl.path.is_root() && gone.iter().all(|p| p.is_root()) {
            let homes = self.homes.as_mut().unwrap();
            homes.unsure.insert(e.0 as usize);
            homes.away.insert(pl.root as usize);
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
        if is_whole {
            homes.moved.insert(e.0 as usize);
        } else if homes.parted.insert(e.0 as usize) {
            homes.parts.push((LocalId(pl.root), path));
        }
    }
    pub fn note_emptying(&mut self, pl: &Place) {
        let is_part = self.is_body_local(pl.root) && !pl.path.is_root() && pl.path.is_exact();
        let Some(homes) = self.homes.as_mut().filter(|_| is_part) else { return };
        let Some(init) = homes.opened else { return };
        let (root, part) = (LocalId(pl.root), (init, LocalId(pl.root), pl.path));
        homes.moving = true;
        if !homes.emptied.contains(&part) {
            homes.emptied.push(part);
            homes.parts.push((root, pl.path));
        }
    }
    pub fn opens_a_struct(&self, pat: PatId) -> bool {
        let b = self.b;
        match b.pats[pat].kind {
            PatKind::Wild => true,
            PatKind::Bind { sub, .. } => sub.is_none(),
            PatKind::Struct { fields } => b.field_pats[fields].iter().all(|f| self.opens_a_struct(f.1)),
            PatKind::Tuple(l) => b.pat_lists[l].iter().all(|p| self.opens_a_struct(*p)),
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
        path.is_root() || path.is_exact() && self.homes.as_ref().is_some_and(|h| h.parts.contains(&(LocalId(l as u32), path)))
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
        if !is_over {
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
                self.homes.as_mut().unwrap().lasting.insert(l);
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
