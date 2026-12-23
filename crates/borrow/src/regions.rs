use crate::check::{Checker, Place};
use crate::path::Path;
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
    fn homes_in(&self, def: DefId, body: &Body) -> Option<Homes> {
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, body, Asks { homes: true, ..Asks::default() }));
        out.homes.filter(|_| !out.diags.iter().any(|d| d.is_error() && d.code != "E0519"))
    }
    pub fn frees_what_is_outside(&self, def: DefId, block: ExprId) -> bool {
        let lang = &self.program.lang;
        let (Some(body), Some(alloc), Some(arena)) = (self.flows.bodies.body(def), lang.get("Alloc"), lang.get("Arena")) else { return true };
        let Some(whole) = self.homes_in(def, body) else { return false };
        let Some(inside) = self.homes_in(def, &within_an_arena(body, block, alloc, arena).0) else { return true };
        let frees = |e: ExprId| whole.is_ours(e) && !inside.is_ours(e);
        let drops = |l: LocalId| whole.dies(l) && !inside.dies(l);
        body.exprs.iter_enumerated().any(|(e, _)| frees(e)) || body.locals.iter_enumerated().any(|(l, _)| drops(l))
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
    unsure: BitSet,
    pub(crate) moving: bool,
}
impl Homes {
    pub fn dies(&self, l: LocalId) -> bool {
        self.alive.contains(l.0 as usize) && !self.lasting.contains(l.0 as usize)
    }
    pub fn may_be_away(&self, l: LocalId) -> bool {
        self.away.contains(l.0 as usize)
    }
    pub fn takes_away(&self, e: ExprId) -> bool {
        self.moved.contains(e.0 as usize)
    }
    pub fn is_ours_if_alive(&self, e: ExprId) -> bool {
        self.unsure.contains(e.0 as usize) && self.is_ours(e)
    }
    pub fn is_ours(&self, e: ExprId) -> bool {
        self.made.contains(e.0 as usize) && !self.foreign.contains(e.0 as usize)
    }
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
        let home = if self.is_body_local(pl.root) { self.s.state.cells[pl.root as usize].val.home } else { pl.val.home };
        self.note(e, self.is_body_local(pl.root) && !home.is_empty(), home);
    }
    pub fn note_written(&mut self, e: ExprId, pl: &Place, shared: bool) {
        if shared || !self.is_body_local(pl.root) {
            return self.note(e, false, Set::EMPTY);
        }
        let c = self.s.state.cells[pl.root as usize];
        let gone: Vec<Path> = self.s.sets.get(c.gone).iter().map(|g| self.s.tokens.gone[*g as usize].path).filter(|p| p.overlaps(pl.path)).collect();
        if !gone.is_empty() && pl.path.is_root() && gone.iter().all(|p| p.is_root()) {
            self.homes.as_mut().unwrap().unsure.insert(e.0 as usize);
            return self.note(e, true, c.val.home);
        }
        self.note(e, gone.is_empty(), c.val.home);
    }
    pub fn note_moving(&mut self, pl: &Place, e: ExprId) {
        let is_whole = pl.path.is_root() && self.is_body_local(pl.root) && matches!(self.b.exprs[e].kind, ExprKind::Local(l) if l.0 == pl.root);
        if let Some(homes) = self.homes.as_mut().filter(|_| is_whole) {
            homes.moving = true;
            homes.moved.insert(e.0 as usize);
        }
    }
    pub fn note_ending(&mut self, ending: std::ops::Range<usize>) -> Vec<Set> {
        for k in ending.clone() {
            let l = self.locals[k] as usize;
            if l >= self.b.locals.len() {
                continue;
            }
            let c = self.s.state.cells[l];
            let is_whole = self.s.sets.get(c.gone).iter().all(|g| self.s.tokens.gone[*g as usize].path.is_root());
            let dies = is_whole && self.is_home(c.val.home);
            let homes = self.homes.as_mut().unwrap();
            if !dies {
                homes.lasting.insert(l);
            }
            if c.gone.is_empty() { homes.alive.insert(l) } else { homes.away.insert(l) };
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
            let is_whole = self.s.sets.get(c.gone).iter().all(|g| self.s.tokens.gone[*g as usize].path.is_root());
            let homes = self.homes.as_mut().unwrap();
            if !is_whole || (c.gone.is_empty() && c.val.home != *before) {
                homes.lasting.insert(l);
            }
            if !c.gone.is_empty() {
                homes.away.insert(l);
            }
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
