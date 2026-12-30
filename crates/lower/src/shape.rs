use crate::cx::Cx;
use crate::scan::Info;
use dream_borrow::Noticed;
use dream_thir::reads::{Read, Told};
use dream_thir::{Bodies, Body, Closure, ClosureId, DefId, FnKind, LocalKind, Mode, Ty, TyKind};
use std::sync::Arc;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Captured {
    pub ghost: bool,
    pub mode: Mode,
    pub ty: Ty,
    pub declared: Ty,
    pub is_replaced: bool,
    pub may_be_lent: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Taken {
    pub mode: Mode,
    pub ty: Ty,
    pub is_steady: bool,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Shape {
    pub kind: FnKind,
    pub is_emptied: bool,
    pub shows: bool,
    pub stays: bool,
    pub goes_along: bool,
    pub captures: Vec<Captured>,
    pub params: Vec<Taken>,
    pub ret: Ty,
    pub fails: Vec<Ty>,
    pub given: Vec<Ty>,
    pub given_within: u32,
    pub taken_by_outer: Vec<Vec<Ty>>,
}

fn shapes(def: DefId, b: &Body, info: &Info, noticed: &dyn Fn() -> Arc<Noticed>, may_show: &dyn Fn(Ty) -> bool) -> Vec<Shape> {
    let takes = |c: &Closure| c.captures.iter().any(|q| !q.ghost && (c.moves || q.mode == Mode::Move));
    let noticed = b.closures.raw.iter().any(|c| takes(c) && (may_show(c.ret) || c.fails.iter().any(|t| may_show(*t)))).then(noticed);
    let names_a_closure = |c: &Closure| c.captures.iter().any(|q| q.mode == Mode::Read && !q.ghost && matches!(q.ty.kind(), TyKind::Closure(d, ..) if d == def));
    let of = |(id, c): (usize, &Closure)| Shape {
        kind: c.kind,
        is_emptied: info.emptied_closures.contains(id),
        shows: noticed.as_ref().is_some_and(|n| n.closures_that_show.iter().any(|x| x.0.0 as usize == id)),
        stays: noticed.as_ref().is_some_and(|n| n.closures_that_stay.iter().any(|x| x.0.0 as usize == id)),
        goes_along: names_a_closure(c) && b.goes_along(def, ClosureId(id as u32)),
        captures: c.captures.iter().map(|q| Captured { ghost: q.ghost, mode: q.mode, ty: q.ty, declared: b.locals[q.local].ty, is_replaced: info.replaced.contains(q.local.0 as usize), may_be_lent: b.locals[q.local].mutable || matches!(b.locals[q.local].kind, LocalKind::MutBorrow | LocalKind::Param(Mode::Mut)) }).collect(),
        params: c.params.iter().map(|q| Taken { mode: q.mode, ty: b.locals[q.local].ty, is_steady: info.steady.contains(q.local.0 as usize) }).collect(),
        ret: c.ret,
        fails: c.fails.clone(),
        given: c.given.iter().map(|g| g.0).collect(),
        given_within: info.given_within[id],
        taken_by_outer: info.outer_allocs[id].iter().map(|o| o.takes.iter().map(|l| b.locals[*l].ty).collect()).collect(),
    };
    b.closures.raw.iter().enumerate().map(of).collect()
}

pub(crate) struct Shapes(Told<Vec<Shape>>);

impl Shapes {
    pub fn of<'i>(bodies: &dyn Bodies, d: DefId, info: impl FnOnce() -> &'i Info, noticed: &dyn Fn() -> Arc<Noticed>, may_show: &dyn Fn(Ty) -> bool) -> Shapes {
        Shapes(Told::by(|| bodies.body(d).map_or(vec![], |b| shapes(d, b, info(), noticed, may_show))).without(Read::body(d)))
    }
    pub fn look_like(&self, other: &Shapes) -> bool {
        self.0.answer_alone() == other.0.answer_alone()
    }
    pub fn rests_on(&self) -> &[Read] {
        self.0.rests_on()
    }
}

impl Cx<'_> {
    pub fn known_shape(&self, d: DefId, id: u32) -> Option<&Shape> {
        self.p.changeable.note_closures(d);
        let shapes = self.shared.shapes[self.runs_while_compiling(d) as usize].get_or_init(d.0 as usize, || Shapes::of(self.bodies, d, || self.scanned(d), &|| self.noticed(d), &|t| self.turns.may_show(t)));
        shapes.0.tell().get(id as usize)
    }
    pub fn shape(&self, d: DefId, id: u32) -> &Shape {
        self.known_shape(d, id).unwrap_or_else(|| panic!("`{}` has no closure {id}", self.p.path(d)))
    }
}
