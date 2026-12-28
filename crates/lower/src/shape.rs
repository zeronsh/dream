use crate::cx::Cx;
use crate::scan::Info;
use dream_thir::reads::{Read, Reads, replay, separately};
use dream_thir::{Bodies, Body, Closure, DefId, FnKind, LocalKind, Mode, Ty};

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
    pub captures: Vec<Captured>,
    pub params: Vec<Taken>,
    pub ret: Ty,
    pub fails: Vec<Ty>,
    pub given: Vec<Ty>,
    pub given_within: u32,
    pub taken_by_outer: Vec<Vec<Ty>>,
}

fn shapes(b: &Body, info: &Info) -> Vec<Shape> {
    let of = |(id, c): (usize, &Closure)| Shape {
        kind: c.kind,
        is_emptied: info.emptied_closures.contains(id),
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

pub(crate) struct Shapes {
    all: Vec<Shape>,
    pub reads: Reads,
}

impl Shapes {
    pub fn of<'i>(bodies: &dyn Bodies, d: DefId, info: impl FnOnce() -> &'i Info) -> Shapes {
        let (all, reads) = separately(|| bodies.body(d).map_or(vec![], |b| shapes(b, info())));
        Shapes { all, reads: reads.iter().copied().filter(|r| *r != Read::body(d)).collect() }
    }
    pub fn look_like(&self, other: &Shapes) -> bool {
        self.all == other.all
    }
}

impl Cx<'_> {
    pub fn known_shape(&self, d: DefId, id: u32) -> Option<&Shape> {
        self.p.changeable.note_closures(d);
        let shapes = self.shared.shapes[self.runs_while_compiling(d) as usize].get_or_init(d.0 as usize, || Shapes::of(self.bodies, d, || self.scanned(d)));
        replay(&shapes.reads);
        shapes.all.get(id as usize)
    }
    pub fn shape(&self, d: DefId, id: u32) -> &Shape {
        self.known_shape(d, id).unwrap_or_else(|| panic!("`{}` has no closure {id}", self.p.path(d)))
    }
}
