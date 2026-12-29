use crate::ops::{Frame, Lack, Need};
use crate::term::{Arena, T};
use dream_base::{FxHashSet, Span, Symbol};
use dream_thir::{DefId, ExprId};
use std::rc::Rc;

pub const ROOT: u32 = 0;

#[derive(Clone, Copy, Debug)]
pub enum NodeKind {
    Root,
    Fact(T),
    Join { cond: T, a: u32, b: u32 },
    Head(u32),
    Once(u32),
}
#[derive(Clone, Copy, Debug)]
pub struct Node {
    pub prev: u32,
    pub depth: u32,
    pub kind: NodeKind,
}
pub struct Once {
    pub kept: Vec<(u32, T)>,
    pub then: T,
}
#[derive(Default)]
pub struct Tree {
    pub nodes: Vec<Node>,
    pub once: Vec<Once>,
}
impl Tree {
    pub fn clear(&mut self) {
        self.nodes.clear();
        self.once.clear();
        self.nodes.push(Node { prev: ROOT, depth: 0, kind: NodeKind::Root });
    }
    pub fn push(&mut self, prev: u32, kind: NodeKind) -> u32 {
        if let NodeKind::Fact(Arena::TRUE) = kind {
            return prev;
        }
        let depth = self.nodes[prev as usize].depth + 1;
        self.nodes.push(Node { prev, depth, kind });
        self.nodes.len() as u32 - 1
    }
    pub fn known(&self, node: u32, loops: &[Loop]) -> NodeKind {
        match self.nodes[node as usize].kind {
            NodeKind::Once(i) => {
                let once = &self.once[i as usize];
                let holds = once.kept.iter().all(|(l, f)| loops[*l as usize].kept.contains(f));
                if holds { NodeKind::Fact(once.then) } else { NodeKind::Root }
            }
            kind => kind,
        }
    }
    pub fn leads_to(&self, from: u32, mut n: u32) -> bool {
        while n > from {
            n = self.nodes[n as usize].prev;
        }
        n == from
    }
    pub fn between(&self, mut n: u32, base: u32) -> Vec<u32> {
        let mut v = vec![];
        while n != base && n != ROOT {
            v.push(n);
            n = self.nodes[n as usize].prev;
        }
        v.reverse();
        v
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    Check(ExprId, Need),
    Unreachable(ExprId),
    Exact(ExprId),
    Raw(u32),
    Requires { call: Span, clause: Span, callee: DefId },
    Checked(ExprId),
    Ensures { at: Span, clause: Span, promised: DefId },
    Entry(Span),
    Preserved(Span),
    Decreases(Span),
    Assert(ExprId),
    Law(Span),
    Exists { at: ExprId, lack: Lack, within: ExprId },
    Inherited { clause: Span, promised: DefId },
    Unsupported(Span, &'static str),
    Handled { at: Span, service: dream_thir::Ty, by: dream_thir::Ty },
    Valid { at: Span, clause: Span, of: DefId, path: Symbol, when: When },
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum When {
    Built,
    Passed,
    Returned,
    Left,
    Failed,
    Yielded,
    Captured,
    Deferred,
    Lent,
}
impl Why {
    pub fn is_contract(&self) -> bool {
        !matches!(self, Why::Check(..) | Why::Unreachable(_) | Why::Exact(_) | Why::Checked(_) | Why::Raw(_))
    }
}

#[derive(Clone, Debug)]
pub struct Obligation {
    pub node: u32,
    pub goal: T,
    pub why: Why,
    pub scene: u32,
    pub runs_with: ExprId,
}

#[derive(Clone, Debug)]
pub struct Loop {
    pub before: u32,
    pub first: T,
    pub heads: Vec<T>,
    pub entry: Vec<T>,
    pub leaves: Vec<T>,
    pub index: Option<T>,
    pub trips: (i128, i128),
    pub growth: Vec<(T, (i128, i128))>,
    pub inner: u32,
    pub backs: Vec<(u32, Vec<T>)>,
    pub obligations: (u32, u32),
    pub hints: Vec<T>,
    pub wanted: Vec<T>,
    pub whole: Vec<T>,
    pub settled: bool,
    pub kept: Vec<T>,
    pub pool: Option<(Vec<T>, FxHashSet<T>)>,
}

#[derive(Clone)]
pub enum Named {
    Alike,
    Arguments(Vec<ExprId>),
    Value(Symbol),
}
#[derive(Clone)]
pub struct Clause<'p> {
    pub frame: Rc<Frame<'p>>,
    pub expr: ExprId,
    pub named: Named,
    pub given: Vec<T>,
    pub each: Vec<T>,
}
impl<'p> Clause<'p> {
    pub fn of(frame: &Rc<Frame<'p>>, expr: ExprId, named: Named) -> Clause<'p> {
        Clause { frame: frame.clone(), expr, named, given: vec![], each: vec![] }
    }
}
pub struct Scene<'p> {
    pub own: Rc<Frame<'p>>,
    pub clause: Option<Clause<'p>>,
}
