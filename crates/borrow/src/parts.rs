use crate::check::{Checker, Operand};
use crate::path::Path;
use crate::props::{CHANNELS, CONFINED, EXCLUSIVE, HOLDS_RUNS, ITERATOR, MAY_BE_TASKS, REFS, SHARED, TASKS, TASKS_BEHIND, V0, V1, is_scalar};
use crate::token::{Death, NOWHERE, Token};
use dream_base::BitSet;
use dream_thir::*;

const VIEWS: u32 = V0 | V1;
const RUNS_ON: u32 = EXCLUSIVE | ITERATOR | HOLDS_RUNS | TASKS | TASKS_BEHIND | MAY_BE_TASKS;
const TAKES_VIEWS: u32 = SHARED | CHANNELS | REFS | EXCLUSIVE | HOLDS_RUNS | CONFINED;

#[derive(Default)]
pub struct Parts {
    asked: BitSet,
    watched: Vec<(ExprId, Operand)>,
    stay: BitSet,
    change: BitSet,
}
impl Parts {
    #[inline]
    pub fn none_are_watched(&self) -> bool {
        self.watched.is_empty()
    }
    pub fn count(&self) -> usize {
        self.watched.len()
    }
    pub fn that_stay(&mut self) -> BitSet {
        let mut stay = std::mem::take(&mut self.stay);
        stay.subtract(&self.change);
        stay
    }
}

pub fn part_of(b: &Body, mut e: ExprId) -> ExprId {
    loop {
        match b.exprs[e].kind {
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Coerce(Coercion::ToView | Coercion::VecToSlice | Coercion::ArrayToSlice, x) => e = x,
            ExprKind::Call { .. } => return e,
            _ => return ExprId::NONE,
        }
    }
}

impl Checker<'_> {
    pub fn asks_for_a_part(&mut self, e: ExprId) {
        let call = part_of(self.b, e);
        if call.is_some() && !is_scalar(self.ty(call)) && self.is_copy(self.ty(call)) {
            self.parts.asked.insert(call.0 as usize);
        }
    }
    pub fn watch_what_a_part_is_of(&mut self, call: ExprId, first: usize) {
        if !self.parts.asked.contains(call.0 as usize) {
            return;
        }
        let of = self.pending[first..].to_vec();
        if self.reach && of.iter().all(|op| op.poison == 0 && !self.is_of_no_origin(op.expr) && self.lies_in_a_variable(op)) {
            self.parts.watched.extend(of.into_iter().map(|op| (call, op)));
        }
    }
    fn lies_in_a_variable(&self, op: &Operand) -> bool {
        if op.mode != Mode::Read {
            return op.place.is_none() && is_scalar(op.ty) && op.val.is_none();
        }
        let lent = op.place.map_or(op.val.top, |p| p.lent);
        let is_known = match op.place {
            Some(p) if p.root != NOWHERE => self.is_body_local(p.root) && !self.is_handler_self(LocalId(p.root)),
            _ => !lent.is_empty(),
        };
        let tokens = [lent, op.val.top, op.val.deep, op.val.owned];
        is_known
            && tokens.into_iter().flat_map(|s| self.s.sets.get(s)).all(|t| match self.s.tokens.all[*t as usize] {
                Token::Loan { root, .. } => self.is_body_local(root),
                Token::Param { local, .. } => !self.is_handler_self(local),
                Token::Region { .. } | Token::Caller { .. } => true,
            })
    }
    pub fn parts_change(&mut self, root: u32, path: Path, death: Death) {
        for (call, op) in &self.parts.watched {
            let s = &mut *self.s;
            let lies_there = death != Death::Read && op.place.is_some_and(|p| p.root == root && p.path.overlaps(path));
            let sets = [op.place.map_or(op.val.top, |p| p.lent), op.val.top, op.val.deep, op.val.owned];
            if lies_there || sets.into_iter().any(|x| s.tokens.hit(&s.sets, x, root, path, death).is_some()) {
                self.parts.change.insert(call.0 as usize);
            }
        }
    }
    pub fn parts_of_a_call(&mut self, e: ExprId, from: usize, first: usize) {
        if self.parts.count() == from {
            return;
        }
        let ExprKind::Call { args, fails, jumps, .. } = self.b.exprs[e].kind else { return };
        let given = self.props(self.ty(e)) | self.props(fails);
        let mut outlive = jumps || given & RUNS_ON != 0;
        for (i, a) in self.b.args[args].iter().enumerate() {
            let op = self.pending[first + i];
            let k = self.props(if let (Mode::Mut, TyKind::Slice(x)) = (a.mode, op.ty.kind()) { x } else { op.ty });
            let is_a_variable = a.mode == Mode::Mut && k & TAKES_VIEWS == 0 && op.place.is_some_and(|p| p.root != NOWHERE && self.is_body_local(p.root));
            outlive |= k & VIEWS != 0 && !is_a_variable && (a.mode != Mode::Read || k & TAKES_VIEWS != 0);
        }
        if outlive || given & VIEWS == 0 {
            self.parts_are_used_up(from, outlive);
        }
    }
    pub fn parts_end_with(&mut self, from: usize, e: ExprId) {
        if self.parts.count() > from {
            let gives_views = e.is_some() && self.props(self.ty(e)) & (VIEWS | RUNS_ON) != 0;
            self.parts_are_used_up(from, gives_views);
        }
    }
    pub fn parts_are_used_up(&mut self, from: usize, outlive: bool) {
        for (call, _) in self.parts.watched.split_off(from) {
            let to = if outlive || self.is_still_seen(call) { &mut self.parts.change } else { &mut self.parts.stay };
            to.insert(call.0 as usize);
        }
    }
    fn is_still_seen(&mut self, call: ExprId) -> bool {
        let Some(root) = self.temps.get(&call).copied() else { return true };
        let s = &mut *self.s;
        self.holders.iter().any(|h| {
            let c = s.state.cells[*h as usize];
            [c.place, c.val.top, c.val.deep, c.val.owned].into_iter().any(|x| s.tokens.hit(&s.sets, x, root, Path::ROOT, Death::ScopeEnd).is_some())
        })
    }
}
