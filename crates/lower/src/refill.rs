use crate::scan::{children, root_local};
use dream_base::{BitSet, FxHashSet};
use dream_thir::order;
use dream_thir::*;

struct Refill<'a> {
    b: &'a Body,
    program: &'a Program,
    assigned: BitSet,
    moved: BitSet,
    refilled: BitSet,
    open: Vec<Turnings>,
    used_up: BitSet,
}

#[derive(Default)]
struct Turnings {
    declared: FxHashSet<LocalId>,
    moved: Vec<LocalId>,
    assigned: FxHashSet<LocalId>,
}

pub fn refilled(program: &Program, b: &Body) -> BitSet {
    let mut s = Refill { b, program, assigned: BitSet::default(), moved: BitSet::default(), refilled: BitSet::default(), open: vec![], used_up: BitSet::default() };
    let mut any = false;
    for x in &b.exprs.raw {
        if let ExprKind::Assign { place, .. } = x.kind
            && let Some(l) = root_local(b, place)
        {
            s.assigned.insert(l.0 as usize);
            any = true;
        }
    }
    if any && b.value.0.is_some() {
        s.expr(b.value.0, false);
    }
    s.refilled
}

pub fn emptied_closures(program: &Program, b: &Body) -> BitSet {
    let mut emptied = BitSet::default();
    loop {
        let mut more = false;
        for (id, c) in b.closures.raw.iter().enumerate() {
            if emptied.contains(id) {
                continue;
            }
            let mut assigned = BitSet::default();
            c.captures.iter().filter(|x| x.mode == Mode::Move && !x.ghost).for_each(|x| _ = assigned.insert(x.local.0 as usize));
            if assigned.count() == 0 {
                continue;
            }
            let mut s = Refill { b, program, assigned, moved: BitSet::default(), refilled: BitSet::default(), open: vec![], used_up: emptied.clone() };
            s.expr(c.body, false);
            if c.captures.iter().any(|x| s.moved.contains(x.local.0 as usize)) {
                emptied.insert(id);
                more = true;
            }
        }
        if !more || b.closures.raw.len() < 2 {
            return emptied;
        }
    }
}

pub fn taken_by(program: &Program, b: &Body, emptied: &BitSet, c: ClosureId) -> BitSet {
    let mut assigned = BitSet::default();
    b.closures[c].captures.iter().for_each(|x| _ = assigned.insert(x.local.0 as usize));
    let mut s = Refill { b, program, assigned, moved: BitSet::default(), refilled: BitSet::default(), open: vec![], used_up: emptied.clone() };
    s.expr(b.closures[c].body, false);
    s.moved
}

impl Refill<'_> {
    fn is_place(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].kind, ExprKind::Local(_) | ExprKind::Field(..) | ExprKind::Index(..))
    }
    fn shows_a_place(&self, mut e: ExprId) -> bool {
        while let ExprKind::Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice | Coercion::StringToStr, x) = self.b.exprs[e].kind {
            e = x;
        }
        self.is_place(e)
    }
    fn hand_over(&mut self, l: LocalId) {
        if self.assigned.contains(l.0 as usize) {
            self.moved.insert(l.0 as usize);
            if let Some(turning) = self.open.last_mut() {
                turning.moved.push(l);
            }
        }
    }
    fn refill(&mut self, place: ExprId) {
        let Some(l) = root_local(self.b, place) else { return };
        if self.moved.contains(l.0 as usize) {
            self.refilled.insert(l.0 as usize);
        }
        if let Some(turning) = self.open.last_mut() {
            turning.assigned.insert(l);
        }
    }
    fn turning(&mut self, pat: PatId, inner: &[ExprId]) {
        self.open.push(Turnings::default());
        if pat.is_some() {
            self.declare(pat);
        }
        inner.iter().for_each(|x| self.expr(*x, false));
        let done = self.open.pop().expect("the turning was opened above");
        for l in done.moved {
            if done.declared.contains(&l) {
                continue;
            }
            if done.assigned.contains(&l) {
                self.refilled.insert(l.0 as usize);
            }
            if let Some(around) = self.open.last_mut() {
                around.moved.push(l);
            }
        }
        if let Some(around) = self.open.last_mut() {
            around.assigned.extend(done.assigned);
        }
    }
    fn declare(&mut self, pat: PatId) {
        let b = self.b;
        match b.pats[pat].kind {
            PatKind::Bind { local, sub } => {
                if let Some(turning) = self.open.last_mut() {
                    turning.declared.insert(local);
                }
                if sub.is_some() {
                    self.declare(sub);
                }
            }
            PatKind::Variant { fields, .. } | PatKind::Struct { fields } => b.field_pats[fields].iter().for_each(|f| self.declare(f.1)),
            PatKind::Tuple(l) | PatKind::Or(l) | PatKind::IterSeq { items: l, .. } => b.pat_lists[l].iter().for_each(|p| self.declare(*p)),
            PatKind::ErrorCase { pat, .. } => self.declare(pat),
            PatKind::Seq { before, rest, has_rest, after } => {
                b.pat_lists[before].iter().chain(&b.pat_lists[after]).for_each(|p| self.declare(*p));
                if has_rest && rest.is_some() {
                    self.declare(rest);
                }
            }
            PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {}
        }
    }
    fn stmt(&mut self, s: &Stmt) {
        match s.kind {
            StmtKind::Let { pat, init, els, mode } => {
                if init.is_some() {
                    self.expr(init, mode != Mode::Move);
                }
                if els.is_some() {
                    self.expr(els, false);
                }
                self.declare(pat);
            }
            StmtKind::Expr(x) => self.expr(x, self.is_place(x)),
            _ => crate::scan::stmt_children(s, &mut |x| self.expr(x, false)),
        }
    }
    fn expr(&mut self, e: ExprId, viewed: bool) {
        let b = self.b;
        if self.is_place(e)
            && !viewed
            && let Some(l) = root_local(b, e)
            && self.assigned.contains(l.0 as usize)
            && !dream_sema::resolve::is_copy(self.program, b.exprs[e].ty)
        {
            self.hand_over(l);
        }
        match b.exprs[e].kind {
            ExprKind::Len(x) => self.expr(x, self.shows_a_place(x)),
            ExprKind::Field(x, _) | ExprKind::Is(x, ..) => self.expr(x, self.is_place(x)),
            ExprKind::Coerce(_, x) => self.expr(x, viewed),
            ExprKind::Index(x, i) => {
                self.expr(x, self.shows_a_place(x));
                self.expr(i, false);
            }
            ExprKind::Assign { place, value } => {
                self.expr(value, false);
                self.expr(place, true);
                self.refill(place);
            }
            ExprKind::Binary(_, _, x, y) => {
                self.expr(x, true);
                self.expr(y, true);
            }
            ExprKind::AssignOp { place, value, .. } => {
                self.expr(place, true);
                self.expr(value, true);
            }
            ExprKind::Slice { .. } => order::turns(b, e, &mut |_, _, x| self.expr(x, true)),
            ExprKind::Interp { parts, .. } => order::parts(&b.interp[parts], &mut |_, _, x| self.expr(x, true)),
            ExprKind::Call { callee, args, .. } => {
                let is_used_up = |x: ExprId| matches!(b.exprs[x].ty.kind(), TyKind::Closure(_, id, _) if self.used_up.contains(id as usize));
                let called = if let Callee::Value(v) = callee { Some((v, !is_used_up(v))) } else { None };
                let handed: Vec<(ExprId, bool)> = b.args[args].iter().map(|a| (a.value, a.mode != Mode::Move && !is_used_up(a.value))).collect();
                called.into_iter().chain(handed).for_each(|(x, is_viewed)| self.expr(x, is_viewed));
            }
            ExprKind::Closure(c) => {
                b.closures[c].copies.iter().for_each(|x| self.expr(x.1, false));
                for x in b.closures[c].captures.iter().filter(|x| x.mode == Mode::Move) {
                    self.hand_over(x.local);
                }
                self.expr(b.closures[c].body, false);
            }
            ExprKind::Block { stmts, tail } => {
                let late = |s: &&Stmt| matches!(s.kind, StmtKind::Defer(_));
                b.stmts[stmts].iter().filter(|s| !late(s)).for_each(|s| self.stmt(s));
                if tail.is_some() {
                    self.expr(tail, viewed);
                }
                b.stmts[stmts].iter().filter(late).for_each(|s| self.stmt(s));
            }
            ExprKind::Match { scrut: value, arms, .. } | ExprKind::Catch { value, arms } | ExprKind::CatchResult { value, arms } => {
                self.expr(value, matches!(b.exprs[e].kind, ExprKind::Match { mode, .. } if mode != Mode::Move));
                for a in &b.arms[arms] {
                    self.declare(a.pat);
                    if a.guard.is_some() {
                        self.expr(a.guard, false);
                    }
                    self.expr(a.body, viewed);
                }
            }
            ExprKind::Loop { body, .. } => self.turning(PatId::NONE, &[body]),
            ExprKind::While { cond, body, .. } => self.turning(PatId::NONE, &[cond, body]),
            ExprKind::For { pat, iter, body, mode, .. } => {
                self.expr(iter, mode != Mode::Move);
                self.turning(pat, &[body]);
            }
            _ => children(b, e, &mut |x| self.expr(x, false)),
        }
    }
}
