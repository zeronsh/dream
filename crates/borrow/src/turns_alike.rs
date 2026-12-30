use dream_base::{BitSet, List, Span};
use dream_sema::resolve::is_copy;
use dream_thir::*;

const MOST_RUNS: usize = 8;
const MOST_NODES: usize = 4000;
const MOST_DEEP: usize = 8;
const MADE_BY_A_KERNEL: [&str; 2] = ["with", "times"];

pub struct TurnsAlike {
    pub forms: [DefId; 3],
    pub on: Arg,
    pub runs: Vec<ExprId>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Looks,
    Takes,
    Changes,
}

struct Walk<'a> {
    p: &'a Program,
    b: &'a Body,
    bound: BitSet,
    loops: Vec<LoopId>,
    changed: Vec<ExprId>,
    looked_at: Vec<ExprId>,
    forms: Option<[DefId; 3]>,
    on: Option<Arg>,
    runs: Vec<ExprId>,
    buffers: Vec<ExprId>,
    nodes: usize,
}

pub fn turns_alike(p: &Program, b: &Body, e: ExprId, is_made_by_std: &dyn Fn(Span) -> bool) -> Option<TurnsAlike> {
    if p.in_turns.is_empty() {
        return None;
    }
    let mut w = Walk { p, b, bound: BitSet::new(b.locals.len()), loops: vec![], changed: vec![], looked_at: vec![], forms: None, on: None, runs: vec![], buffers: vec![], nodes: 0 };
    w.a_loop(e, true, is_made_by_std)?;
    let (forms, on) = (w.forms?, w.on?);
    let stays = |x: ExprId| w.is_the_same_in_each_turn(x) && w.changed.iter().all(|c| are_apart(b, x, *c));
    let is_left_alone = stays(on.value) && w.looked_at.iter().chain(&w.buffers).all(|x| are_apart(b, on.value, *x));
    (is_left_alone && w.buffers.iter().all(|x| stays(*x))).then_some(TurnsAlike { forms, on, runs: w.runs })
}

fn strip(b: &Body, mut e: ExprId) -> ExprId {
    while let ExprKind::Coerce(_, x) = b.exprs[e].kind {
        e = x;
    }
    e
}

fn steps(b: &Body, e: ExprId) -> Option<(LocalId, Vec<u32>)> {
    let (mut e, mut fields) = (strip(b, e), vec![]);
    loop {
        match b.exprs[e].kind {
            ExprKind::Local(l) => {
                fields.reverse();
                return Some((l, fields));
            }
            ExprKind::Field(x, f) => {
                fields.push(f);
                e = strip(b, x);
            }
            ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } | ExprKind::Len(x) => {
                fields.clear();
                e = strip(b, x);
            }
            _ => return None,
        }
    }
}

fn is_a_name_or_its_field(b: &Body, e: ExprId) -> bool {
    match b.exprs[strip(b, e)].kind {
        ExprKind::Local(_) => true,
        ExprKind::Field(x, _) => is_a_name_or_its_field(b, x),
        _ => false,
    }
}

fn is_made_of_numbers(p: &Program, t: Ty, depth: usize) -> bool {
    match t.kind() {
        TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Simd(..) => true,
        TyKind::Array(x, _) => is_made_of_numbers(p, x, depth),
        TyKind::Tuple(all) => all.iter().all(|x| is_made_of_numbers(p, *x, depth)),
        TyKind::Adt(d, args) if depth < MOST_DEEP => {
            let numbers = |a: &Adt| a.variants.iter().flat_map(|v| &v.fields).all(|f| is_made_of_numbers(p, f.ty.subst(args), depth + 1));
            is_copy(p, t) && p.adts.get(&d).is_some_and(numbers)
        }
        _ => false,
    }
}

fn are_apart(b: &Body, x: ExprId, y: ExprId) -> bool {
    match (steps(b, x), steps(b, y)) {
        (Some((l, a)), Some((k, c))) => l != k || a.iter().zip(&c).any(|(f, g)| f != g),
        _ => false,
    }
}

impl Walk<'_> {
    fn is_the_same_in_each_turn(&self, e: ExprId) -> bool {
        match self.b.exprs[e].kind {
            ExprKind::Local(l) => !self.bound.contains(l.0 as usize),
            ExprKind::Field(x, _) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, x) => self.is_the_same_in_each_turn(x),
            ExprKind::Index(x, i) => {
                let is_fixed = match self.b.exprs[strip(self.b, i)].kind {
                    ExprKind::Int(_) => true,
                    ExprKind::Local(l) => !self.bound.contains(l.0 as usize) && !self.b.locals[l].may_change(),
                    _ => false,
                };
                is_fixed && self.is_the_same_in_each_turn(x)
            }
            _ => false,
        }
    }
    fn binds(&mut self, q: PatId) {
        let b = self.b;
        pat_nodes(b, q, &mut |q| {
            if let PatKind::Bind { local, .. } = b.pats[q].kind {
                self.bound.insert(local.0 as usize);
            }
        });
    }
    fn a_loop(&mut self, e: ExprId, is_ours: bool, std: &dyn Fn(Span) -> bool) -> Option<()> {
        let (id, body) = match self.b.exprs[e].kind {
            ExprKind::Loop { id, body, .. } if !is_ours => (id, body),
            ExprKind::While { id, cond, body, .. } => {
                self.see(cond, Use::Looks, false, std)?;
                (id, body)
            }
            ExprKind::For { id, pat, iter, source: IterSource::Range | IterSource::Slice | IterSource::Array, mode, body, .. } => {
                self.opened(iter, mode, std)?;
                self.binds(pat);
                (id, body)
            }
            _ => return None,
        };
        if !is_ours {
            self.loops.push(id);
        }
        self.see(body, Use::Looks, is_ours, std)
    }
    fn opened(&mut self, e: ExprId, mode: Mode, std: &dyn Fn(Span) -> bool) -> Option<()> {
        self.see(e, used(mode), false, std)
    }
    fn place(&mut self, e: ExprId, how: Use, std: &dyn Fn(Span) -> bool) -> Option<()> {
        let mut x = e;
        loop {
            match self.b.exprs[x].kind {
                ExprKind::Local(_) => break,
                ExprKind::Field(y, _) | ExprKind::Coerce(_, y) | ExprKind::Len(y) => x = y,
                ExprKind::Index(y, i) => {
                    self.see(i, Use::Looks, false, std)?;
                    x = y;
                }
                ExprKind::Slice { base, lo, hi, .. } => {
                    for i in [lo, hi].into_iter().filter(|i| i.is_some()) {
                        self.see(i, Use::Looks, false, std)?;
                    }
                    x = base;
                }
                _ => return self.see(x, Use::Looks, false, std),
            }
        }
        let is_changed = how == Use::Changes || how == Use::Takes && !is_copy(self.p, self.b.exprs[e].ty);
        if is_changed { self.changed.push(e) } else { self.looked_at.push(e) }
        Some(())
    }
    fn all(&mut self, all: impl IntoIterator<Item = ExprId>, how: Use, std: &dyn Fn(Span) -> bool) -> Option<()> {
        all.into_iter().filter(|x| x.is_some()).try_for_each(|x| self.see(x, how, false, std))
    }
    fn is_quiet(&self, def: DefId, args: &[Arg]) -> bool {
        let is_a_callback = |t: Ty| matches!(t.kind(), TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Any(_)) || crate::holds_callback(self.p, t, false);
        self.p.fns.get(&def).is_some_and(|s| s.needs.is_empty() && s.shared.is_empty() && s.generator.is_none()) && !args.iter().any(|a| is_a_callback(self.b.exprs[a.value].ty))
    }
    fn a_run(&mut self, e: ExprId, forms: [DefId; 3], args: &[Arg], std: &dyn Fn(Span) -> bool) -> Option<()> {
        let [on, what] = *args else { return None };
        let is_the_same_work = is_a_name_or_its_field(self.b, on.value) && self.on.is_none_or(|x| steps(self.b, x.value) == steps(self.b, on.value));
        if self.runs.len() == MOST_RUNS || self.forms.is_some_and(|f| f != forms) || !is_the_same_work {
            return None;
        }
        let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = self.b.exprs[strip(self.b, what.value)].kind else { return None };
        let made = &self.p.defs[def];
        if !std(made.span) || !MADE_BY_A_KERNEL.contains(&made.name.as_str()) || !self.is_quiet(def, &self.b.args[args]) {
            return None;
        }
        for a in &self.b.args[args] {
            if is_made_of_numbers(self.p, self.b.exprs[a.value].ty, 0) {
                self.see(a.value, Use::Takes, false, std)?;
            } else {
                self.buffers.push(a.value);
            }
        }
        (self.forms, self.on) = (Some(forms), Some(on));
        self.runs.push(e);
        Some(())
    }
    fn call(&mut self, e: ExprId, callee: Callee, args: List<Arg>, is_certain: bool, std: &dyn Fn(Span) -> bool) -> Option<()> {
        let args = &self.b.args[args];
        let def = match callee {
            Callee::Fn { def, .. } | Callee::Trait { method: def, .. } => def,
            Callee::Service { .. } | Callee::Value(_) => return None,
        };
        if let Some(forms) = self.p.in_turns.get(&def).copied() {
            return if is_certain { self.a_run(e, forms, args, std) } else { None };
        }
        if !self.is_quiet(def, args) {
            return None;
        }
        args.iter().try_for_each(|a| self.see(a.value, used(a.mode), false, std))
    }
    fn block(&mut self, stmts: List<Stmt>, tail: ExprId, how: Use, is_certain: bool, std: &dyn Fn(Span) -> bool) -> Option<()> {
        for s in &self.b.stmts[stmts] {
            match s.kind {
                StmtKind::Let { pat, init, els, mode } if els.is_none() => {
                    if init.is_some() {
                        self.opened(init, mode, std)?;
                    }
                    self.binds(pat);
                }
                StmtKind::Expr(x) => self.see(x, Use::Looks, is_certain, std)?,
                StmtKind::Ghost(_) => {}
                _ => return None,
            }
        }
        if tail.is_some() { self.see(tail, how, is_certain, std) } else { Some(()) }
    }
    fn see(&mut self, e: ExprId, how: Use, is_certain: bool, std: &dyn Fn(Span) -> bool) -> Option<()> {
        use ExprKind::*;
        self.nodes += 1;
        if self.nodes > MOST_NODES {
            return None;
        }
        let b = self.b;
        match b.exprs[e].kind {
            Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Wide(_) | Const(..) | ConstParam(_) => Some(()),
            Coerce(Coercion::ToGhost, _) => Some(()),
            Local(_) | Field(..) | Index(..) | Slice { .. } | Len(_) => self.place(e, how, std),
            Coerce(Coercion::ArrayToSlice | Coercion::VecToSlice | Coercion::StringToStr | Coercion::ToView | Coercion::Subset | Coercion::ToMut | Coercion::Reveal, x) => self.see(x, how, false, std),
            Unary(_, _, x) | Cast(x) | Repeat(x, _) => self.see(x, Use::Takes, false, std),
            Binary(_, _, x, y) | Logic(_, x, y) => self.all([x, y], Use::Looks, std),
            Is(x, mode, q) => {
                self.binds(q);
                self.opened(x, mode, std)
            }
            Adt { fields, base, .. } => {
                b.field_inits[fields].iter().try_for_each(|i| self.see(i.value, used(i.mode), false, std))?;
                self.all([base], Use::Takes, std)
            }
            Tuple(l) | Array(l) => self.all(b.expr_lists[l].iter().copied(), Use::Takes, std),
            Range { lo, hi, .. } => self.all([lo, hi], Use::Takes, std),
            Call { callee, args, fails, jumps } if !jumps && matches!(fails.kind(), TyKind::ErrorSet(all) if all.is_empty()) => self.call(e, callee, args, is_certain, std),
            Block { stmts, tail } => self.block(stmts, tail, how, is_certain, std),
            If { cond, then, els } => {
                self.see(cond, Use::Looks, false, std)?;
                self.all([then, els], how, std)
            }
            Match { scrut, mode, arms } => {
                self.opened(scrut, mode, std)?;
                for a in &b.arms[arms] {
                    self.binds(a.pat);
                    self.all([a.guard], Use::Looks, std)?;
                    self.see(a.body, how, false, std)?;
                }
                Some(())
            }
            Loop { .. } | While { .. } | For { .. } => self.a_loop(e, false, std),
            Break { id, value } if self.loops.contains(&id) => self.all([value], Use::Takes, std),
            Continue { id } if self.loops.contains(&id) => Some(()),
            Assign { place, value } => {
                self.see(value, Use::Takes, false, std)?;
                self.see(place, Use::Changes, false, std)
            }
            AssignOp { place, value, .. } => {
                self.see(place, Use::Changes, false, std)?;
                self.see(value, Use::Takes, false, std)
            }
            _ => None,
        }
    }
}

fn used(mode: Mode) -> Use {
    match mode {
        Mode::Read => Use::Looks,
        Mode::Move => Use::Takes,
        Mode::Mut => Use::Changes,
    }
}
