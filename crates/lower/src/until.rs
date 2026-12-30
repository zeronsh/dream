use dream_base::FxHashMap;
use dream_thir::order::{children, stmt_children};
use dream_thir::*;

pub struct BoxThatStays {
    pub made: ExprId,
    pub statements: Vec<ExprId>,
}

pub fn boxed_closure(b: &Body, e: ExprId) -> Option<ClosureId> {
    let TyKind::Fn(f) = b.exprs[e].ty.kind() else { return None };
    if f.kind != FnKind::Owned {
        return None;
    }
    match b.exprs[e].kind {
        ExprKind::Closure(c) => Some(c),
        ExprKind::Coerce(Coercion::Closure, x) => match b.exprs[x].kind {
            ExprKind::Closure(c) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

pub fn boxes_that_stay(p: &Program, b: &Body, types: &Types<'_>, stays: &dyn Fn(ClosureId) -> bool) -> Vec<BoxThatStays> {
    let boxes: Vec<ExprId> = b.exprs.iter_enumerated().map(|x| x.0).filter(|e| boxed_closure(b, *e).is_some_and(|c| stays(c) && takes_no_closure(p, b, c))).collect();
    if boxes.is_empty() {
        return vec![];
    }
    let ways = Ways::of(p, b, types.is_alloc);
    let is_held_alone = |e: ExprId| {
        ways.met_a_reader.set(false);
        ways.nobody_else_holds(e) && (!ways.met_a_reader.get() || ways.statement_that_shows_nothing(e, types).is_some())
    };
    let found = boxes.into_iter().filter(|e| is_held_alone(*e)).map(|made| BoxThatStays { made, statements: ways.statements_around(made) });
    found.filter(|x| !x.statements.is_empty()).collect()
}

fn takes_no_closure(p: &Program, b: &Body, c: ClosureId) -> bool {
    b.closures[c].captures.iter().all(|q| q.ghost || !may_hold_a_closure(p, b.locals[q.local].ty, &mut vec![]))
}

fn may_hold_a_closure(p: &Program, t: Ty, seen: &mut Vec<Ty>) -> bool {
    match t.kind() {
        TyKind::Fn(_) | TyKind::Closure(..) | TyKind::Opaque(..) | TyKind::Any(_) | TyKind::Param(..) => true,
        TyKind::Tuple(ts) | TyKind::ErrorSet(ts) => ts.iter().any(|t| may_hold_a_closure(p, *t, seen)),
        TyKind::Array(x, _) | TyKind::Slice(x) | TyKind::View(x) | TyKind::MutRef(x) | TyKind::Ptr(x) => may_hold_a_closure(p, x, seen),
        TyKind::Adt(d, args) => {
            if seen.contains(&t) {
                return false;
            }
            if seen.len() > 40 {
                return true;
            }
            seen.push(t);
            args.iter().any(|t| may_hold_a_closure(p, *t, seen)) || p.adts.get(&d).is_none_or(|a| a.variants.iter().flat_map(|v| &v.fields).any(|f| may_hold_a_closure(p, f.ty.subst(args), seen)))
        }
        TyKind::Never | TyKind::Str | TyKind::Simd(..) | TyKind::ConstInt(_) | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => false,
        _ => t != Ty::UNIT,
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Above {
    Nothing,
    Expr(ExprId),
    Statement { block: ExprId, pat: PatId, is_plain: bool },
}

struct Ways<'a> {
    p: &'a Program,
    b: &'a Body,
    is_alloc: &'a dyn Fn(Ty) -> bool,
    above: FxHashMap<ExprId, Above>,
    met_a_reader: std::cell::Cell<bool>,
}

impl<'a> Ways<'a> {
    fn of(p: &'a Program, b: &'a Body, is_alloc: &'a dyn Fn(Ty) -> bool) -> Ways<'a> {
        let mut above = FxHashMap::default();
        for (e, x) in b.exprs.iter_enumerated() {
            children(b, e, &mut |c| _ = above.insert(c, Above::Expr(e)));
            let ExprKind::Block { stmts, tail } = x.kind else { continue };
            for s in &b.stmts[stmts] {
                let pat = if let StmtKind::Let { pat, .. } = s.kind { pat } else { PatId::NONE };
                let is_plain = matches!(s.kind, StmtKind::Let { els, .. } if els.is_none()) || matches!(s.kind, StmtKind::Expr(_) | StmtKind::Expect(_));
                stmt_children(s, &mut |c| _ = above.insert(c, Above::Statement { block: e, pat, is_plain }));
            }
            if tail.is_some() {
                above.insert(tail, Above::Statement { block: e, pat: PatId::NONE, is_plain: true });
            }
        }
        Ways { p, b, is_alloc, above, met_a_reader: Default::default() }
    }
    fn above(&self, e: ExprId) -> Above {
        self.above.get(&e).copied().unwrap_or(Above::Nothing)
    }
    fn holds(&self, t: Ty) -> bool {
        may_hold_a_closure(self.p, t, &mut vec![])
    }
    fn is_the_tail(&self, block: ExprId, e: ExprId) -> bool {
        matches!(self.b.exprs[block].kind, ExprKind::Block { tail, .. } if tail == e)
    }
    fn nobody_else_holds(&self, made: ExprId) -> bool {
        let b = self.b;
        let mut e = made;
        loop {
            let up = match self.above(e) {
                Above::Nothing => return false,
                Above::Statement { block, is_plain, .. } if self.is_the_tail(block, e) && is_plain => block,
                Above::Statement { pat, is_plain, .. } => return is_plain && pat.is_some() && e != made && self.is_only_looked_at_by_its_name(pat),
                Above::Expr(up) => up,
            };
            if let Some(l) = self.list_that_gets(up).filter(|x| x.1 == e).map(|x| x.0) {
                return matches!(b.locals[l].kind, LocalKind::Var) && self.is_only_looked_at(l);
            }
            let goes_on = match b.exprs[up].kind {
                ExprKind::Call { .. } => self.is_a_plain_call(up, e),
                ExprKind::Adt { base, .. } => base.is_none(),
                ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::VecLit(_) | ExprKind::Field(..) | ExprKind::Block { .. } => true,
                ExprKind::Index(of, _) => of == e,
                ExprKind::Coerce(c, _) => !matches!(c, Coercion::Boxed | Coercion::ToGhost),
                ExprKind::If { cond, .. } => cond != e,
                ExprKind::Match { scrut, .. } => scrut != e,
                _ => false,
            };
            if !goes_on {
                return false;
            }
            if !self.holds(b.exprs[up].ty) && matches!(b.exprs[up].kind, ExprKind::Call { .. }) {
                return true;
            }
            e = up;
        }
    }
    fn is_a_plain_call(&self, call: ExprId, with: ExprId) -> bool {
        let b = self.b;
        let ExprKind::Call { callee, args, jumps: false, .. } = b.exprs[call].kind else { return false };
        let others = b.args[args].iter().filter(|a| a.value != with);
        let keeps_nothing = match callee {
            Callee::Fn { def, .. } => self.p.sig(def).needs.iter().all(|n| (self.is_alloc)(*n)),
            Callee::Value(f) => f == with || !self.holds(b.exprs[f].ty),
            _ => false,
        };
        keeps_nothing && others.into_iter().all(|a| a.mode != Mode::Mut && (!self.holds(b.exprs[a.value].ty) || self.is_a_reader(a.value))) && b.args[args].iter().all(|a| a.value != with || a.mode != Mode::Mut)
    }
    fn is_a_reader(&self, e: ExprId) -> bool {
        self.met_a_reader.set(true);
        let b = self.b;
        let takes_and_gives = |q: ExprId| match b.exprs[q].ty.kind() {
            TyKind::Fn(f) => f.params.iter().any(|p| self.holds(p.1)) || self.holds(f.ret) || f.fails.iter().any(|t| self.holds(*t)),
            _ => true,
        };
        match written_as(b, e) {
            Some(Written::Closure(c)) => {
                let c = &b.closures[c];
                !c.params.iter().any(|q| self.holds(b.locals[q.local].ty)) && ![c.ret].iter().chain(&c.fails).any(|t| self.holds(*t)) && c.needs.iter().all(|n| (self.is_alloc)(*n)) && c.captures.iter().all(|q| q.ghost || !self.holds(b.locals[q.local].ty))
            }
            Some(Written::Function(def)) => self.p.sig(def).needs.iter().all(|n| (self.is_alloc)(*n)) && !takes_and_gives(e),
            None => false,
        }
    }
    fn is_only_looked_at_by_its_name(&self, pat: PatId) -> bool {
        let PatKind::Bind { local, sub } = self.b.pats[pat].kind else { return false };
        if sub.is_some() || matches!(self.b.locals[local].ty.kind(), TyKind::Fn(_) | TyKind::Closure(..)) {
            return false;
        }
        self.is_only_looked_at(local)
    }
    fn is_only_looked_at(&self, l: LocalId) -> bool {
        let b = self.b;
        if b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l)) {
            return false;
        }
        b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(x) if x == l)).all(|x| self.is_a_look(x.0))
    }
    fn list_that_gets(&self, call: ExprId) -> Option<(LocalId, ExprId)> {
        let b = self.b;
        let ExprKind::Call { callee: Callee::Fn { def, .. }, args, .. } = b.exprs[call].kind else { return None };
        let [list, value] = &b.args[args] else { return None };
        let ExprKind::Local(l) = b.exprs[list.value].kind else { return None };
        let is_a_list = matches!(b.locals[l].ty.kind(), TyKind::Adt(d, _) if self.p.path(d) == "std.vec.Vec");
        (list.mode == Mode::Mut && is_a_list && self.p.is_std(def) && self.p.defs[def].name.as_str() == "push").then_some((l, value.value))
    }
    fn is_a_look(&self, mut e: ExprId) -> bool {
        let b = self.b;
        let whole = e;
        loop {
            let Above::Expr(up) = self.above(e) else { return false };
            match b.exprs[up].kind {
                ExprKind::Field(..) | ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, _) => {}
                ExprKind::Index(of, _) if of == e => {}
                ExprKind::Len(_) => return true,
                ExprKind::Call { callee: Callee::Value(f), .. } if f == e => return !self.holds(b.exprs[up].ty),
                ExprKind::Call { .. } if e == whole && self.list_that_gets(up).is_some_and(|x| matches!(b.exprs[e].kind, ExprKind::Local(l) if l == x.0)) => return true,
                ExprKind::Call { args, .. } => {
                    let is_read = b.args[args].iter().all(|a| a.value != e || a.mode == Mode::Read || a.mode == Mode::Move && e == whole);
                    return is_read && self.is_a_plain_call(up, e) && !self.holds(b.exprs[up].ty);
                }
                ExprKind::For { iter, pat, mode, .. } if iter == e && (mode == Mode::Read || mode == Mode::Move && e == whole) => {
                    let PatKind::Bind { local, sub } = b.pats[pat].kind else { return false };
                    return sub.is_none() && !b.locals[local].mutable && self.is_only_called(local);
                }
                _ => return false,
            }
            e = up;
        }
    }
    fn is_only_called(&self, l: LocalId) -> bool {
        let b = self.b;
        let calls = |e: ExprId| match self.above(e) {
            Above::Expr(up) => matches!(b.exprs[up].kind, ExprKind::Call { callee: Callee::Value(f), .. } if f == e) && !self.holds(b.exprs[up].ty),
            _ => false,
        };
        !b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l)) && b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(x) if x == l)).all(|x| calls(x.0))
    }
    fn statements_around(&self, made: ExprId) -> Vec<ExprId> {
        let (b, mut e, mut out) = (self.b, made, vec![]);
        loop {
            match self.above(e) {
                Above::Nothing => return out,
                Above::Statement { block, is_plain, .. } => {
                    let ExprKind::Block { stmts, .. } = b.exprs[block].kind else { return out };
                    if !is_plain || b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { .. })) {
                        if is_plain {
                            out.push(e);
                        }
                        return out;
                    }
                    out.push(e);
                    e = block;
                }
                Above::Expr(up) => match b.exprs[up].kind {
                    ExprKind::Closure(_) | ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::Call { jumps: true, .. } => return out,
                    ExprKind::For { iter, .. } if iter != e => return out,
                    ExprKind::Break { id, .. } => {
                        let Some(around) = b.exprs.iter_enumerated().find(|x| matches!(x.1.kind, ExprKind::Loop { id: of, .. } if of == id)) else { return out };
                        e = around.0;
                    }
                    _ => e = up,
                },
            }
        }
    }
}

pub struct Types<'a> {
    pub is_alloc: &'a dyn Fn(Ty) -> bool,
    pub shows_nothing: &'a dyn Fn(Ty) -> bool,
}

pub fn named_closure(b: &Body, e: ExprId) -> Option<ClosureId> {
    match (b.exprs[e].kind, b.exprs[e].ty.kind()) {
        (ExprKind::Closure(c), TyKind::Closure(..)) if b.closures[c].moves => Some(c),
        _ => None,
    }
}

enum Written {
    Closure(ClosureId),
    Function(DefId),
}

fn written_as(b: &Body, e: ExprId) -> Option<Written> {
    match b.exprs[e].kind {
        ExprKind::Closure(c) if !b.closures[c].moves => Some(Written::Closure(c)),
        ExprKind::FnItem(def, _) => Some(Written::Function(def)),
        ExprKind::Coerce(Coercion::Closure, x) => written_as(b, x),
        _ => None,
    }
}

pub fn asked_closure(b: &Body, e: ExprId) -> Option<ClosureId> {
    boxed_closure(b, e).or_else(|| named_closure(b, e))
}

pub fn box_of_a_name(b: &Body, e: ExprId) -> Option<ClosureId> {
    let ExprKind::Coerce(Coercion::Closure, x) = b.exprs[e].kind else { return None };
    match (b.exprs[x].kind, b.exprs[x].ty.kind(), b.exprs[e].ty.kind()) {
        (ExprKind::Local(_), TyKind::Closure(_, c, _), TyKind::Fn(f)) if f.kind == FnKind::Owned => Some(ClosureId(c)),
        _ => None,
    }
}

pub fn closure_of_a_name(b: &Body, e: ExprId) -> Option<ClosureId> {
    named_closure(b, e).or_else(|| box_of_a_name(b, e))
}

pub fn names_that_stay(p: &Program, b: &Body, types: &Types<'_>, stays: &dyn Fn(ClosureId) -> bool) -> Vec<BoxThatStays> {
    let is_asked = |e: ExprId| named_closure(b, e).is_some_and(|c| stays(c) && takes_no_closure(p, b, c));
    if !b.exprs.iter_enumerated().any(|x| is_asked(x.0)) {
        return vec![];
    }
    let ways = Ways::of(p, b, types.is_alloc);
    let mut found = vec![];
    for (block, x) in b.exprs.iter_enumerated() {
        let ExprKind::Block { stmts, .. } = x.kind else { continue };
        let all = &b.stmts[stmts];
        for (at, s) in all.iter().enumerate() {
            let StmtKind::Let { pat, init, els, .. } = s.kind else { continue };
            if init.is_none() || els.is_some() || !is_asked(init) {
                continue;
            }
            let PatKind::Bind { local, sub } = b.pats[pat].kind else { continue };
            if sub.is_none() && !b.locals[local].mutable && ways.is_only_called_or_handed_on(local) && ways.nothing_shown_leaves(block, at, init, types) {
                let boxes = b.exprs.iter_enumerated().filter(|x| box_of_a_name(b, x.0).is_some() && matches!(x.1.kind, ExprKind::Coerce(_, y) if matches!(b.exprs[y].kind, ExprKind::Local(l) if l == local)));
                let boxes: Vec<ExprId> = boxes.map(|x| x.0).collect();
                if boxes.iter().any(|made| ways.is_below_a_provide_in(block, *made)) {
                    continue;
                }
                found.push(BoxThatStays { made: init, statements: vec![init] });
                found.extend(boxes.into_iter().map(|made| BoxThatStays { made, statements: vec![init] }));
            }
        }
    }
    for (made, _) in b.exprs.iter_enumerated().filter(|x| is_asked(x.0)) {
        if !matches!(ways.above(made), Above::Expr(up) if matches!(b.exprs[up].kind, ExprKind::Call { .. })) || !ways.nobody_else_holds(made) {
            continue;
        }
        if let Some(statement) = ways.statement_that_shows_nothing(made, types) {
            found.push(BoxThatStays { made, statements: vec![statement] });
        }
    }
    found
}

impl Ways<'_> {
    fn statement_that_shows_nothing(&self, made: ExprId, types: &Types<'_>) -> Option<ExprId> {
        let b = self.b;
        let statement = self.statements_around(made).first().copied()?;
        let Above::Statement { block, .. } = self.above(statement) else { return None };
        let ExprKind::Block { stmts, .. } = b.exprs[block].kind else { return None };
        let mut at = b.stmts[stmts].len();
        for (i, s) in b.stmts[stmts].iter().enumerate() {
            stmt_children(s, &mut |x| if x == statement {
                at = i;
            });
        }
        self.nothing_shown_leaves(block, at, made, types).then_some(statement)
    }
    fn is_below_a_provide_in(&self, block: ExprId, made: ExprId) -> bool {
        let mut e = made;
        while e != block {
            e = match self.above(e) {
                Above::Nothing => return true,
                Above::Expr(up) => up,
                Above::Statement { block, .. } => block,
            };
            if matches!(self.b.exprs[e].kind, ExprKind::Block { stmts, .. } if self.b.stmts[stmts].iter().any(|s| matches!(s.kind, StmtKind::Provide { .. }))) {
                return true;
            }
        }
        false
    }
    fn is_only_called_or_handed_on(&self, l: LocalId) -> bool {
        let b = self.b;
        let is_fine = |e: ExprId| {
            let Above::Expr(up) = self.above(e) else { return false };
            let (given, call) = match (box_of_a_name(b, up), self.above(up)) {
                (Some(_), Above::Expr(call)) => (up, call),
                (Some(_), _) => return false,
                (None, _) => (e, up),
            };
            match b.exprs[call].kind {
                ExprKind::Call { callee: Callee::Value(f), .. } if f == e => !self.holds(b.exprs[call].ty),
                ExprKind::Call { callee: Callee::Fn { .. }, args, .. } => {
                    let is_given = b.args[args].iter().any(|a| a.value == given && (a.mode == Mode::Move || given == e && a.mode == Mode::Read));
                    is_given && self.is_a_plain_call(call, given) && !self.holds(b.exprs[call].ty)
                }
                _ => false,
            }
        };
        !b.closures.iter().any(|c| c.captures.iter().any(|q| q.local == l)) && b.exprs.iter_enumerated().filter(|x| matches!(x.1.kind, ExprKind::Local(x) if x == l)).all(|x| is_fine(x.0))
    }
    fn nothing_shown_leaves(&self, block: ExprId, at: usize, made: ExprId, types: &Types<'_>) -> bool {
        let b = self.b;
        let shows_nothing = |e: ExprId| e.is_none() || (types.shows_nothing)(b.exprs[e].ty);
        let ExprKind::Block { stmts, tail } = b.exprs[block].kind else { return false };
        let all = &b.stmts[stmts];
        if !shows_nothing(block) || !shows_nothing(tail) || all.iter().any(|s| matches!(s.kind, StmtKind::Provide { .. } | StmtKind::Defer(_))) {
            return false;
        }
        let (mut made_here, mut inside) = (vec![], vec![]);
        for s in &all[at..] {
            if let StmtKind::Let { pat, .. } = s.kind {
                names_of(b, pat, &mut |l| made_here.push(l));
            }
            stmt_children(s, &mut |x| below(b, x, &mut |e| inside.push(e)));
        }
        if tail.is_some() {
            below(b, tail, &mut |e| inside.push(e));
        }
        for e in &inside {
            match b.exprs[*e].kind {
                ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().for_each(|s| if let StmtKind::Let { pat, .. } = s.kind {
                    names_of(b, pat, &mut |l| made_here.push(l));
                }),
                ExprKind::For { pat, .. } | ExprKind::Is(_, _, pat) => names_of(b, pat, &mut |l| made_here.push(l)),
                ExprKind::Match { arms, .. } | ExprKind::Catch { arms, .. } | ExprKind::CatchResult { arms, .. } => b.arms[arms].iter().for_each(|a| names_of(b, a.pat, &mut |l| made_here.push(l))),
                _ => {}
            }
        }
        inside.iter().all(|e| {
            let x = &b.exprs[*e];
            match x.kind {
                ExprKind::Assign { place, value } | ExprKind::AssignOp { place, value, .. } => shows_nothing(value) && shows_nothing(place) || self.root_of(place).is_some_and(|l| made_here.contains(&l)),
                ExprKind::Break { value, .. } | ExprKind::Return(value) => shows_nothing(value),
                ExprKind::Fail { value, .. } => shows_nothing(value),
                ExprKind::Propagate { call, .. } => matches!(b.exprs[call].kind, ExprKind::Call { fails, .. } if (types.shows_nothing)(fails)),
                ExprKind::PropagateOption(_) => true,
                ExprKind::PropagateResult { value, .. } => shows_nothing(value),
                ExprKind::Yield(_) | ExprKind::Intrinsic { .. } => false,
                ExprKind::Call { jumps: true, .. } => false,
                ExprKind::Call { callee, args, .. } => {
                    let args = &b.args[args];
                    if args.iter().all(|a| shows_nothing(a.value)) {
                        return true;
                    }
                    let is_plain = match callee {
                        Callee::Fn { def, .. } => self.p.sig(def).needs.iter().all(|n| (types.is_alloc)(*n)),
                        _ => false,
                    };
                    is_plain && args.iter().all(|a| a.value == made || shows_nothing(a.value) || a.mode != Mode::Mut && (self.took_nothing_that_shows(a.value, types) || self.is_a_reader(a.value)) || self.root_of(a.value).is_some_and(|l| made_here.contains(&l)) || a.mode != Mode::Mut && only_shows(self.p, b.exprs[a.value].ty, &mut vec![]))
                }
                _ => true,
            }
        })
    }
    fn took_nothing_that_shows(&self, e: ExprId, types: &Types<'_>) -> bool {
        let b = self.b;
        asked_closure(b, e).is_some_and(|c| b.closures[c].moves && b.closures[c].captures.iter().all(|q| q.ghost || (types.shows_nothing)(b.locals[q.local].ty)))
    }
    fn root_of(&self, mut e: ExprId) -> Option<LocalId> {
        loop {
            match self.b.exprs[e].kind {
                ExprKind::Local(l) => return Some(l),
                ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => e = x,
                _ => return None,
            }
        }
    }
}

fn only_shows(p: &Program, t: Ty, within: &mut Vec<DefId>) -> bool {
    match t.kind() {
        TyKind::Str | TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char | TyKind::Simd(..) => true,
        TyKind::Slice(x) | TyKind::View(x) | TyKind::Array(x, _) => only_shows(p, x, within),
        TyKind::Tuple(ts) => ts.iter().all(|t| only_shows(p, *t, within)),
        TyKind::Adt(d, args) if !within.contains(&d) => {
            within.push(d);
            let shows = p.adts.get(&d).is_some_and(|a| a.variants.iter().flat_map(|v| &v.fields).all(|f| only_shows(p, f.ty.subst(args), within)));
            within.pop();
            shows
        }
        _ => false,
    }
}

fn below(b: &Body, e: ExprId, out: &mut dyn FnMut(ExprId)) {
    out(e);
    children(b, e, &mut |x| below(b, x, out));
}

fn names_of(b: &Body, pat: PatId, out: &mut dyn FnMut(LocalId)) {
    if pat.is_none() {
        return;
    }
    match b.pats[pat].kind {
        PatKind::Bind { local, sub } => {
            out(local);
            names_of(b, sub, out);
        }
        PatKind::Struct { fields } | PatKind::Variant { fields, .. } => b.field_pats[fields].iter().for_each(|f| names_of(b, f.1, out)),
        PatKind::Tuple(items) | PatKind::Or(items) | PatKind::IterSeq { items, .. } => b.pat_lists[items].iter().for_each(|p| names_of(b, *p, out)),
        PatKind::ErrorCase { pat, .. } => names_of(b, pat, out),
        PatKind::Seq { before, rest, after, .. } => {
            b.pat_lists[before].iter().chain(&b.pat_lists[after]).for_each(|p| names_of(b, *p, out));
            names_of(b, rest, out);
        }
        PatKind::Error | PatKind::Wild | PatKind::Lit(_) | PatKind::Range { .. } => {}
    }
}
