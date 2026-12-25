use dream_base::{FxHashMap, hash::FxHashSet};
use dream_thir::*;

pub fn any_within(b: &Body, e: ExprId, is: &dyn Fn(ExprId) -> bool) -> bool {
    let mut found = is(e);
    children(b, e, &mut |x| found = found || any_within(b, x, is));
    found
}
fn each_within(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    f(e);
    children(b, e, &mut |x| each_within(b, x, f));
}
pub fn children(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    let mut opt = |x: ExprId| {
        if x.is_some() {
            f(x)
        }
    };
    match b.exprs[e].kind {
        ExprKind::Interp { parts, .. } => {
            for p in &b.interp[parts] {
                if let InterpPart::Expr { value, .. } = p {
                    opt(*value)
                }
            }
        }
        ExprKind::Unary(_, _, a)
        | ExprKind::Cast(a)
        | ExprKind::Coerce(_, a)
        | ExprKind::Field(a, _)
        | ExprKind::Len(a)
        | ExprKind::Repeat(a, _)
        | ExprKind::Return(a)
        | ExprKind::Yield(a)
        | ExprKind::PropagateOption(a)
        | ExprKind::ToResult(a)
        | ExprKind::Comptime(a)
        | ExprKind::Old(a)
        | ExprKind::Fail { value: a, .. }
        | ExprKind::Break { value: a, .. }
        | ExprKind::Propagate { call: a, .. }
        | ExprKind::PropagateResult { value: a, .. } => opt(a),
        ExprKind::Is(a, _, p) => {
            opt(a);
            pat_exprs(b, p, &mut opt);
        }
        ExprKind::Binary(_, _, x, y)
        | ExprKind::Logic(_, x, y)
        | ExprKind::Index(x, y)
        | ExprKind::VecRepeat(x, y)
        | ExprKind::Range { lo: x, hi: y, .. }
        | ExprKind::ElseFail { value: x, block: y }
        | ExprKind::ElseOption { value: x, block: y }
        | ExprKind::ElseResult { value: x, block: y }
        | ExprKind::Assign { place: x, value: y }
        | ExprKind::AssignOp { place: x, value: y, .. } => {
            opt(x);
            opt(y)
        }
        ExprKind::Slice { base, lo, hi, .. } => {
            opt(base);
            opt(lo);
            opt(hi)
        }
        ExprKind::Quant { lo, hi, body, .. } => {
            opt(lo);
            opt(hi);
            opt(body)
        }
        ExprKind::Adt { fields, base, .. } => {
            b.field_inits[fields].iter().for_each(|x| opt(x.value));
            opt(base)
        }
        ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) | ExprKind::Intrinsic { args: l, .. } => b.expr_lists[l].iter().for_each(|x| opt(*x)),
        ExprKind::Call { callee, args, .. } => {
            if let Callee::Value(v) = callee {
                opt(v)
            }
            b.args[args].iter().for_each(|a| opt(a.value))
        }
        ExprKind::Block { stmts, tail } => {
            for s in &b.stmts[stmts] {
                match s.kind {
                    StmtKind::Let { pat, init, els, .. } => {
                        opt(init);
                        pat_exprs(b, pat, &mut opt);
                        opt(els)
                    }
                    StmtKind::Expr(x) | StmtKind::Ghost(x) | StmtKind::Defer(x) | StmtKind::Assume(x) | StmtKind::Expect(x) | StmtKind::Provide { value: x, .. } => opt(x),
                    StmtKind::Assert { cond, by } => {
                        opt(cond);
                        opt(by)
                    }
                }
            }
            opt(tail)
        }
        ExprKind::If { cond, then, els } => {
            opt(cond);
            opt(then);
            opt(els)
        }
        ExprKind::Match { scrut, arms, .. } | ExprKind::Catch { value: scrut, arms } | ExprKind::CatchResult { value: scrut, arms } => {
            opt(scrut);
            for a in &b.arms[arms] {
                pat_exprs(b, a.pat, &mut opt);
                opt(a.guard);
                opt(a.body)
            }
        }
        ExprKind::Loop { invariants, decreases, body, .. } => {
            b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).for_each(|x| opt(*x));
            opt(body)
        }
        ExprKind::While { cond, invariants, decreases, body, .. } => {
            opt(cond);
            b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).for_each(|x| opt(*x));
            opt(body)
        }
        ExprKind::For { iter, invariants, body, .. } => {
            opt(iter);
            b.expr_lists[invariants].iter().for_each(|x| opt(*x));
            opt(body)
        }
        ExprKind::Closure(c) => {
            b.closures[c].copies.iter().for_each(|x| opt(x.1));
            opt(b.closures[c].body)
        }
        _ => {}
    }
}

fn pat_exprs(b: &Body, p: PatId, f: &mut dyn FnMut(ExprId)) {
    pat_nodes(b, p, &mut |q| match b.pats[q].kind {
        PatKind::Lit(e) => f(e),
        PatKind::Range { lo, hi, .. } => {
            for x in [lo, hi] {
                if x.is_some() {
                    f(x)
                }
            }
        }
        _ => {}
    });
}

pub fn bound_within(b: &Body, e: ExprId) -> Vec<LocalId> {
    let (mut open, mut all) = (vec![e], vec![]);
    while let Some(e) = open.pop() {
        let pats: Vec<PatId> = match b.exprs[e].kind {
            ExprKind::Block { stmts, .. } => b.stmts[stmts].iter().filter_map(|s| if let StmtKind::Let { pat, .. } = s.kind { Some(pat) } else { None }).collect(),
            ExprKind::Match { arms, .. } => b.arms[arms].iter().map(|a| a.pat).collect(),
            ExprKind::For { pat, .. } => vec![pat],
            _ => vec![],
        };
        for p in pats {
            pat_nodes(b, p, &mut |q| {
                if let PatKind::Bind { local, .. } = b.pats[q].kind {
                    all.push(local);
                }
            });
        }
        children(b, e, &mut |x| open.push(x));
    }
    all
}
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Change {
    Whole,
    Elements,
    Contents,
    Field(u32),
    ElementsOf(u32),
}
impl Change {
    fn field(self) -> Option<u32> {
        if let Change::Field(i) | Change::ElementsOf(i) = self { Some(i) } else { None }
    }
}
#[derive(Default)]
pub struct Changes {
    pub log: Vec<(LocalId, Change)>,
    pub ranges: FxHashMap<ExprId, (u32, u32)>,
    borrowed: FxHashMap<LocalId, (LocalId, Change)>,
}

pub fn place_root(b: &Body, e: ExprId) -> Option<(LocalId, Change)> {
    Some(match b.exprs[e].kind {
        ExprKind::Local(l) => (l, Change::Whole),
        ExprKind::Field(x, i) => {
            let (l, c) = place_root(b, x)?;
            (l, if c == Change::Whole && matches!(b.exprs[x].kind, ExprKind::Local(_)) { Change::Field(i) } else { c })
        }
        ExprKind::Index(x, _) | ExprKind::Slice { base: x, .. } => {
            let (l, c) = place_root(b, x)?;
            (l, elements(b, x, c))
        }
        ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice | Coercion::StringToStr | Coercion::FromGhost | Coercion::Behind, x) => place_root(b, x)?,
        _ => return None,
    })
}
fn elements(b: &Body, of: ExprId, c: Change) -> Change {
    let mut of = of;
    while let ExprKind::Coerce(Coercion::VecToSlice | Coercion::ArrayToSlice, x) = b.exprs[of].kind {
        of = x;
    }
    match (c, b.exprs[of].kind) {
        (Change::Whole, _) => Change::Elements,
        (Change::Field(i), ExprKind::Field(x, _)) if matches!(b.exprs[x].kind, ExprKind::Local(_)) => Change::ElementsOf(i),
        _ => c,
    }
}
fn fixed_length(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Slice(_) | TyKind::Array(..))
}

pub fn closure_of(b: &Body, l: LocalId) -> Option<ClosureId> {
    match b.locals[l].ty.kind() {
        TyKind::Closure(_, c, _) => Some(ClosureId(c)).filter(|c| c.0 < b.closures.len() as u32),
        _ => None,
    }
}

pub fn yields_within(b: &Body, e: ExprId) -> bool {
    let mut found = matches!(b.exprs[e].kind, ExprKind::Yield(_));
    children(b, e, &mut |c| found = found || yields_within(b, c));
    found
}

pub fn distinct(changes: impl IntoIterator<Item = (LocalId, Change)>) -> Vec<(LocalId, Change)> {
    let mut v: Vec<(LocalId, Change)> = vec![];
    for (l, c) in changes {
        match v.iter().position(|x| x.0 == l) {
            None => v.push((l, c)),
            Some(_) if v.iter().any(|x| x.0 == l && (x.1 == c || x.1 == Change::Whole)) => {}
            Some(i) if matches!((v[i].1, c), (Change::Contents, Change::Elements) | (Change::Elements, Change::Contents)) => v[i].1 = Change::Contents,
            Some(_) if c.field().is_some() && v.iter().filter(|x| x.0 == l).all(|x| x.1.field().is_some()) => match v.iter_mut().find(|x| x.0 == l && x.1.field() == c.field()) {
                Some(x) => x.1 = Change::Field(c.field().unwrap()),
                None => v.push((l, c)),
            },
            Some(_) => {
                v.retain(|x| x.0 != l);
                v.push((l, Change::Whole));
            }
        }
    }
    v
}

impl Changes {
    pub fn collect(b: &Body, root: ExprId) -> Changes {
        let mut c = Changes::default();
        c.walk(b, root);
        c
    }
    pub fn within(b: &Body, root: ExprId) -> Vec<(LocalId, Change)> {
        let c = Changes::collect(b, root);
        c.summary(0, c.log.len() as u32)
    }
    pub fn of(&self, e: ExprId) -> Vec<(LocalId, Change)> {
        let (a, z) = self.ranges.get(&e).copied().unwrap_or_default();
        self.summary(a, z)
    }
    fn summary(&self, a: u32, z: u32) -> Vec<(LocalId, Change)> {
        distinct(self.log[a as usize..z as usize].iter().copied())
    }
    fn note(&mut self, b: &Body, place: ExprId, whole_view: bool) {
        let Some((l, c)) = place_root(b, place) else { return };
        let c = if whole_view && c == Change::Whole { Change::Elements } else { c };
        self.log.push(self.resolve(l, c));
    }
    fn resolve(&self, l: LocalId, c: Change) -> (LocalId, Change) {
        self.borrowed.get(&l).copied().unwrap_or((l, c))
    }
    fn borrow(&mut self, b: &Body, p: PatId, source: ExprId, looped: bool) {
        let Some((l, c)) = place_root(b, source) else { return };
        let c = if looped { elements(b, source, c) } else { c };
        let to = self.resolve(l, c);
        pat_nodes(b, p, &mut |q| {
            if let PatKind::Bind { local, .. } = b.pats[q].kind
                && b.locals[local].kind == LocalKind::MutBorrow
            {
                self.borrowed.insert(local, to);
            }
        });
    }
    fn captured(&mut self, b: &Body, c: ClosureId, seen: &mut Vec<ClosureId>) {
        if seen.contains(&c) {
            return;
        }
        seen.push(c);
        for x in &b.closures[c].captures {
            if x.mode == Mode::Mut {
                let change = if matches!(b.locals[x.local].ty.kind(), TyKind::Slice(_)) { Change::Elements } else { Change::Whole };
                self.log.push(self.resolve(x.local, change));
            }
            if let Some(kept) = closure_of(b, x.local) {
                self.captured(b, kept, seen);
            }
        }
    }
    fn walk(&mut self, b: &Body, e: ExprId) {
        let start = self.log.len() as u32;
        match b.exprs[e].kind {
            ExprKind::Assign { place, .. } | ExprKind::AssignOp { place, .. } => self.note(b, place, false),
            ExprKind::Call { args, .. } => {
                for a in &b.args[args] {
                    if a.mode == Mode::Mut {
                        self.note(b, a.value, fixed_length(b.ty(a.value)));
                    }
                }
            }
            ExprKind::Coerce(Coercion::ToMut, x) => self.note(b, x, fixed_length(b.ty(x))),
            ExprKind::Adt { fields, .. } => {
                for x in &b.field_inits[fields] {
                    if x.mode == Mode::Mut {
                        self.note(b, x.value, false);
                    }
                }
            }
            ExprKind::Closure(c) => {
                self.captured(b, c, &mut vec![]);
                for p in b.closures[c].params.iter().filter(|p| p.mode == Mode::Mut) {
                    pat_nodes(b, p.pat, &mut |q| {
                        if let PatKind::Bind { local, .. } = b.pats[q].kind
                            && b.locals[local].kind == LocalKind::MutBorrow
                        {
                            self.borrowed.insert(local, (p.local, Change::Whole));
                        }
                    });
                }
            }
            ExprKind::Local(l) => {
                if let Some(c) = closure_of(b, l) {
                    self.captured(b, c, &mut vec![]);
                }
            }
            ExprKind::Is(scrut, mode, pat) if mode == Mode::Mut || b.steps(pat) => {
                if b.steps(pat) {
                    self.note(b, scrut, false);
                }
                if mode == Mode::Mut {
                    self.borrow(b, pat, scrut, false);
                }
            }
            ExprKind::Match { scrut, mode: Mode::Mut, arms } => {
                if b.arms[arms].iter().any(|a| b.steps(a.pat)) {
                    self.note(b, scrut, false);
                }
                for a in &b.arms[arms] {
                    self.borrow(b, a.pat, scrut, false);
                }
            }
            ExprKind::For { iter, pat, mode, source, .. } => {
                if mode == Mode::Mut {
                    self.borrow(b, pat, iter, true);
                }
                if matches!(source, IterSource::Next { .. } | IterSource::Generator) {
                    self.note(b, iter, false);
                }
            }
            ExprKind::Block { stmts, .. } => {
                for s in &b.stmts[stmts] {
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                    {
                        self.borrow(b, pat, init, false);
                    }
                }
            }
            _ => {}
        }
        let mut kids = vec![];
        children(b, e, &mut |c| kids.push(c));
        for k in kids {
            self.walk(b, k);
        }
        if matches!(b.exprs[e].kind, ExprKind::While { .. } | ExprKind::For { .. } | ExprKind::Loop { .. }) {
            self.ranges.insert(e, (start, self.log.len() as u32));
        }
    }
}

pub fn known_by_index_alone(b: &Body) -> Vec<LocalId> {
    let is_a_number = |t: Ty| matches!(t.kind(), TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char);
    let array_of = |e: ExprId| match b.exprs[e].kind {
        ExprKind::Local(l) if matches!(b.locals[l].kind, LocalKind::Var) && matches!(b.locals[l].ty.kind(), TyKind::Array(x, _) if is_a_number(x)) => Some(l),
        _ => None,
    };
    let binds_a_value = |pat: PatId| matches!(b.pats[pat].kind, PatKind::Bind { local, sub } if sub.is_none() && b.locals[local].kind == LocalKind::Var) || matches!(b.pats[pat].kind, PatKind::Wild);
    let (mut named, mut elements) = (FxHashSet::default(), FxHashSet::default());
    for (i, e) in b.exprs.raw.iter().enumerate() {
        match e.kind {
            ExprKind::Index(x, _) if array_of(x).is_some() => {
                named.insert(x);
                elements.insert(ExprId(i as u32));
            }
            ExprKind::Len(x) if array_of(x).is_some() => {
                named.insert(x);
            }
            _ => {}
        }
    }
    let mut values = FxHashSet::default();
    let mut takes = |e: ExprId| {
        values.insert(e);
    };
    for e in &b.exprs.raw {
        match e.kind {
            ExprKind::Binary(_, _, x, y) | ExprKind::Logic(_, x, y) | ExprKind::Assign { place: x, value: y } | ExprKind::AssignOp { place: x, value: y, .. } => [x, y].into_iter().for_each(&mut takes),
            ExprKind::Unary(_, _, x) | ExprKind::Cast(x) | ExprKind::Index(_, x) => takes(x),
            _ => {}
        }
    }
    for e in &b.exprs.raw {
        if let ExprKind::Loop { invariants, .. } | ExprKind::While { invariants, .. } | ExprKind::For { invariants, .. } = e.kind {
            for i in &b.expr_lists[invariants] {
                each_within(b, *i, &mut |x| {
                    named.insert(x);
                    elements.remove(&x);
                });
            }
        }
    }
    for s in &b.stmts.raw {
        if let StmtKind::Let { pat, init, els, .. } = s.kind
            && els.is_none()
            && binds_a_value(pat)
        {
            takes(init)
        }
    }
    let mut all: FxHashSet<LocalId> = b.exprs.raw.iter().enumerate().filter_map(|(i, _)| array_of(ExprId(i as u32))).collect();
    for i in 0..b.exprs.len() as u32 {
        if let Some(l) = array_of(ExprId(i))
            && !named.contains(&ExprId(i))
        {
            all.remove(&l);
        }
    }
    for e in elements.difference(&values) {
        if let ExprKind::Index(x, _) = b.exprs[*e].kind
            && let Some(l) = array_of(x)
        {
            all.remove(&l);
        }
    }
    b.closures.raw.iter().flat_map(|c| &c.captures).for_each(|x| {
        all.remove(&x.local);
    });
    let mut all: Vec<LocalId> = all.into_iter().collect();
    all.sort_unstable();
    all
}
