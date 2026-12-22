use dream_base::BitSet;
use dream_thir::*;

#[derive(Clone, Debug)]
pub enum EnvSource {
    Local(Vec<(Ty, Ty)>),
    Need(u32),
}

#[derive(Default, Debug)]
pub struct Info {
    pub closure_env: Vec<Vec<(Ty, EnvSource)>>,
    pub pinned: BitSet,
    pub size: u32,
    pub yields: u32,
    pub calls: u32,
    pub loops: u32,
    pub returns: u32,
    pub scratch: BitSet,
    pub captured: BitSet,
}

pub fn children(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    let opt = |x: ExprId, f: &mut dyn FnMut(ExprId)| {
        if x.is_some() {
            f(x)
        }
    };
    use ExprKind::*;
    match b.exprs[e].kind {
        Error | Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Local(_) | Const(..) | ConstParam(_) | FnItem(..) | Continue { .. } => {}
        Interp { parts, .. } => {
            for p in &b.interp[parts] {
                if let InterpPart::Expr { value, .. } = p {
                    f(*value);
                }
            }
        }
        Unary(_, _, a) | Cast(a) | Coerce(_, a) | Field(a, _) | Len(a) | Repeat(a, _) | Yield(a) | PropagateOption(a) | ToResult(a) | Comptime(a) | Old(a) | Is(a, _) => f(a),
        Binary(_, _, x, y) | Logic(_, x, y) | Index(x, y) | VecRepeat(x, y) => {
            f(x);
            f(y);
        }
        Slice { base, lo, hi, .. } => {
            f(base);
            opt(lo, f);
            opt(hi, f);
        }
        Adt { fields, base, .. } => {
            b.field_inits[fields].iter().for_each(|i| f(i.value));
            opt(base, f);
        }
        Tuple(l) | Array(l) | VecLit(l) | Intrinsic { args: l, .. } => b.expr_lists[l].iter().for_each(|x| f(*x)),
        Range { lo, hi, .. } => {
            opt(lo, f);
            opt(hi, f);
        }
        Call { callee, args, .. } => {
            if let Callee::Value(v) = callee {
                f(v);
            }
            b.args[args].iter().for_each(|a| f(a.value));
        }
        Block { stmts, tail } => {
            for s in &b.stmts[stmts] {
                stmt_children(s, f);
            }
            opt(tail, f);
        }
        If { cond, then, els } => {
            f(cond);
            f(then);
            opt(els, f);
        }
        Match { scrut: value, arms, .. } | Catch { value, arms } | CatchResult { value, arms } => {
            f(value);
            for a in &b.arms[arms] {
                opt(a.guard, f);
                f(a.body);
            }
        }
        Loop { body, .. } => f(body),
        While { cond, body, .. } => {
            f(cond);
            f(body);
        }
        For { iter, body, .. } => {
            f(iter);
            f(body);
        }
        Break { value, .. } | Return(value) => opt(value, f),
        Fail { value, .. } => f(value),
        Propagate { call, .. } => f(call),
        PropagateResult { value, .. } => f(value),
        ElseFail { value, block } | ElseOption { value, block } | ElseResult { value, block } => {
            f(value);
            f(block);
        }
        Closure(c) => f(b.closures[c].body),
        Assign { place, value } | AssignOp { place, value, .. } => {
            f(place);
            f(value);
        }
        Quant { lo, hi, body, .. } => {
            f(lo);
            f(hi);
            f(body);
        }
    }
}

pub fn stmt_children(s: &Stmt, f: &mut dyn FnMut(ExprId)) {
    match s.kind {
        StmtKind::Let { init, els, .. } => {
            if init.is_some() {
                f(init);
            }
            if els.is_some() {
                f(els);
            }
        }
        StmtKind::Expr(e) | StmtKind::Defer(e) | StmtKind::Expect(e) | StmtKind::Assert { cond: e, .. } | StmtKind::Provide { value: e, .. } => f(e),
        StmtKind::Assume(_) => {}
    }
}

pub fn root_local(b: &Body, mut e: ExprId) -> Option<LocalId> {
    loop {
        match b.exprs[e].kind {
            ExprKind::Local(l) => return Some(l),
            ExprKind::Field(x, _) | ExprKind::Index(x, _) | ExprKind::Coerce(_, x) => e = x,
            ExprKind::Slice { base, .. } => e = base,
            _ => return None,
        }
    }
}

struct Scan<'a> {
    b: &'a Body,
    needs: &'a [Ty],
    provides: Vec<(Ty, Ty)>,
    program: &'a Program,
    writer: DefId,
    info: Info,
}

pub fn scan(p: &Program, bodies: &dyn Bodies, d: DefId) -> Info {
    let Some(b) = bodies.body(d) else { return Info::default() };
    let needs = p.fns.get(&d).map_or(&[][..], |s| &s.needs);
    let writer = p.lang.get("Fmt.write").unwrap_or(DefId::NONE);
    let mut s = Scan { b, needs, program: p, writer, provides: vec![], info: Info { closure_env: vec![vec![]; b.closures.len()], ..Info::default() } };
    if b.value.0.is_some() {
        s.expr(b.value.0);
    }
    s.info
}

impl Scan<'_> {
    fn pin(&mut self, e: ExprId) {
        if let Some(l) = root_local(self.b, e) {
            self.info.pinned.insert(l.0 as usize);
        }
    }
    fn holds_no_text(&self, e: ExprId) -> bool {
        matches!(self.b.exprs[e].ty.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never | TyKind::Tuple([]))
    }
    fn expr(&mut self, e: ExprId) -> bool {
        let text = self.visit(e);
        if text {
            self.info.scratch.insert(e.0 as usize);
        }
        text
    }
    fn all(&mut self, e: ExprId) -> bool {
        let mut text = false;
        children(self.b, e, &mut |c| text |= self.expr(c));
        text
    }
    fn visit(&mut self, e: ExprId) -> bool {
        let b = self.b;
        self.info.size += 1;
        match b.exprs[e].kind {
            ExprKind::Block { stmts, tail } => {
                let depth = self.provides.len();
                for s in &b.stmts[stmts] {
                    stmt_children(s, &mut |e| {
                        self.expr(e);
                    });
                    if let StmtKind::Provide { service, handler, .. } = s.kind {
                        self.info.pinned.insert(handler.0 as usize);
                        self.provides.push((service, b.locals[handler].ty));
                    }
                }
                let text = tail.is_some() && self.expr(tail) && !self.holds_no_text(tail);
                self.provides.truncate(depth);
                return text;
            }
            ExprKind::Closure(c) => {
                let env = b.closures[c]
                    .needs
                    .iter()
                    .map(|n| {
                        let need = self.needs.iter().position(|x| x == n);
                        let src = match need {
                            Some(k) if !self.provides.iter().any(|p| p.0 == *n) => EnvSource::Need(k as u32),
                            _ => EnvSource::Local(self.provides.clone()),
                        };
                        (*n, src)
                    })
                    .collect();
                self.info.closure_env[c.0 as usize] = env;
                self.all(e);
                return false;
            }
            ExprKind::Adt { fields, .. } => {
                for i in b.field_inits[fields].iter().filter(|i| i.mode == Mode::Mut) {
                    self.pin(i.value);
                }
            }
            ExprKind::Yield(_) => self.info.yields += 1,
            ExprKind::Intrinsic { op: Intrinsic::AddrOf, args, .. } => b.expr_lists[args].iter().for_each(|a| self.pin(*a)),
            ExprKind::Call { callee, args, .. } => {
                self.info.calls += 1;
                if let Callee::Fn { def, .. } = callee {
                    let sig = self.program.fns.get(&def);
                    if sig.is_some_and(|s| s.intrinsic == Some(Intrinsic::AddrOf)) {
                        b.args[args].iter().for_each(|a| self.pin(a.value));
                    }
                    if def == self.writer
                        && let ExprKind::Interp { .. } = b.exprs[b.args[args][1].value].kind
                    {
                        self.info.size += 1;
                        let first = self.expr(b.args[args][0].value);
                        return self.all(b.args[args][1].value) || first;
                    }
                }
                if matches!(b.exprs[e].ty.kind(), TyKind::Opaque(..)) {
                    for a in &b.args[args] {
                        if a.mode == Mode::Mut {
                            self.pin(a.value);
                        }
                        if let ExprKind::Closure(c) = strip(b, a.value) {
                            for x in b.closures[c].captures.iter().filter(|x| x.mode == Mode::Mut) {
                                self.info.captured.insert(x.local.0 as usize);
                            }
                        }
                    }
                }
            }
            ExprKind::Loop { .. } | ExprKind::Quant { .. } => {
                self.info.loops += 1;
                self.all(e);
                return false;
            }
            ExprKind::While { .. } => {
                self.info.loops += 1;
                self.all(e);
                return false;
            }
            ExprKind::For { iter, body, .. } => {
                self.info.loops += 1;
                self.expr(body);
                return self.expr(iter);
            }
            ExprKind::Return(_) => self.info.returns += 1,
            ExprKind::Interp { scratch: true, .. } => {
                self.all(e);
                return true;
            }
            _ => {}
        }
        self.all(e)
    }
}
fn strip(b: &Body, e: ExprId) -> ExprKind {
    match b.exprs[e].kind {
        ExprKind::Coerce(Coercion::Closure, x) => strip(b, x),
        k => k,
    }
}
