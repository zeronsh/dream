use dream_base::BitSet;
use dream_thir::*;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum EnvSource {
    Local(Vec<(Ty, Ty)>),
    Need(u32),
}

#[derive(Default, PartialEq, Eq, Debug)]
pub struct Info {
    pub closure_env: Vec<Vec<(Ty, EnvSource)>>,
    pub pinned: BitSet,
    pub kept: BitSet,
    pub size: u32,
    pub yields: u32,
    pub calls: u32,
    pub loops: u32,
    pub returns: u32,
    pub scratch: BitSet,
    pub replaced: BitSet,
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
    lent: BitSet,
    named: Vec<(LocalId, ClosureId)>,
    info: Info,
}

pub fn scan(p: &Program, bodies: &dyn Bodies, d: DefId) -> Info {
    let Some(b) = bodies.body(d) else { return Info::default() };
    let needs = p.fns.get(&d).map_or(&[][..], |s| &s.needs);
    let writer = p.lang.get("Fmt.write").unwrap_or(DefId::NONE);
    let mut s = Scan { b, needs, program: p, writer, provides: vec![], lent: BitSet::default(), named: vec![], info: Info { closure_env: vec![vec![]; b.closures.len()], ..Info::default() } };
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
    fn replace(&mut self, e: ExprId) {
        if let ExprKind::Local(l) = self.b.exprs[e].kind {
            self.info.replaced.insert(l.0 as usize);
        }
    }
    fn keep_captures(&mut self, c: ClosureId) {
        for x in self.b.closures[c].captures.iter().filter(|x| x.mode == Mode::Mut) {
            self.info.pinned.insert(x.local.0 as usize);
        }
    }
    fn keep_arguments(&mut self, args: dream_base::List<Arg>) {
        for a in &self.b.args[args] {
            if a.mode == Mode::Mut {
                self.pin(a.value);
            }
            match strip(self.b, a.value) {
                ExprKind::Closure(c) => self.keep_captures(c),
                ExprKind::Local(l) => self.keep_named(l),
                ExprKind::Call { args, .. } => self.keep_arguments(args),
                _ => {}
            }
        }
    }
    fn keep_named(&mut self, l: LocalId) {
        if let Some(c) = self.named.iter().find(|n| n.0 == l) {
            self.keep_captures(c.1);
        }
    }
    fn lend(&mut self, mut e: ExprId) {
        loop {
            self.lent.insert(e.0 as usize);
            match self.b.exprs[e].kind {
                ExprKind::Coerce(Coercion::Closure, x) => e = x,
                _ => return,
            }
        }
    }
    fn name_closure(&mut self, pat: PatId, init: ExprId) {
        if let PatKind::Bind { local, sub } = self.b.pats[pat].kind
            && sub.is_none()
            && !self.b.locals[local].mutable
            && let ExprKind::Closure(c) = strip(self.b, init)
        {
            self.named.push((local, c));
            self.lend(init);
        }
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
                    if let StmtKind::Let { pat, init, .. } = s.kind
                        && init.is_some()
                    {
                        self.name_closure(pat, init);
                        self.replace(init);
                    }
                    stmt_children(s, &mut |e| {
                        self.expr(e);
                    });
                    if let StmtKind::Provide { service, handler, .. } = s.kind {
                        self.info.pinned.insert(handler.0 as usize);
                        self.provides.push((service, b.locals[handler].ty));
                    }
                }
                let text = tail.is_some() && self.expr(tail) && !holds_no_text(b.exprs[tail].ty);
                self.provides.truncate(depth);
                return text;
            }
            ExprKind::Local(l) if !self.lent.contains(e.0 as usize) => {
                self.info.kept.insert(l.0 as usize);
                self.keep_named(l);
            }
            ExprKind::Closure(c) => {
                if !self.lent.contains(e.0 as usize) {
                    self.keep_captures(c);
                }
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
                    self.replace(i.value);
                }
            }
            ExprKind::Assign { place, .. } => self.replace(place),
            ExprKind::Match { scrut, mode: Mode::Mut, .. } => self.replace(scrut),
            ExprKind::Yield(_) => self.info.yields += 1,
            ExprKind::Intrinsic { op: Intrinsic::AddrOf, args, .. } => b.expr_lists[args].iter().for_each(|a| self.pin(*a)),
            ExprKind::Call { callee, args, .. } => {
                self.info.calls += 1;
                if let Callee::Value(v) = callee {
                    self.lend(v);
                }
                b.args[args].iter().for_each(|a| self.lend(a.value));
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
                let method = match callee {
                    Callee::Fn { def, .. } => def,
                    Callee::Trait { method, .. } | Callee::Service { method, .. } => method,
                    Callee::Value(_) => DefId::NONE,
                };
                if let Some(sig) = self.program.fns.get(&method) {
                    for (p, a) in sig.params.iter().zip(&b.args[args]) {
                        if a.mode == Mode::Mut && !matches!(p.ty.kind(), TyKind::Slice(_)) {
                            self.replace(a.value);
                        }
                    }
                }
                let keeps = self.program.fns.get(&method).is_some_and(|s| s.keeps);
                if keeps || matches!(b.exprs[e].ty.kind(), TyKind::Opaque(..)) && !self.lent.contains(e.0 as usize) {
                    self.keep_arguments(args);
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
                self.lend(iter);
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
pub fn holds_no_text(t: Ty) -> bool {
    matches!(t.kind(), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never | TyKind::Tuple([]))
}
fn strip(b: &Body, e: ExprId) -> ExprKind {
    match b.exprs[e].kind {
        ExprKind::Coerce(Coercion::Closure, x) => strip(b, x),
        k => k,
    }
}
