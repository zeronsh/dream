use crate::scan::{children, root_local};
use dream_base::Symbol;
use dream_thir::order::stmt_children;
use dream_thir::*;

const BEGUN: &str = "has begun";

pub fn begun_of(b: &Body, c: ClosureId) -> Option<LocalId> {
    let last = b.closures[c].captures.last()?;
    (last.mode == Mode::Mut && last.ty == Ty::BOOL && b.locals[last.local].name == Symbol::intern(BEGUN)).then_some(last.local)
}

#[derive(Clone, Copy)]
pub enum Around {
    Statement(ExprId, u32),
    Function,
    Closure(ClosureId),
}

struct Search<'a> {
    b: &'a Body,
    is_owned: &'a dyn Fn(Ty) -> bool,
    may_leave_unrun: &'a dyn Fn(Callee, usize) -> bool,
    found: Vec<(ClosureId, Around)>,
}
impl Search<'_> {
    fn look(&mut self, e: ExprId, around: Around) {
        let b = self.b;
        match b.exprs[e].kind {
            ExprKind::Block { stmts, tail } => {
                for (i, s) in (0..).zip(&b.stmts[stmts]) {
                    stmt_children(s, &mut |x| self.look(x, Around::Statement(e, i)));
                }
                if tail.is_some() {
                    self.look(tail, Around::Statement(e, stmts.len() as u32));
                }
                return;
            }
            ExprKind::Closure(c) => {
                b.closures[c].copies.iter().for_each(|x| self.look(x.1, around));
                self.look(b.closures[c].body, Around::Closure(c));
                return;
            }
            ExprKind::Call { callee, args, .. } if !matches!(callee, Callee::Value(_)) => {
                for (i, a) in b.args[args].iter().enumerate() {
                    if let ExprKind::Closure(c) = b.exprs[a.value].kind
                        && a.mode == Mode::Read
                        && b.closures[c].kind == FnKind::Once
                        && b.closures[c].captures.iter().any(|q| q.mode != Mode::Read && !q.ghost && (self.is_owned)(q.ty))
                        && (self.may_leave_unrun)(callee, i)
                    {
                        self.found.push((c, around));
                    }
                }
            }
            _ => {}
        }
        children(b, e, &mut |x| self.look(x, around));
    }
}

pub fn closures_that_may_not_run(b: &Body, is_owned: &dyn Fn(Ty) -> bool, may_leave_unrun: &dyn Fn(Callee, usize) -> bool) -> Vec<(ClosureId, Around)> {
    let mut search = Search { b, is_owned, may_leave_unrun, found: vec![] };
    if b.closures.iter().any(|c| c.kind == FnKind::Once) && b.value.0.is_some() {
        search.look(b.value.0, Around::Function);
    }
    search.found
}

pub fn calls_of_a_name(p: &Program, b: &Body, d: DefId, may_leave_unrun: &dyn Fn(Callee, usize) -> bool) -> Vec<(ExprId, usize, ClosureId)> {
    let mut found = vec![];
    for (e, x) in b.exprs.iter_enumerated() {
        let ExprKind::Call { callee, args, .. } = x.kind else { continue };
        for (i, a) in b.args[args].iter().enumerate().filter(|(_, a)| a.mode == Mode::Read && a.value.is_some()) {
            if let TyKind::Closure(of, id, _) = b.exprs[a.value].ty.kind()
                && of == d
                && !matches!(b.exprs[a.value].kind, ExprKind::Closure(_))
                && b.closures[ClosureId(id)].given.is_empty()
                && stands_for(p, callee, i).is_some()
                && (matches!(b.exprs[a.value].kind, ExprKind::Field(..)) && root_local(b, a.value).is_none() || may_leave_unrun(callee, i))
            {
                found.push((e, i, ClosureId(id)));
            }
        }
    }
    if !found.is_empty() {
        let emptied = crate::refill::emptied_closures(p, b);
        found.retain(|x| emptied.contains(x.2.0 as usize));
    }
    found
}

fn stands_for(p: &Program, callee: Callee, param: usize) -> Option<Option<usize>> {
    let (Callee::Fn { def, .. } | Callee::Trait { method: def, .. } | Callee::Service { method: def, .. }) = callee else { return None };
    let s = p.sig(def);
    let TyKind::Param(k, _) = s.params.get(param)?.ty.erase_views().kind() else { return Some(None) };
    let names_it = |t: Ty| t.any(&mut |t| matches!(t.kind(), TyKind::Param(i, _) if i == k));
    let is_named_again = names_it(s.ret) || s.params.iter().enumerate().any(|(i, q)| i != param && names_it(q.ty));
    (!is_named_again).then_some(Some(k as usize))
}

pub fn with_a_closure_around(p: &Program, b: &mut Body, d: DefId, (call, param, of): (ExprId, usize, ClosureId)) {
    let ExprKind::Call { callee, args, fails, jumps } = b.exprs[call].kind else { return };
    let Some(stands_for) = stands_for(p, callee, param) else { return };
    let mut all = b.args[args].to_vec();
    let value = all[param].value;
    let Expr { kind, ty, span } = b.exprs[value];
    let inner = b.closures[of].clone();
    let mut copies = vec![];
    let name = if let ExprKind::Local(name) = kind {
        name
    } else {
        let own = b.locals.push(Local { name: Symbol::intern("f"), ty, mutable: false, kind: LocalKind::Var, span });
        copies.push((b.pats.push(Pat { kind: PatKind::Bind { local: own, sub: PatId::NONE }, ty, span }), value));
        own
    };
    let mut params = vec![];
    let mut handed = vec![];
    for q in &inner.params {
        let Local { name, ty, .. } = b.locals[q.local];
        let local = b.locals.push(Local { name, ty, mutable: q.mode == Mode::Mut, kind: LocalKind::Param(q.mode), span });
        params.push(ClosureParam { mode: q.mode, local, pat: PatId::NONE });
        let value = b.exprs.push(Expr { kind: ExprKind::Local(local), ty, span });
        handed.push(Arg { mode: q.mode, value });
    }
    let named = b.exprs.push(Expr { kind: ExprKind::Local(name), ty, span });
    let handed = b.args.extend(handed);
    let set = Ty::error_set(&inner.fails);
    let run = b.exprs.push(Expr { kind: ExprKind::Call { callee: Callee::Value(named), args: handed, fails: set, jumps: false }, ty: inner.ret, span });
    let body = if inner.fails.is_empty() { run } else { b.exprs.push(Expr { kind: ExprKind::Propagate { call: run, map: ErrorMap::Same }, ty: inner.ret, span }) };
    let captures = vec![Capture { local: name, mode: Mode::Move, ty, ghost: false }];
    let id = b.closures.push(Closure { kind: FnKind::Once, moves: !copies.is_empty(), params, captures, copies, body, ..inner });
    let TyKind::Closure(_, _, own) = ty.kind() else { return };
    let new = Ty::new(TyKind::Closure(d, id.0, own));
    all[param].value = b.exprs.push(Expr { kind: ExprKind::Closure(id), ty: new, span });
    let with = |targs: Tys| {
        let mut targs = targs.to_vec();
        stands_for.into_iter().for_each(|k| targs[k] = new);
        intern_tys(&targs)
    };
    let callee = match callee {
        Callee::Fn { def, args } => Callee::Fn { def, args: with(args) },
        Callee::Trait { method, self_ty, args } => Callee::Trait { method, self_ty, args: with(args) },
        Callee::Service { service, method, args } => Callee::Service { service, method, args: with(args) },
        Callee::Value(_) => return,
    };
    let args = b.args.extend(all);
    b.exprs[call].kind = ExprKind::Call { callee, args, fails, jumps };
}

pub fn with_marks(b: &mut Body, of: &[(ClosureId, Around)]) {
    let mut before: Vec<(ExprId, u32, Stmt)> = vec![];
    for &(c, around) in of {
        let span = b.exprs[b.closures[c].body].span;
        let truth = |b: &mut Body, is: bool| b.exprs.push(Expr { kind: ExprKind::Bool(is), ty: Ty::BOOL, span });
        let begun = b.locals.push(Local { name: Symbol::intern(BEGUN), ty: Ty::BOOL, mutable: true, kind: LocalKind::Var, span });
        let (no, yes) = (truth(b, false), truth(b, true));
        let pat = b.pats.push(Pat { kind: PatKind::Bind { local: begun, sub: PatId::NONE }, ty: Ty::BOOL, span });
        let made = Stmt { kind: StmtKind::Let { pat, init: no, els: ExprId::NONE, mode: Mode::Move }, span };
        let place = b.exprs.push(Expr { kind: ExprKind::Local(begun), ty: Ty::BOOL, span });
        let begins = b.exprs.push(Expr { kind: ExprKind::Assign { place, value: yes }, ty: Ty::UNIT, span });
        b.closures[c].captures.push(Capture { ghost: false, local: begun, mode: Mode::Mut, ty: Ty::BOOL });
        b.closures[c].body = in_a_block(b, b.closures[c].body, Stmt { kind: StmtKind::Expr(begins), span });
        match around {
            Around::Statement(block, i) => before.push((block, i, made)),
            Around::Function => b.value.0 = in_a_block(b, b.value.0, made),
            Around::Closure(c) => b.closures[c].body = in_a_block(b, b.closures[c].body, made),
        }
    }
    let mut blocks: Vec<ExprId> = before.iter().map(|x| x.0).collect();
    blocks.sort_unstable();
    blocks.dedup();
    for e in blocks {
        let ExprKind::Block { stmts, tail } = b.exprs[e].kind else { continue };
        let old = b.stmts[stmts].to_vec();
        let mut all = vec![];
        for i in 0..=old.len() {
            all.extend(before.iter().filter(|x| x.0 == e && x.1 as usize == i).map(|x| x.2));
            all.extend(old.get(i));
        }
        let stmts = b.stmts.extend(all);
        b.exprs[e].kind = ExprKind::Block { stmts, tail };
    }
}

fn in_a_block(b: &mut Body, tail: ExprId, first: Stmt) -> ExprId {
    let (ty, span) = (b.exprs[tail].ty, b.exprs[tail].span);
    let stmts = b.stmts.extend([first]);
    b.exprs.push(Expr { kind: ExprKind::Block { stmts, tail }, ty, span })
}
