use crate::scan::children;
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
