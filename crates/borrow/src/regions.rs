use crate::Borrow;
use dream_base::{Diag, List, Symbol};
use dream_thir::*;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Leaving {
    Anyhow,
    ByFailing,
}

pub enum Outlives {
    Local(LocalId),
    Other(Diag),
}

impl Borrow<'_> {
    pub fn ends_with(&self, def: DefId, block: ExprId, when: Leaving) -> Result<(), Outlives> {
        let lang = &self.program.lang;
        let (Some(body), Some(alloc), Some(arena)) = (self.flows.bodies.body(def), lang.get("Alloc"), lang.get("Arena")) else { return Err(Outlives::Local(LocalId::NONE)) };
        let (inside, handler) = within_an_arena(body, block, alloc, arena);
        let out = self.with_shared(|shared| crate::check_with(self.program, &self.flows, shared, def, &inside, Some((handler, when))));
        if let Some(l) = out.outlived {
            return Err(Outlives::Local(if (l as usize) < body.locals.len() { LocalId(l) } else { LocalId::NONE }));
        }
        out.diags.into_iter().find(Diag::is_error).map_or(Ok(()), |d| Err(Outlives::Other(d)))
    }
}

fn within_an_arena(body: &Body, block: ExprId, alloc: DefId, arena: DefId) -> (Body, LocalId) {
    let mut b = body.clone();
    let whole = b.exprs[block];
    let of = Ty::adt(arena, &[]);
    let handler = b.locals.push(Local { name: Symbol::intern("arena"), ty: of, mutable: false, kind: LocalKind::Var, span: whole.span });
    let tail = b.exprs.push(whole);
    let value = b.exprs.push(Expr { kind: ExprKind::Adt { variant: 0, fields: List::EMPTY, base: ExprId::NONE }, ty: of, span: whole.span });
    let provide = Stmt { kind: StmtKind::Provide { service: Ty::new(TyKind::Service(alloc, &[])), handler, value }, span: whole.span };
    let stmts = b.stmts.extend([provide]);
    b.exprs[block] = Expr { kind: ExprKind::Block { stmts, tail }, ..whole };
    (b, handler)
}
