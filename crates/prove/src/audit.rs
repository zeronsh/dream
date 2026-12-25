use dream_thir::*;

pub use dream_thir::checks;

pub fn code_exprs(b: &Body) -> Vec<ExprId> {
    let mut out = vec![];
    let mut stack = vec![b.value.0];
    while let Some(e) = stack.pop() {
        if e.is_none() || b.has_fact(e, fact::UNREACHABLE) {
            continue;
        }
        out.push(e);
        if let ExprKind::Comptime(_) | ExprKind::Coerce(Coercion::ToGhost, _) = b.exprs[e].kind {
            continue;
        }
        crate::visit::children(b, e, &mut |c| stack.push(c));
        let spec: Vec<ExprId> = match b.exprs[e].kind {
            ExprKind::Loop { invariants, decreases, .. } | ExprKind::While { invariants, decreases, .. } => b.expr_lists[invariants].iter().chain(&b.expr_lists[decreases]).copied().collect(),
            ExprKind::For { invariants, .. } => b.expr_lists[invariants].to_vec(),
            ExprKind::Block { stmts, .. } => b.stmts[stmts]
                .iter()
                .flat_map(|s| match s.kind {
                    StmtKind::Assert { cond, by } => {
                        if !b.has_fact(cond, fact::HOLDS) {
                            out.push(cond);
                        }
                        vec![cond, by]
                    }
                    StmtKind::Assume(e) | StmtKind::Ghost(e) => vec![e],
                    _ => vec![],
                })
                .collect(),
            _ => vec![],
        };
        stack.retain(|s| !spec.contains(s));
    }
    out
}
