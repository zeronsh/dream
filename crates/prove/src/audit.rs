use dream_thir::*;

fn is_text(mut t: Ty) -> bool {
    while let TyKind::View(x) | TyKind::MutRef(x) = t.kind() {
        t = x;
    }
    t == Ty::STR
}

pub fn checks(b: &Body, e: &Expr) -> u8 {
    let int = |x: ExprId| if let TyKind::Int(i) = b.ty(x).kind() { Some(i) } else { None };
    let op = |op: BinOp, ov: Overflow, x: ExprId| match (op, int(x)) {
        (_, None) => 0,
        (BinOp::Add | BinOp::Sub | BinOp::Mul, _) if ov == Overflow::Trap => fact::NO_OVERFLOW,
        (BinOp::Div | BinOp::Rem, Some(i)) => fact::NONZERO | if i.signed() { fact::NO_OVERFLOW } else { 0 },
        (BinOp::Shl | BinOp::Shr, _) if ov != Overflow::Wrap => fact::SHIFT_OK,
        _ => 0,
    };
    match e.kind {
        ExprKind::Slice { base, .. } if is_text(b.ty(base)) => fact::IN_BOUNDS | fact::BETWEEN_CHARS,
        ExprKind::Index(..) | ExprKind::Slice { .. } => fact::IN_BOUNDS,
        ExprKind::Binary(o, ov, x, _) => op(o, ov, x),
        ExprKind::AssignOp { op: o, ov, place, .. } => op(o, ov, place),
        ExprKind::Unary(UnOp::Neg, Overflow::Trap, x) if int(x).is_some() => fact::NO_OVERFLOW,
        _ => 0,
    }
}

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
