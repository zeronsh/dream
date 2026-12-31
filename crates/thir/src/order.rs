use crate::body::*;
use crate::ty::Mode;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Turn {
    Value,
    Elements,
    Place,
}

pub const CALLEE: usize = usize::MAX;

pub fn turns(b: &Body, e: ExprId, f: &mut dyn FnMut(usize, Turn, ExprId)) {
    match b.exprs[e].kind {
        ExprKind::Binary(_, _, x, y) | ExprKind::VecRepeat(x, y) => {
            f(0, Turn::Value, x);
            f(1, Turn::Value, y);
        }
        ExprKind::Index(x, i) => {
            f(0, Turn::Elements, x);
            f(1, Turn::Value, i);
        }
        ExprKind::Slice { base, lo, hi, .. } => {
            f(0, Turn::Elements, base);
            bounds(lo, hi, 1, f);
        }
        ExprKind::Range { lo, hi, .. } => bounds(lo, hi, 0, f),
        ExprKind::Assign { place, value } => {
            f(1, Turn::Value, value);
            f(0, Turn::Place, place);
        }
        ExprKind::AssignOp { place, value, .. } => {
            f(0, Turn::Place, place);
            f(1, Turn::Value, value);
        }
        ExprKind::Adt { fields, base, .. } => {
            let inits = &b.field_inits[fields];
            for (i, x) in inits.iter().enumerate() {
                f(i, turn(x.mode), x.value);
            }
            if base.is_some() {
                f(inits.len(), Turn::Value, base);
            }
        }
        ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) | ExprKind::Intrinsic { args: l, .. } => list(&b.expr_lists[l], f),
        ExprKind::Interp { parts: list, .. } => parts(&b.interp[list], f),
        ExprKind::Call { callee, args, .. } => {
            if let Callee::Value(v) = callee {
                f(CALLEE, Turn::Value, v);
            }
            arguments(&b.args[args], f);
        }
        _ => {}
    }
}

pub fn list(all: &[ExprId], f: &mut dyn FnMut(usize, Turn, ExprId)) {
    all.iter().enumerate().for_each(|(i, x)| f(i, Turn::Value, *x));
}

pub fn arguments(args: &[Arg], f: &mut dyn FnMut(usize, Turn, ExprId)) {
    for (i, a) in args.iter().enumerate() {
        f(i, turn(a.mode), a.value);
    }
}

pub fn parts(parts: &[InterpPart], f: &mut dyn FnMut(usize, Turn, ExprId)) {
    for (i, p) in parts.iter().enumerate() {
        if let InterpPart::Expr { value, .. } = p {
            f(i, Turn::Value, *value);
        }
    }
}

fn bounds(lo: ExprId, hi: ExprId, from: usize, f: &mut dyn FnMut(usize, Turn, ExprId)) {
    for (i, x) in [lo, hi].into_iter().enumerate() {
        if x.is_some() {
            f(from + i, Turn::Value, x);
        }
    }
}

fn turn(mode: Mode) -> Turn {
    if mode == Mode::Mut { Turn::Place } else { Turn::Value }
}

#[inline]
pub fn children(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    if !b.exprs[e].kind.has_no_parts() {
        children_of(b, e, f);
    }
}
fn children_of(b: &Body, e: ExprId, f: &mut dyn FnMut(ExprId)) {
    let opt = |x: ExprId, f: &mut dyn FnMut(ExprId)| {
        if x.is_some() {
            f(x)
        }
    };
    use ExprKind::*;
    match b.exprs[e].kind {
        Error | Int(_) | Float(_) | Bool(_) | Char(_) | Str(_) | Bytes(_) | Wide(_) | Local(_) | Const(..) | ConstParam(_) | FnItem(..) | Continue { .. } => {}
        Interp { parts, .. } => {
            for p in &b.interp[parts] {
                if let InterpPart::Expr { value, .. } = p {
                    f(*value);
                }
            }
        }
        Coerce(Coercion::ToGhost, _) => {}
        Unary(_, _, a) | Cast(a) | Coerce(_, a) | Field(a, _) | Len(a) | Repeat(a, _) | Yield(a) | PropagateOption(a) | ToResult(a) | Comptime(a) | Old(a) | Is(a, ..) => f(a),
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
        Closure(c) => {
            b.closures[c].copies.iter().for_each(|x| f(x.1));
            f(b.closures[c].body);
        }
        Assign { place, value } | AssignOp { place, value, .. } => {
            f(place);
            f(value);
        }
        Quant { lo, hi, body, .. } => {
            if lo.is_some() {
                f(lo);
                f(hi);
            }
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
        StmtKind::Ghost(_) => {}
        StmtKind::Expr(e) | StmtKind::Defer(e) | StmtKind::Expect(e) | StmtKind::Assume(e) | StmtKind::Assert { cond: e, .. } | StmtKind::Provide { value: e, .. } => f(e),
    }
}
