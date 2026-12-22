use crate::body::*;
use crate::ty::Mode;
use dream_base::List;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Turn {
    Value,
    Elements,
    Place,
}

pub const CALLEE: usize = usize::MAX;

pub fn turns(b: &Body, e: ExprId, f: &mut dyn FnMut(usize, Turn, ExprId)) {
    let list = |l: List<ExprId>, f: &mut dyn FnMut(usize, Turn, ExprId)| b.expr_lists[l].iter().enumerate().for_each(|(i, x)| f(i, Turn::Value, *x));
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
        ExprKind::Tuple(l) | ExprKind::Array(l) | ExprKind::VecLit(l) | ExprKind::Intrinsic { args: l, .. } => list(l, f),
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
