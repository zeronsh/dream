use dream_ir::{BinOp, CastOp, Def, Function, Inst, InstId, Type, UnOp, Value};

const DEEPEST: u32 = 8;
const MINUS: u64 = 0x8000_0000;

fn number(f: &Function, v: Value) -> Option<f32> {
    match f.def_inst(v) {
        Some(Inst::Fconst(Type::F32, bits)) => Some(f32::from_bits(bits as u32)),
        _ => None,
    }
}

fn has_no_sign(f: &Function, v: Value, depth: u32) -> bool {
    let of = |x: Value| depth > 0 && has_no_sign(f, x, depth - 1);
    match f.def_inst(v) {
        Some(Inst::Fconst(_, bits)) => bits & MINUS == 0,
        Some(Inst::Cast(CastOp::UiToFp, ..) | Inst::Un(UnOp::FAbs, _)) => true,
        Some(Inst::Bin(BinOp::FAdd | BinOp::FMul | BinOp::FDiv, a, b)) => of(a) && of(b),
        _ => false,
    }
}

fn is_no_minus_zero(f: &Function, v: Value, depth: u32) -> bool {
    has_no_sign(f, v, depth) || matches!(f.def_inst(v), Some(Inst::Bin(BinOp::FAdd, a, b)) if depth > 0 && [a, b].iter().any(|x| is_no_minus_zero(f, *x, depth - 1)))
}

fn is_a_step(f: &Function, v: Value, at_least_one: &impl Fn(Value) -> bool) -> bool {
    match f.def_inst(v) {
        Some(Inst::Cast(CastOp::UiToFp, _, _)) => true,
        Some(Inst::Bin(BinOp::FDiv, a, b)) => number(f, a).is_some_and(|c| c.is_finite()) && matches!(f.def_inst(b), Some(Inst::Cast(CastOp::UiToFp, _, w)) if at_least_one(w)),
        _ => false,
    }
}

pub fn steps_of_nothing(f: &mut Function, at_least_one: impl Fn(&Function, InstId) -> bool) {
    let is_nothing = |f: &Function, v: Value| {
        let Some(Inst::Bin(BinOp::FMul, x, y)) = f.def_inst(v) else { return number(f, v) == Some(0.0) };
        let (x, c) = if number(f, y).is_some() { (x, number(f, y)) } else { (y, number(f, x)) };
        let is_one_or_more = |w: Value| matches!(f.values[w].def, Def::Inst(i, _) if at_least_one(f, i));
        c == Some(0.0) && is_a_step(f, x, &is_one_or_more)
    };
    let mut now: Vec<(Value, Value)> = vec![];
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            match f.insts[i].op {
                Inst::Bin(BinOp::FMul, x, y) if f.ty(x) == Type::F32 && (number(f, x) == Some(-1.0) || number(f, y) == Some(-1.0)) => {
                    f.insts[i].op = Inst::Un(UnOp::FNeg, if number(f, y) == Some(-1.0) { x } else { y });
                }
                Inst::Bin(BinOp::FAdd, x, y) if f.ty(x) == Type::F32 => {
                    let taken = |v: Value| if let Some(Inst::Un(UnOp::FNeg, n)) = f.def_inst(v) { Some(n) } else { None };
                    if let Some((kept, _)) = [(x, y), (y, x)].into_iter().find(|(a, z)| is_nothing(f, *z) && is_no_minus_zero(f, *a, DEEPEST)) {
                        now.push((f.insts[i].first, kept));
                    } else if let Some((from, n)) = taken(y).map(|n| (x, n)).or_else(|| taken(x).map(|n| (y, n))) {
                        f.insts[i].op = Inst::Bin(BinOp::FSub, from, n);
                    }
                }
                _ => {}
            }
        }
    }
    let to = |mut v: Value| {
        while let Some((_, w)) = now.iter().find(|(x, _)| *x == v) {
            v = *w;
        }
        v
    };
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(b, to);
    }
}
