use dream_ir::*;

pub type Arrivals<'a> = dyn Fn(&Function, Block, u32) -> Vec<Value> + 'a;

const DEEPEST: u32 = 6;
const MOST_PARTS: usize = 4;

struct Linear {
    parts: Vec<(Value, u64)>,
    more: u64,
}

fn all_of(ty: Type) -> u128 {
    if ty.scalar_bits() == 64 { u64::MAX as u128 } else { (1u128 << ty.scalar_bits()) - 1 }
}

fn constant(f: &Function, v: Value) -> Option<u128> {
    Some(f.as_iconst(v)? as u64 as u128 & all_of(f.ty(v)))
}

fn most(f: &Function, preds: &Arrivals, v: Value, depth: u32) -> u128 {
    let all = all_of(f.ty(v));
    if let Some(c) = constant(f, v) {
        return c;
    }
    if depth == 0 {
        return all;
    }
    let of = |v| most(f, preds, v, depth - 1);
    let whole = |x: u128| if x > all { all } else { x };
    match f.values[v].def {
        Def::Param(b, k) => {
            let from = preds(f, b, k);
            if from.is_empty() { all } else { from.into_iter().map(of).max().unwrap() }
        }
        Def::Inst(i, 0) => match f.insts[i].op {
            Inst::Bin(BinOp::URem, a, k) => constant(f, k).filter(|k| *k > 0).map_or(all, |k| (k - 1).min(of(a))),
            Inst::Bin(BinOp::And, a, b) => of(a).min(of(b)),
            Inst::Bin(BinOp::LShr, a, k) => constant(f, k).filter(|k| *k < f.ty(v).scalar_bits() as u128).map_or(all, |k| of(a) >> k),
            Inst::Bin(BinOp::Add, a, b) | Inst::Ck(CkOp::UAdd, a, b) => whole(of(a) + of(b)),
            Inst::Bin(BinOp::Mul, a, b) | Inst::Ck(CkOp::UMul, a, b) => whole(of(a).saturating_mul(of(b))),
            Inst::Cast(CastOp::Zext, _, a) => of(a),
            Inst::Cast(CastOp::Trunc, _, a) => whole(of(a)),
            _ => all,
        },
        _ => all,
    }
}

fn linear(f: &Function, preds: &Arrivals, v: Value, times: u64, inside: &dyn Fn(Value) -> bool, out: &mut Linear) -> Option<()> {
    if let Some(c) = constant(f, v) {
        out.more = out.more.wrapping_add((c as u64).wrapping_mul(times));
        return Some(());
    }
    if inside(v) {
        let whole = |a: Value, b: Value, o: BinOp| {
            let (a, b) = (most(f, preds, a, DEEPEST), most(f, preds, b, DEEPEST));
            (if o == BinOp::Add { a + b } else { a.saturating_mul(b) }) <= all_of(f.ty(v))
        };
        let (o, a, b, exact) = match f.def_inst(v) {
            Some(Inst::Ck(o @ (CkOp::UAdd | CkOp::UMul), a, b)) => (o.wrapping(), a, b, true),
            Some(Inst::Bin(o @ (BinOp::Add | BinOp::Mul), a, b)) => (o, a, b, false),
            _ => (BinOp::Xor, v, v, false),
        };
        match (o, constant(f, b)) {
            (BinOp::Mul, Some(k)) if exact || whole(a, b, o) => return linear(f, preds, a, times.wrapping_mul(k as u64), inside, out),
            (BinOp::Add, _) if exact || whole(a, b, o) => {
                linear(f, preds, a, times, inside, out)?;
                return linear(f, preds, b, times, inside, out);
            }
            _ => {}
        }
    }
    out.parts.push((v, times));
    (out.parts.len() <= MOST_PARTS).then_some(())
}

fn reciprocal(k: u128, most: u128) -> Option<(u64, u32)> {
    (0..64).find_map(|s| {
        let m = (1u128 << s).div_ceil(k);
        let over = m * k - (1u128 << s);
        (over * most < 1 << s).then_some((m, s))
    }).filter(|(m, _)| m.saturating_mul(most) <= u64::MAX as u128).map(|(m, s)| (m as u64, s))
}

pub fn any(f: &Function) -> bool {
    f.blocks.iter().any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Bin(BinOp::URem, _, k) if f.as_iconst(k).is_some())))
}

pub fn hasten(f: &mut Function, preds: &Arrivals, i: InstId, inside: &dyn Fn(Value) -> bool) -> Option<Vec<InstId>> {
    let Inst::Bin(BinOp::URem, x, k) = f.insts[i].op else { return None };
    let ty = f.ty(x);
    if !matches!(ty, Type::I32 | Type::I64) {
        return None;
    }
    let by = constant(f, k).filter(|k| *k > 2 && !k.is_power_of_two())?;
    let (m, s) = reciprocal(by, most(f, preds, x, DEEPEST))?;
    let mut sum = Linear { parts: vec![], more: 0 };
    linear(f, preds, x, m, inside, &mut sum)?;
    if sum.parts.iter().all(|(v, t)| !inside(*v) || *t == m) {
        return None;
    }
    let span = f.spans[i];
    let mut made = vec![];
    let mut ins = |f: &mut Function, op: Inst, ty: Type| {
        let i = f.make_inst(op, &[ty], span);
        made.push(i);
        f.insts[i].first
    };
    let more = (sum.more != 0).then(|| ins(f, Inst::Iconst(Type::I64, sum.more as i64), Type::I64));
    let mut total = more;
    sum.parts.sort_by_key(|(v, _)| inside(*v));
    for (v, times) in sum.parts {
        let wide = if f.ty(v) == Type::I64 { v } else { ins(f, Inst::Cast(CastOp::Zext, Type::I64, v), Type::I64) };
        let c = ins(f, Inst::Iconst(Type::I64, times as i64), Type::I64);
        let part = ins(f, Inst::Bin(BinOp::Mul, wide, c), Type::I64);
        total = Some(match total {
            Some(t) => ins(f, Inst::Bin(BinOp::Add, part, t), Type::I64),
            None => part,
        });
    }
    let by_shift = ins(f, Inst::Iconst(Type::I64, s as i64), Type::I64);
    let q = ins(f, Inst::Bin(BinOp::LShr, total?, by_shift), Type::I64);
    let q = if ty == Type::I64 { q } else { ins(f, Inst::Cast(CastOp::Trunc, ty, q), ty) };
    let off = ins(f, Inst::Bin(BinOp::Mul, q, k), ty);
    f.insts[i].op = Inst::Bin(BinOp::Sub, x, off);
    Some(made)
}
