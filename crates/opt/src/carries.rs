use crate::pm::{Body, Change, Pass};
use dream_base::FxHashMap;
use dream_ir::*;

pub const JOIN_CARRIES: Pass = Pass { name: "join-carries", run };

#[derive(Clone, Copy)]
struct Link {
    subtracts: bool,
    a: Value,
    b: Value,
    result: Value,
}

fn result_of(f: &Function, op: BinOp, a: Value, b: Value, near: &[InstId]) -> Option<Value> {
    near.iter().find_map(|&i| match f.insts[i].op {
        Inst::Bin(o, x, y) if o == op && ((x, y) == (a, b) || op == BinOp::Add && (x, y) == (b, a)) => Some(f.insts[i].first),
        _ => None,
    })
}

fn link(f: &Function, flag: Value, near: &[InstId]) -> Option<Link> {
    let Def::Inst(i, k) = f.values[flag].def else { return None };
    let found = match f.insts[i].op {
        Inst::Ovf(o @ (CkOp::UAdd | CkOp::USub), a, b) if k == 1 => Link { subtracts: o == CkOp::USub, a, b, result: f.insts[i].first },
        Inst::Cmp(cc @ (Cc::Ult | Cc::Ugt), x, y) => {
            let (less, more) = if cc == Cc::Ult { (x, y) } else { (y, x) };
            match f.def_inst(less) {
                Some(Inst::Bin(BinOp::Add, a, b)) if more == a || more == b => Link { subtracts: false, a, b, result: less },
                _ => Link { subtracts: true, a: less, b: more, result: result_of(f, BinOp::Sub, less, more, near)? },
            }
        }
        _ => return None,
    };
    (f.ty(found.a) == Type::I64).then_some(found)
}

fn carried(f: &Function, v: Value) -> Option<Value> {
    match f.def_inst(v)? {
        Inst::Cast(CastOp::Zext, Type::I64, c) if f.ty(c) == Type::B1 => Some(c),
        _ => None,
    }
}

fn whole(f: &Function, x: Value, y: Value, near: &[InstId]) -> Option<(Inst, Value)> {
    let (first, second) = (link(f, x, near)?, link(f, y, near)?);
    if first.subtracts != second.subtracts {
        return None;
    }
    let c = if second.a == first.result {
        carried(f, second.b)?
    } else if second.b == first.result && !second.subtracts {
        carried(f, second.a)?
    } else {
        return None;
    };
    Some((Inst::Carry(first.subtracts, first.a, first.b, c), second.result))
}

fn started(f: &Function, c: Value, near: &[InstId]) -> Option<(Inst, Value)> {
    if !matches!(f.def_inst(c)?, Inst::Cmp(..)) {
        return None;
    }
    let l = link(f, c, near)?;
    Some((Inst::Ovf(if l.subtracts { CkOp::USub } else { CkOp::UAdd }, l.a, l.b), l.result))
}

fn ended(f: &Function, x: Value, y: Value, uses: &[u32]) -> Option<Inst> {
    let c = carried(f, y)?;
    let Def::Inst(from, 1) = f.values[c].def else { return None };
    if !matches!(f.insts[from].op, Inst::Carry(..) | Inst::Ovf(CkOp::UAdd | CkOp::USub, ..)) || uses[x.0 as usize] != 1 {
        return None;
    }
    match f.def_inst(x)? {
        Inst::Bin(BinOp::Add, a, b) if carried(f, a).is_none() && carried(f, b).is_none() => Some(Inst::Carry(false, a, b, c)),
        _ => None,
    }
}

fn run(body: &mut Body) -> Change {
    let joined = apply(body, |f, i, near, _| match f.insts[i].op {
        Inst::Bin(BinOp::Or, x, y) if f.ty(x) == Type::B1 => {
            let (op, sum) = whole(f, x, y, near).or_else(|| whole(f, y, x, near))?;
            Some(Joined { op, sum, flag: Some(f.insts[i].first) })
        }
        _ => None,
    });
    let has = |body: &Body, wanted: fn(&Inst) -> bool| body.f.blocks.iter().flat_map(|b| &b.insts).any(|i| wanted(&body.f.insts[*i].op));
    let is_chained = has(body, |i| matches!(i, Inst::Carry(..)));
    if !is_chained && !has(body, |i| matches!(i, Inst::Ovf(CkOp::UAdd | CkOp::USub, ..))) {
        return joined;
    }
    let begin = |f: &Function, i: InstId, near: &[InstId], _: &[u32]| match f.insts[i].op {
        Inst::Carry(_, _, _, c) => {
            let (op, sum) = started(f, c, near)?;
            Some(Joined { op, sum, flag: Some(c) })
        }
        _ => None,
    };
    let begun = if is_chained { apply(body, begin) } else { Change::None };
    let ends = apply(body, |f, i, _, uses| match f.insts[i].op {
        Inst::Bin(BinOp::Add, x, y) if f.ty(x) == Type::I64 => {
            let op = ended(f, x, y, uses).or_else(|| ended(f, y, x, uses))?;
            Some(Joined { op, sum: f.insts[i].first, flag: None })
        }
        _ => None,
    });
    if [joined, begun, ends].iter().all(|c| matches!(c, Change::None)) { Change::None } else { Change::Insts }
}

struct Joined {
    op: Inst,
    sum: Value,
    flag: Option<Value>,
}

fn apply(body: &mut Body, joins: impl Fn(&Function, InstId, &[InstId], &[u32]) -> Option<Joined>) -> Change {
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            f.operands(&f.insts[i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in &cfg.rpo {
        let mut k = 0;
        while k < f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            k += 1;
            let near = &f.blocks[b].insts[..k];
            let Some(j) = joins(f, i, near, &uses) else { continue };
            if repl.contains_key(&j.sum) {
                continue;
            }
            let place = |v: Value| near.iter().position(|n| f.insts[*n].results().any(|r| r == v));
            let Some(at) = [Some(j.sum), j.flag].into_iter().flatten().map(place).min().flatten() else { continue };
            let made = f.make_inst(j.op, &[Type::I64, Type::B1], f.spans[i]);
            f.blocks[b].insts.insert(at, made);
            k += 1;
            let first = f.insts[made].first;
            repl.insert(j.sum, first);
            if let Some(flag) = j.flag {
                repl.insert(flag, Value(first.0 + 1));
            }
        }
    }
    if repl.is_empty() {
        return Change::None;
    }
    let find = |v: Value| repl.get(&v).copied().unwrap_or(v);
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            f.map_operands(i, find);
        }
        f.map_term_operands(b, find);
    }
    Change::Insts
}
