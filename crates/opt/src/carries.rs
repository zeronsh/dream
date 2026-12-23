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

fn run(body: &mut Body) -> Change {
    let flags = |f: &Function, op: &Inst| matches!(*op, Inst::Bin(BinOp::Or, a, _) if f.ty(a) == Type::B1);
    let f = &body.f;
    if !f.blocks.iter().flat_map(|b| &b.insts).any(|i| flags(f, &f.insts[*i].op)) {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &mut body.f;
    let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in &cfg.rpo {
        let mut k = 0;
        while k < f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            k += 1;
            let node = f.insts[i];
            if !flags(f, &node.op) {
                continue;
            }
            let Inst::Bin(_, x, y) = node.op else { unreachable!() };
            let near = &f.blocks[b].insts[..k];
            let Some((op, sum)) = whole(f, x, y, near).or_else(|| whole(f, y, x, near)) else { continue };
            let Some(at) = near.iter().position(|j| f.insts[*j].results().any(|v| v == sum)) else { continue };
            let made = f.make_inst(op, &[Type::I64, Type::B1], f.spans[i]);
            f.blocks[b].insts.insert(at, made);
            k += 1;
            let first = f.insts[made].first;
            repl.insert(sum, first);
            repl.insert(node.first, Value(first.0 + 1));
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
