use dream_base::{FxHashMap, IndexVec};
use dream_ir::build::Builder;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

const MOST_USES: u32 = 4;

fn reached(f: &Function) -> Vec<InstId> {
    let mut uses: IndexVec<Value, u32> = IndexVec::from_elem(0, f.values.len());
    let mut asked = uses.clone();
    let mut found = vec![];
    for b in f.blocks.iter() {
        for &i in &b.insts {
            let op = &f.insts[i].op;
            f.operands(op, |v| uses[v] += 1);
            match *op {
                Inst::Load(_, p, ..) | Inst::Store(_, p, ..) => asked[p] += 1,
                Inst::Addr { .. } => found.push(i),
                _ => {}
            }
        }
        f.term_operands(&b.term, |v| uses[v] += 1);
    }
    found.reverse();
    found.retain(|i| {
        let v = f.insts[*i].first;
        let Inst::Addr { base, index, .. } = f.insts[*i].op else { unreachable!() };
        let only = asked[v] == uses[v];
        asked[base] += (only && index.is_none()) as u32;
        only && index.is_some() && (2..=MOST_USES).contains(&uses[v])
    });
    found
}

fn parts(scale: u32) -> Option<(BinOp, i64, u32)> {
    if matches!(scale, 1 | 2 | 4 | 8) {
        return None;
    }
    if scale.is_power_of_two() {
        return Some((BinOp::Shl, scale.trailing_zeros() as i64, 1));
    }
    let twice = scale.trailing_zeros().min(3);
    Some((BinOp::Mul, (scale >> twice) as i64, 1 << twice))
}

pub fn scaled_first(f: &Function) -> Option<Function> {
    let mut found = reached(f);
    found.retain(|i| matches!(f.insts[*i].op, Inst::Addr { scale, .. } if parts(scale).is_some()));
    if found.is_empty() {
        return None;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut home: IndexVec<InstId, Block> = IndexVec::from_elem(Block::NONE, f.insts.len());
    f.blocks.iter_enumerated().for_each(|(b, d)| d.insts.iter().for_each(|i| home[*i] = b));
    let stays = |i: InstId| {
        let Inst::Addr { base, .. } = f.insts[i].op else { unreachable!() };
        let of = match f.values[base].def {
            Def::Inst(i, _) => home[i],
            Def::Param(b, _) => b,
        };
        loops.of[home[i]].is_some() && !loops.contains(loops.of[home[i]], of)
    };
    found.retain(|i| stays(*i));
    let mut new = (!found.is_empty()).then(|| f.clone())?;
    let mut made: FxHashMap<(Block, Value, u32), Value> = FxHashMap::default();
    for i in found.into_iter().rev() {
        let (Inst::Addr { base, mut index, scale, mut disp }, b) = (f.insts[i].op, home[i]) else { unreachable!() };
        let (op, by, rest) = parts(scale)?;
        while let Some(Inst::Bin(BinOp::Add, x, k)) = f.def_inst(index)
            && let Some(more) = f.as_iconst(k).and_then(|k| k.checked_mul(scale as i64)?.checked_add(disp as i64)).and_then(|d| i32::try_from(d).ok())
        {
            (index, disp) = (x, more);
        }
        let scaled = *made.entry((b, index, scale)).or_insert_with(|| {
            Builder::before(&mut new, b, i, |e| {
                let by = e.iconst(Type::I64, by);
                e.ins(Inst::Bin(op, index, by))
            })
        });
        new.insts[i].op = Inst::Addr { base, index: scaled, scale: rest, disp };
    }
    Some(new)
}

fn is_below(f: &Function, amount: Value, bits: u32) -> bool {
    let small = |c: Value| f.as_iconst(c).is_some_and(|c| (0..bits as i64).contains(&c));
    match f.def_inst(amount) {
        Some(Inst::Splat(_, x)) => small(x) || matches!(f.def_inst(x), Some(Inst::Bin(BinOp::And, _, c)) if small(c)),
        _ => false,
    }
}

pub fn shifts_as_said(f: &Function, amount: Value) -> bool {
    is_below(f, amount, f.ty(amount).scalar_bits())
}

pub fn amounts_cut_once(f: &Function) -> Option<Function> {
    let mut found: Vec<InstId> = vec![];
    for &i in f.blocks.iter().flat_map(|b| &b.insts) {
        let Inst::Bin(BinOp::Shl | BinOp::LShr | BinOp::AShr, _, by) = f.insts[i].op else { continue };
        let ty = f.ty(by);
        if ty.is_vector() && ty.scalar_bits() > 8 && matches!(f.def_inst(by), Some(Inst::Splat(_, x)) if f.as_iconst(x).is_none()) && !shifts_as_said(f, by) {
            found.push(i);
        }
    }
    let mut new = (!found.is_empty()).then(|| f.clone())?;
    let mut home: IndexVec<InstId, Block> = IndexVec::from_elem(Block::NONE, f.insts.len());
    f.blocks.iter_enumerated().for_each(|(b, d)| d.insts.iter().for_each(|i| home[*i] = b));
    let mut made: FxHashMap<Value, Value> = FxHashMap::default();
    for i in found {
        let Inst::Bin(op, x, by) = f.insts[i].op else { unreachable!() };
        let cut = *made.entry(by).or_insert_with(|| {
            let (Def::Inst(at, _), ty) = (f.values[by].def, f.ty(by)) else { unreachable!() };
            let Inst::Splat(_, n) = f.insts[at].op else { unreachable!() };
            Builder::before(&mut new, home[at], at, |e| {
                let most = e.iconst(ty.scalar(), ty.scalar_bits() as i64 - 1);
                let n = e.ins(Inst::Bin(BinOp::And, n, most));
                e.ins(Inst::Splat(ty, n))
            })
        });
        new.insts[i].op = Inst::Bin(op, x, cut);
    }
    Some(new)
}

pub fn moved_out(f: &Function) -> Option<Function> {
    #[derive(Clone, Copy, PartialEq)]
    enum Used {
        No,
        ByPlaces(u32),
        Otherwise,
    }
    let mut asked: IndexVec<Value, bool> = IndexVec::from_elem(true, f.values.len());
    let mut found: Vec<InstId> = vec![];
    for b in f.blocks.iter() {
        for &i in &b.insts {
            let op = &f.insts[i].op;
            let place = match *op {
                Inst::Load(_, p, ..) => p,
                Inst::Store(v, p, ..) if v != p => p,
                Inst::Addr { index, .. } => {
                    if index.is_some() {
                        found.push(i);
                    }
                    Value::NONE
                }
                _ => Value::NONE,
            };
            f.operands(op, |v| asked[v] &= v == place);
        }
        f.term_operands(&b.term, |v| asked[v] = false);
    }
    let far = |i: InstId| matches!(f.insts[i].op, Inst::Addr { disp, .. } if disp != 0);
    if !found.iter().any(|i| far(*i)) {
        return None;
    }
    let mut used: IndexVec<Value, Used> = IndexVec::from_elem(Used::No, f.values.len());
    for b in f.blocks.iter() {
        for &i in &b.insts {
            let op = &f.insts[i].op;
            let through = match *op {
                Inst::Addr { base, index, scale: 1 | 2 | 4 | 8, disp } if index.is_some() && index != base && f.as_iconst(index).is_none() && asked[f.insts[i].first] => match f.def_inst(base) {
                    Some(Inst::Addr { disp: more, .. }) if disp.checked_add(more).is_some_and(|d| d.unsigned_abs() < 1 << 30) => base,
                    _ => Value::NONE,
                },
                _ => Value::NONE,
            };
            f.operands(op, |v| {
                used[v] = match used[v] {
                    Used::No if v == through => Used::ByPlaces(1),
                    Used::ByPlaces(n) if v == through => Used::ByPlaces(n + 1),
                    _ => Used::Otherwise,
                }
            });
        }
        f.term_operands(&b.term, |v| used[v] = Used::Otherwise);
    }
    let moves = |i: &InstId| match (used[f.insts[*i].first], f.insts[*i].op) {
        (Used::ByPlaces(n), Inst::Addr { disp, .. }) => disp != 0 && (n == 1 || i8::try_from(disp).is_ok()),
        _ => false,
    };
    let moved: Vec<InstId> = found.iter().copied().filter(moves).collect();
    if moved.is_empty() {
        return None;
    }
    let mut new = f.clone();
    let mut given: IndexVec<Value, i32> = IndexVec::from_elem(0, f.values.len());
    for i in moved {
        if let Inst::Addr { disp, .. } = &mut new.insts[i].op {
            given[f.insts[i].first] = std::mem::take(disp);
        }
    }
    for i in found {
        if let Inst::Addr { base, disp, .. } = &mut new.insts[i].op {
            *disp += given[*base];
        }
    }
    Some(new)
}
