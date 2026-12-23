use dream_base::{FxHashMap, IndexVec};
use dream_ir::build::Builder;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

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
        only && index.is_some() && uses[v] > 1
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
            let at = new.blocks[b].insts.iter().position(|j| *j == i).unwrap();
            let mut e = Builder::at(&mut new, b);
            let rest = e.f.blocks[b].insts.split_off(at);
            let by = e.iconst(Type::I64, by);
            let scaled = e.ins(Inst::Bin(op, index, by));
            e.f.blocks[b].insts.extend(rest);
            scaled
        });
        new.insts[i].op = Inst::Addr { base, index: scaled, scale: rest, disp };
    }
    Some(new)
}
