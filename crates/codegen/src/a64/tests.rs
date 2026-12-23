use super::masks::{lane, leaves, narrow};
use dream_base::FxHashMap;
use dream_ir::build::Builder;
use dream_ir::cfg::Cfg;
use dream_ir::*;

struct Test {
    block: Block,
    cmp: InstId,
    mask: Value,
    parts: Vec<Value>,
}
enum Way {
    Unused,
    Along(bool),
}

pub fn in_one_step(f: &Function) -> Option<Function> {
    let compared = |v: Value| match f.def_inst(v)? {
        Inst::Fcmp(k, x, y) if f.ty(x).is_vector() => Some((k, x, y)),
        _ => None,
    };
    let joined = |op: &Inst| {
        let Inst::Bin(BinOp::Or, a, b) = *op else { return None };
        let (a, b) = (compared(a)?, compared(b)?);
        [(a, b), (b, a)].into_iter().find_map(|((k, x, y), (l, p, q))| {
            let k = match k {
                Fcc::Lt => Fcc::Le,
                Fcc::Gt => Fcc::Ge,
                _ => return None,
            };
            (l == Fcc::Eq && ((x, y) == (p, q) || (x, y) == (q, p))).then_some(Inst::Fcmp(k, x, y))
        })
    };
    let found: Vec<(InstId, Inst)> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| Some((*i, joined(&f.insts[*i].op)?))).collect();
    if found.is_empty() {
        return None;
    }
    let mut out = f.clone();
    for (i, op) in found {
        out.insts[i].op = op;
    }
    Some(out)
}

pub fn without_bits(f: &Function) -> Option<Function> {
    let any = |t: fn(&Inst) -> bool| f.insts.iter().any(|i| t(&i.op));
    if !any(|i| matches!(i, Inst::Un(UnOp::MoveMask, _))) {
        return None;
    }
    let mut home: FxHashMap<InstId, Block> = FxHashMap::default();
    let mut uses: FxHashMap<Value, Vec<InstId>> = FxHashMap::default();
    let mut ends: FxHashMap<Value, Vec<Block>> = FxHashMap::default();
    for (b, d) in f.blocks.iter_enumerated() {
        for i in &d.insts {
            home.insert(*i, b);
            f.operands(&f.insts[*i].op, |v| uses.entry(v).or_default().push(*i));
        }
        f.term_operands(&d.term, |v| ends.entry(v).or_default().push(b));
    }
    let tests: Vec<Test> = f
        .blocks
        .iter_enumerated()
        .filter_map(|(block, d)| {
            d.insts.iter().find_map(|&cmp| {
                let Inst::Cmp(Cc::Eq | Cc::Ne, mask, k) = f.insts[cmp].op else { return None };
                let here = |v: Value| matches!(f.values[v].def, Def::Inst(i, _) if home.get(&i) == Some(&block));
                let free = |v: Value| here(v) && (v == mask || uses.get(&v).map_or(0, Vec::len) == 1 && !ends.contains_key(&v));
                let mut parts = vec![];
                leaves(f, mask, 2, &free, &mut parts).filter(|_| f.as_iconst(k) == Some(0) && parts.len() > 1)?;
                let parts: Vec<Value> = parts.iter().map(|p| p.0).collect();
                parts.iter().all(|p| f.ty(*p) == f.ty(parts[0])).then_some(Test { block, cmp, mask, parts })
            })
        })
        .collect();
    if tests.is_empty() {
        return None;
    }
    let cfg = Cfg::compute(f);
    let mut out = f.clone();
    let mut changed = false;
    for t in &tests {
        let others: Vec<Block> = uses[&t.mask].iter().filter(|i| **i != t.cmp).map(|i| home[i]).collect();
        let ends = ends.get(&t.mask).map_or(&[][..], |e| e);
        if let Some(way) = way(f, &cfg, t, &others, ends) {
            rewrite(&mut out, &cfg, t, way);
            changed = true;
        }
    }
    changed.then_some(out)
}

fn way(f: &Function, cfg: &Cfg, t: &Test, others: &[Block], ends: &[Block]) -> Option<Way> {
    if others.is_empty() && ends.is_empty() {
        return Some(Way::Unused);
    }
    let Term::Br { cond, then, els, .. } = f.blocks[t.block].term else { return None };
    if cond == t.mask || then.block == els.block || !cfg.reachable(t.block) {
        return None;
    }
    let hands = |to: Target| f.vals[to.args].contains(&t.mask);
    let within = |to: Block, b: Block| cfg.preds[to].len() == 1 && cfg.reachable(b) && cfg.dominates(to, b);
    [(true, then, els), (false, els, then)].into_iter().find_map(|(first, to, other)| {
        let fine = !hands(other) && others.iter().all(|b| within(to.block, *b)) && ends.iter().all(|b| *b == t.block || within(to.block, *b));
        fine.then_some(Way::Along(first))
    })
}

fn rewrite(f: &mut Function, cfg: &Cfg, t: &Test, way: Way) {
    let mut tree = vec![t.mask];
    let mut moved: Vec<InstId> = vec![];
    while let Some(v) = tree.pop() {
        let Def::Inst(i, _) = f.values[v].def else { continue };
        match f.insts[i].op {
            Inst::Un(UnOp::MoveMask, _) => {}
            Inst::Bin(BinOp::Or, x, y) => tree.extend([x, y]),
            Inst::Bin(BinOp::Shl, x, _) | Inst::Cast(CastOp::Zext, _, x) => tree.push(x),
            _ => continue,
        }
        moved.push(i);
    }
    let insts = std::mem::take(&mut f.blocks[t.block].insts);
    let term = std::mem::replace(&mut f.blocks[t.block].term, Term::None);
    let mut kept = vec![];
    let mut x = Builder::at(f, t.block);
    for i in insts {
        if moved.contains(&i) {
            kept.push(i);
            continue;
        }
        if i == t.cmp {
            x.span = x.f.spans[i];
            let mut all = t.parts[0];
            for p in &t.parts[1..] {
                all = x.bin(BinOp::Or, all, *p);
            }
            let v = narrow(&mut x, all);
            let v = x.cast(CastOp::Bitcast, lane(8), v);
            let zero = x.i64(0);
            let Inst::Cmp(k, ..) = x.f.insts[i].op else { unreachable!() };
            x.f.insts[i].op = Inst::Cmp(k, v, zero);
        }
        x.f.blocks[t.block].insts.push(i);
    }
    f.blocks[t.block].term = term;
    let Way::Along(first) = way else { return };
    let Term::Br { then, els, .. } = f.blocks[t.block].term else { unreachable!() };
    let to = if first { then } else { els };
    if cfg.preds[to.block].len() == 1 && !f.vals[to.args].contains(&t.mask) {
        f.blocks[to.block].insts.splice(0..0, kept);
        return;
    }
    let between = f.add_block();
    f.blocks[between].insts = kept;
    f.blocks[between].term = Term::Jump(to);
    f.blocks[between].cold = f.blocks[to.block].cold;
    let Term::Br { then, els, .. } = &mut f.blocks[t.block].term else { unreachable!() };
    *(if first { then } else { els }) = Target { block: between, args: dream_base::List::EMPTY };
}
