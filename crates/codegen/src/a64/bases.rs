use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

const MOST_BASES: usize = 6;

struct Split {
    inst: InstId,
    base: Value,
    fixed: Value,
    moving: Value,
    scale: u32,
    disp: i32,
    before: Block,
}

pub fn before_the_loop(f: &Function) -> Option<Function> {
    let sums = |v: Value| matches!(f.def_inst(v), Some(Inst::Bin(BinOp::Add, _, k)) if f.as_iconst(k).is_none());
    let indexed = |op: &Inst| matches!(*op, Inst::Addr { index, .. } if index.is_some());
    let displaced = |op: &Inst| matches!(*op, Inst::Load(ty, p, off, _) if off != 0 && !ty.is_vector() && f.def_inst(p).is_some_and(|a| indexed(&a)));
    if !f.insts.iter().any(|i| displaced(&i.op) || matches!(i.op, Inst::Addr { index, .. } if index.is_some() && sums(index))) {
        return None;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    if loops.loops.is_empty() {
        return None;
    }
    let mut home: FxHashMap<InstId, Block> = FxHashMap::default();
    let mut only_places: FxHashMap<Value, bool> = FxHashMap::default();
    let mut accessed: FxHashMap<Value, Option<(u32, i32)>> = FxHashMap::default();
    for (b, d) in f.blocks.iter_enumerated() {
        for i in &d.insts {
            home.insert(*i, b);
            let node = &f.insts[*i];
            f.operands(&node.op, |v| {
                let place = matches!(node.op, Inst::Addr { base, index, .. } if index == v && base != v);
                *only_places.entry(v).or_insert(true) &= place;
                let access = match node.op {
                    Inst::Load(ty, _, off, _) => Some((ty.bytes(), off)),
                    Inst::Store(x, p, off, _) if p == v && x != v => Some((f.ty(x).bytes(), off)),
                    _ => None,
                };
                let all = accessed.entry(v).or_insert(access);
                *all = all.filter(|a| access == Some(*a));
            });
        }
        f.term_operands(&d.term, |v| {
            only_places.insert(v, false);
            accessed.insert(v, None);
        });
    }
    let lives = |v: Value| match f.values[v].def {
        Def::Param(b, _) => Some(b),
        Def::Inst(i, _) => home.get(&i).copied(),
    };
    let outside = |l: LoopId, v: Value| lives(v).is_some_and(|b| !loops.contains(l, b));
    let mut found: Vec<Split> = vec![];
    let mut settled: FxHashSet<Value> = FxHashSet::default();
    let mut bases: FxHashMap<LoopId, Vec<(Value, Value, u32)>> = FxHashMap::default();
    for (b, d) in f.blocks.iter_enumerated().filter(|b| cfg.reachable(b.0)) {
        let l = loops.of[b];
        if l.is_none() {
            continue;
        }
        for &inst in &d.insts {
            let Inst::Addr { base, index, scale, disp } = f.insts[inst].op else { continue };
            let place = f.insts[inst].first;
            if index.is_some()
                && outside(l, base)
                && !outside(l, index)
                && let Some((size, off)) = accessed.get(&place).copied().flatten()
                && size == scale
                && off != 0
                && let Some(disp) = disp.checked_add(off)
            {
                let before = cfg.idom[loops.loops[l].header];
                let own = bases.entry(l).or_default();
                let known = own.contains(&(base, Value::NONE, disp as u32));
                if loops.of[before] == loops.loops[l].parent && (known || own.len() < MOST_BASES) {
                    if !known {
                        own.push((base, Value::NONE, disp as u32));
                    }
                    found.push(Split { inst, base, fixed: Value::NONE, moving: index, scale, disp, before });
                    settled.insert(place);
                    continue;
                }
            }
            if index.is_none() || !sums(index) || !only_places.get(&index).is_some_and(|o| *o) || !outside(l, base) || lives(index) != Some(b) {
                continue;
            }
            let Some(Inst::Bin(_, x, y)) = f.def_inst(index) else { continue };
            let (fixed, moving) = match (outside(l, x), outside(l, y)) {
                (true, false) => (x, y),
                (false, true) => (y, x),
                _ => continue,
            };
            let mut out = l;
            while loops.loops[out].parent.is_some() && outside(loops.loops[out].parent, base) && outside(loops.loops[out].parent, fixed) {
                out = loops.loops[out].parent;
            }
            let before = cfg.idom[loops.loops[out].header];
            if loops.of[before] != loops.loops[out].parent {
                continue;
            }
            let own = bases.entry(l).or_default();
            if !own.contains(&(base, fixed, scale)) {
                if own.len() == MOST_BASES {
                    continue;
                }
                own.push((base, fixed, scale));
            }
            found.push(Split { inst, base, fixed, moving, scale, disp: 0, before });
        }
    }
    if found.is_empty() {
        return None;
    }
    let mut f = f.clone();
    let mut made: FxHashMap<(Value, Value, u32, i32, Block), Value> = FxHashMap::default();
    for s in found {
        let pointer = f.ty(s.base);
        let base = *made.entry((s.base, s.fixed, s.scale, s.disp, s.before)).or_insert_with(|| {
            let i = f.make_inst(Inst::Addr { base: s.base, index: s.fixed, scale: s.scale, disp: s.disp }, &[pointer], Span::NONE);
            f.blocks[s.before].insts.push(i);
            f.insts[i].first
        });
        let is_settled = settled.contains(&f.insts[s.inst].first);
        let Inst::Addr { base: from, index, disp, .. } = &mut f.insts[s.inst].op else { unreachable!() };
        (*from, *index) = (base, s.moving);
        if is_settled {
            *disp = 0;
        }
    }
    for i in f.insts.iter_mut() {
        if let Inst::Load(_, p, off, _) | Inst::Store(_, p, off, _) = &mut i.op
            && settled.contains(p)
        {
            *off = 0;
        }
    }
    Some(f)
}
