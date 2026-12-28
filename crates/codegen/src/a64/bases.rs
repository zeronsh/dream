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
    let (old, mut f) = (f, f.clone());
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
    if let Some(why) = goes_elsewhere(old, &f) {
        panic!("a base is made before the loop, but {why}");
    }
    Some(f)
}

type Sum = (Vec<(Value, u32)>, i64);

fn sum_of(f: &Function, op: &Inst, known: usize, opens: bool) -> Option<Sum> {
    let Inst::Addr { base, index, scale, disp } = *op else { return None };
    let (mut parts, mut disp) = (vec![], disp as i64);
    match f.values[base].def {
        Def::Inst(i, _) if i.0 as usize >= known => {
            let Inst::Addr { base, index, scale, disp: more } = f.insts[i].op else { return None };
            parts.extend([(base, 1), (index, scale)]);
            disp += more as i64;
        }
        _ => parts.push((base, 1)),
    }
    match index.is_some().then(|| f.def_inst(index)).flatten().filter(|_| opens) {
        Some(Inst::Bin(BinOp::Add, x, y)) => parts.extend([(x, scale), (y, scale)]),
        _ => parts.push((index, scale)),
    }
    parts.retain(|p| p.0.is_some());
    parts.sort_unstable_by_key(|p| (p.0.0, p.1));
    Some((parts, disp))
}

fn goes_elsewhere(old: &Function, new: &Function) -> Option<String> {
    let known = old.insts.len();
    let mut moved: FxHashMap<Value, i64> = FxHashMap::default();
    for (i, was) in old.insts.iter_enumerated().filter(|(i, was)| was.op != new.insts[*i].op) {
        let Some(now) = sum_of(new, &new.insts[i].op, known, false) else { continue };
        let by = [false, true].into_iter().filter_map(|opens| sum_of(old, &was.op, known, opens)).find(|s| s.0 == now.0).map(|s| s.1 - now.1);
        match by {
            None => return Some(format!("{:?} became {:?}, which is another place", was.op, new.insts[i].op)),
            Some(0) => {}
            Some(by) => _ = moved.insert(was.first, by),
        }
    }
    let by = |v: Value| moved.get(&v).copied().unwrap_or(0);
    for d in new.blocks.iter() {
        for &i in &d.insts {
            let now = &new.insts[i].op;
            let mut is_moved = false;
            let mut read = |v: Value| is_moved |= by(v) != 0;
            let is_same = match (*now, old.insts.get(i).map(|i| i.op)) {
                (Inst::Load(ty, p, off, how), Some(Inst::Load(as_before, q, was, kind))) => (ty, p, how) == (as_before, q, kind) && off as i64 == was as i64 + by(p),
                (Inst::Store(x, p, off, how), Some(Inst::Store(y, q, was, kind))) => {
                    read(x);
                    (x, p, how) == (y, q, kind) && off as i64 == was as i64 + by(p)
                }
                (_, was) => {
                    new.operands(now, &mut read);
                    was.is_none_or(|was| was == *now || matches!((was, *now), (Inst::Addr { .. }, Inst::Addr { .. })))
                }
            };
            if !is_same || is_moved {
                return Some(format!("{now:?} was {:?}", old.insts.get(i).map(|i| i.op)));
            }
        }
        let mut is_moved = false;
        new.term_operands(&d.term, |v| is_moved |= by(v) != 0);
        if is_moved {
            return Some("a place that was moved goes to another block".into());
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use dream_ir::parse::parse_module;

    #[test]
    fn a_base_that_leads_to_another_place_is_told() {
        let m = parse_module("func @f(v0: ptr, v1: i64, v2: i64) {\nb0:\n  v3 = iconst.i64 0\n  jump b1(v3)\nb1(v4: i64):\n  v5 = add v4, v2\n  v6 = addr v0 + v5 * 8\n  v7 = load.i64 v6 align 8\n  v8 = addr v0 + v4 * 8\n  store v7, v8 + 24 align 8\n  v9 = iconst.i64 1\n  v10 = add v4, v9\n  v11 = cmp.slt v10, v1\n  br v11, b1(v10), b2\nb2:\n  ret\n}\n").unwrap();
        let old = m.bodies[m.find("f").unwrap()].as_ref().unwrap();
        let new = before_the_loop(old).unwrap();
        assert_eq!(goes_elsewhere(old, &new), None);
        let mut told = 0;
        for i in new.insts.ids() {
            let mut wrong = new.clone();
            match &mut wrong.insts[i].op {
                Inst::Addr { disp, .. } | Inst::Load(_, _, disp, _) | Inst::Store(_, _, disp, _) => *disp += 8,
                _ => continue,
            }
            assert!(goes_elsewhere(old, &wrong).is_some(), "{:?}", wrong.insts[i].op);
            told += 1;
        }
        assert!(told >= 6, "{told}");
    }
}
