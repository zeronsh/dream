use crate::isel::Sum;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::*;

const MOST_BLOCKS: usize = 96;
const END: u32 = u32::MAX;

struct Read {
    block: Block,
    at: u32,
    by: Value,
}

struct Place {
    v: Value,
    parts: [Value; 2],
    block: Block,
    at: u32,
}

struct Reads {
    of: FxHashMap<Value, Vec<Read>>,
    calls: Vec<Vec<u32>>,
}

fn calls_at_its_end(t: &Term) -> bool {
    matches!(t, Term::Invoke { .. })
}

fn stands_still(f: &Function, v: Value) -> bool {
    matches!(f.def_inst(v), Some(Inst::SlotAddr(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(..) | Inst::Iconst(..) | Inst::ThreadPtr))
}

fn places(f: &Function, cfg: &Cfg, folded: &impl Fn(Value) -> Option<Sum>) -> Vec<Place> {
    let mut found = vec![];
    for &block in &cfg.rpo {
        for (k, &i) in f.blocks[block].insts.iter().enumerate() {
            let node = &f.insts[i];
            if node.count == 1
                && let Some(Sum { base, index, .. }) = folded(node.first)
                && index.is_some()
                && !stands_still(f, base)
                && !stands_still(f, index)
            {
                found.push(Place { v: node.first, parts: [base, index], block, at: k as u32 });
            }
        }
    }
    found
}

pub fn better_whole(f: &Function, cfg: &Cfg, folded: impl Fn(Value) -> Option<Sum>) -> Vec<Value> {
    let has_call = |b: &Block| calls_at_its_end(&f.blocks[*b].term) || f.blocks[*b].insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Call(..)));
    if !cfg.rpo.iter().any(has_call) {
        return vec![];
    }
    let mut found = places(f, cfg, &folded);
    if found.is_empty() {
        return vec![];
    }
    let reads = Reads::collect(f, cfg, &found, &folded);
    found.retain(|p| reads.live_behind_a_call(f, p, p.v) == Some(true) && p.parts.iter().all(|x| reads.live_behind_a_call(f, p, *x) == Some(false)));
    found.into_iter().map(|p| p.v).collect()
}

impl Reads {
    fn collect(f: &Function, cfg: &Cfg, places: &[Place], folded: &impl Fn(Value) -> Option<Sum>) -> Reads {
        let mut of: FxHashMap<Value, Vec<Read>> = FxHashMap::default();
        places.iter().flat_map(|p| p.parts.into_iter().chain([p.v])).for_each(|v| _ = of.entry(v).or_default());
        let mut calls = vec![vec![]; f.blocks.len()];
        for &block in &cfg.rpo {
            let d = &f.blocks[block];
            for (k, &i) in d.insts.iter().enumerate() {
                let node = &f.insts[i];
                if matches!(node.op, Inst::Call(..)) {
                    calls[block.0 as usize].push(k as u32);
                }
                if node.count == 1 && folded(node.first).is_some() {
                    of.entry(node.first).or_default();
                }
            }
            if calls_at_its_end(&d.term) {
                calls[block.0 as usize].push(END - 1);
            }
        }
        for &block in &cfg.rpo {
            let d = &f.blocks[block];
            let mut read = |v: Value, at: u32, by: Value| {
                if let Some(all) = of.get_mut(&v) {
                    all.push(Read { block, at, by });
                }
            };
            for (k, &i) in d.insts.iter().enumerate() {
                let node = &f.insts[i];
                let by = if node.count == 1 && folded(node.first).is_some() { node.first } else { Value::NONE };
                f.operands(&node.op, |v| read(v, k as u32, by));
            }
            f.term_operands(&d.term, |v| read(v, END, Value::NONE));
        }
        Reads { of, calls }
    }

    fn points(&self, v: Value, but: Value, out: &mut Vec<(Block, u32)>) {
        for r in self.of.get(&v).into_iter().flatten().filter(|r| r.by.is_none() || r.by != but) {
            if r.by.is_none() { out.push((r.block, r.at)) } else { self.points(r.by, but, out) }
        }
    }

    fn live_behind_a_call(&self, f: &Function, p: &Place, x: Value) -> Option<bool> {
        let mut points = vec![];
        self.points(x, p.v, &mut points);
        if x != p.v {
            points.push((p.block, p.at));
        } else if points.iter().all(|q| q.0 == p.block) {
            let call = self.calls[p.block.0 as usize].iter().find(|c| **c > p.at);
            return Some(call.is_some_and(|c| points.iter().any(|q| q.1 > *c)));
        }
        let made_in = |b: Block| match f.values[x].def {
            Def::Param(at, _) => at == b,
            Def::Inst(i, _) => f.blocks[b].insts.contains(&i),
        };
        let mut seen: FxHashSet<(Block, bool)> = FxHashSet::default();
        let mut work = vec![(p.block, p.at + 1, false)];
        while let Some((b, from, mut crossed)) = work.pop() {
            let mut behind = crossed.then_some(from);
            if !crossed && let Some(c) = self.calls[b.0 as usize].iter().find(|c| **c >= from) {
                behind = Some(c + 1);
                crossed = true;
            }
            if behind.is_some_and(|start| points.iter().any(|q| q.0 == b && q.1 >= start)) {
                return Some(true);
            }
            f.successors(b, |t| {
                if !made_in(t.block) && seen.insert((t.block, crossed)) {
                    work.push((t.block, 0, crossed));
                }
            });
            if seen.len() > MOST_BLOCKS {
                return None;
            }
        }
        Some(false)
    }
}
