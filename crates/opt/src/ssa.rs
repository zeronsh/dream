use crate::edit::append_args;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub fn repair(f: &mut Function, cfg: &Cfg, defs: &FxHashMap<Value, Vec<(Block, Value)>>) {
    if defs.is_empty() {
        return;
    }
    let mut r = Repair { cfg, defs, joins: Joins::of(cfg), homes: FxHashMap::default(), params: FxHashMap::default(), order: vec![] };
    for &b in &cfg.rpo {
        for k in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            let mut hit = false;
            f.operands(&f.insts[i].op, |v| hit |= defs.contains_key(&v));
            if hit {
                let map = r.resolve(f, b, |f, g| f.operands(&f.insts[i].op, g));
                f.map_operands(i, |v| map.iter().find(|m| m.0 == v).map_or(v, |m| m.1));
            }
        }
        let mut hit = false;
        f.term_operands(&f.blocks[b].term, |v| hit |= defs.contains_key(&v));
        if hit {
            let map = r.resolve(f, b, |f, g| f.term_operands(&f.blocks[b].term, g));
            f.map_term_operands(b, |v| map.iter().find(|m| m.0 == v).map_or(v, |m| m.1));
        }
    }
    let mut edges: FxHashMap<(Block, Block), Vec<Value>> = FxHashMap::default();
    let mut touched: Vec<Block> = vec![];
    let mut k = 0;
    while k < r.order.len() {
        let (b, v) = r.order[k];
        k += 1;
        let mut last = Block::NONE;
        for &p in &cfg.preds[b] {
            if p != last {
                last = p;
                let x = r.at_end(f, p, v);
                edges.entry((p, b)).or_default().push(x);
                touched.push(p);
            }
        }
    }
    touched.sort_unstable();
    touched.dedup();
    for p in touched {
        append_args(f, p, |_, s| edges.get(&(p, s)).cloned().unwrap_or_default());
    }
}

struct Joins {
    first: Vec<u32>,
    all: Vec<Block>,
}
impl Joins {
    fn of(cfg: &Cfg) -> Joins {
        let mut last = vec![Block::NONE; cfg.idom.len()];
        let mut each = |found: &mut dyn FnMut(Block, Block)| {
            last.fill(Block::NONE);
            for &b in cfg.rpo.iter().filter(|b| cfg.preds[**b].len() > 1) {
                for &p in &cfg.preds[b] {
                    let mut at = p;
                    while at != cfg.idom[b] && last[at.0 as usize] != b {
                        last[at.0 as usize] = b;
                        found(at, b);
                        at = cfg.idom[at];
                    }
                }
            }
        };
        let mut first = vec![0u32; cfg.idom.len() + 2];
        each(&mut |at, _| first[at.0 as usize + 2] += 1);
        for i in 2..first.len() {
            first[i] += first[i - 1];
        }
        let mut all = vec![Block::NONE; first[first.len() - 1] as usize];
        each(&mut |at, b| {
            let next = &mut first[at.0 as usize + 1];
            all[*next as usize] = b;
            *next += 1;
        });
        Joins { first, all }
    }
    fn after(&self, b: Block) -> &[Block] {
        &self.all[self.first[b.0 as usize] as usize..self.first[b.0 as usize + 1] as usize]
    }
}

struct Repair<'a> {
    cfg: &'a Cfg,
    defs: &'a FxHashMap<Value, Vec<(Block, Value)>>,
    joins: Joins,
    homes: FxHashMap<Value, Vec<Block>>,
    params: FxHashMap<(Block, Value), Value>,
    order: Vec<(Block, Value)>,
}
impl Repair<'_> {
    fn resolve(&mut self, f: &mut Function, b: Block, each: impl Fn(&Function, &mut dyn FnMut(Value))) -> Vec<(Value, Value)> {
        let mut used = vec![];
        each(f, &mut |v| {
            if self.defs.contains_key(&v) && !used.contains(&v) {
                used.push(v);
            }
        });
        used.into_iter().map(|v| (v, self.at_end(f, b, v))).collect()
    }
    fn at_end(&mut self, f: &mut Function, b: Block, v: Value) -> Value {
        let defs = &self.defs[&v];
        let homes = self.homes.entry(v).or_insert_with(|| {
            let mut homes: Vec<Block> = defs.iter().map(|d| d.0).filter(|b| self.cfg.reachable(*b)).collect();
            let mut seen: FxHashSet<Block> = homes.iter().copied().collect();
            let mut k = 0;
            while k < homes.len() {
                homes.extend(self.joins.after(homes[k]).iter().filter(|b| seen.insert(**b)));
                k += 1;
            }
            homes.sort_unstable_by_key(|b| self.cfg.rank(*b));
            homes
        });
        let before = homes.partition_point(|h| self.cfg.rank(*h) <= self.cfg.rank(b));
        let home = homes[..before].iter().rev().copied().find(|h| self.cfg.dominates(*h, b));
        let at = home.unwrap_or_else(|| unreachable!("{v} is not defined on a path to {b}"));
        if let Some(d) = defs.iter().find(|d| d.0 == at) {
            return d.1;
        }
        *self.params.entry((at, v)).or_insert_with(|| {
            self.order.push((at, v));
            let ty = f.ty(v);
            f.add_param(at, ty)
        })
    }
}

pub fn forward_same(f: &mut Function, cfg: &Cfg) -> bool {
    let mut now: Vec<Value> = f.values.ids().collect();
    for &b in &cfg.rpo[1..] {
        let given = cfg.preds[b].iter().all(|p| !matches!(f.blocks[*p].term, Term::Invoke { .. }));
        if given {
            f.blocks[b].params.iter().for_each(|p| now[p.0 as usize] = Value::NONE);
        }
    }
    let mut again = true;
    while again {
        again = false;
        for &b in &cfg.rpo {
            let mut arriving = vec![];
            f.successors(b, |t| arriving.push(t));
            for t in arriving {
                for (p, a) in f.blocks[t.block].params.iter().zip(&f.vals[t.args]) {
                    let (old, new) = (now[p.0 as usize], now[a.0 as usize]);
                    if old == *p || new == Value::NONE || old == new {
                        continue;
                    }
                    now[p.0 as usize] = if old == Value::NONE { new } else { *p };
                    again = true;
                }
            }
        }
    }
    let changed = f.values.ids().any(|v| now[v.0 as usize] != v && now[v.0 as usize] != Value::NONE);
    if changed {
        f.values.ids().filter(|v| now[v.0 as usize] == Value::NONE).collect::<Vec<_>>().into_iter().for_each(|v| now[v.0 as usize] = v);
        crate::edit::rename_all(f, cfg.rpo.iter().copied(), &now);
    }
    changed
}
