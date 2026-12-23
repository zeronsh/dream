use crate::edit::append_args;
use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub fn repair(f: &mut Function, cfg: &Cfg, defs: &FxHashMap<Value, Vec<(Block, Value)>>) {
    if defs.is_empty() {
        return;
    }
    let mut r = Repair { cfg, defs, params: FxHashMap::default(), order: vec![], seen: FxHashMap::default() };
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

struct Repair<'a> {
    cfg: &'a Cfg,
    defs: &'a FxHashMap<Value, Vec<(Block, Value)>>,
    params: FxHashMap<(Block, Value), Value>,
    order: Vec<(Block, Value)>,
    seen: FxHashMap<(Block, Value), Value>,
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
        if let Some(x) = self.seen.get(&(b, v)) {
            return *x;
        }
        let defs = &self.defs[&v];
        let mut at = b;
        let found = loop {
            if let Some(d) = defs.iter().find(|d| d.0 == at) {
                break d.1;
            }
            match self.cfg.preds[at] {
                [p] => at = p,
                [] => unreachable!("{v} is not defined on a path to {b}"),
                _ => {
                    let ty = f.ty(v);
                    break *self.params.entry((at, v)).or_insert_with(|| {
                        self.order.push((at, v));
                        f.add_param(at, ty)
                    });
                }
            }
        };
        self.seen.insert((b, v), found);
        found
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
