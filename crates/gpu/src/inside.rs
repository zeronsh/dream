use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, Cc, Def, Function, Inst, InstId, Term, UnOp, Value};

const MOST: usize = 8;

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Within {
    pub input: usize,
    pub at: i32,
}

#[derive(Clone, Copy, Debug)]
pub struct Asked {
    pub cond: Value,
    pub most: Value,
    pub size: Value,
}

fn ways(f: &Function, cfg: &Cfg, x: Value, is_most: &dyn Fn(Value) -> bool) -> Vec<(Block, Value)> {
    fn is_past(f: &Function, c: Value, x: Value, is_most: &dyn Fn(Value) -> bool, past: bool) -> Option<Value> {
        match f.def_inst(c)? {
            Inst::Cmp(cc, a, b) => {
                let (cc, most) = if a == x { (cc, b) } else if b == x { (cc.swap(), a) } else { return None };
                (cc == if past { Cc::Uge } else { Cc::Ult } && is_most(most)).then_some(most)
            }
            Inst::Bin(o, a, b) if o == if past { BinOp::Or } else { BinOp::And } => is_past(f, a, x, is_most, past).or_else(|| is_past(f, b, x, is_most, past)),
            Inst::Un(UnOp::Not, a) => is_past(f, a, x, is_most, !past),
            _ => None,
        }
    }
    let mut all = vec![];
    for &b in &cfg.rpo {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        for (past, to) in [(false, then.block), (true, els.block)] {
            if then.block != els.block
                && cfg.preds[to].len() == 1
                && let Some(most) = is_past(f, cond, x, is_most, past)
            {
                all.push((to, most));
            }
        }
    }
    all
}

fn chooses(f: &Function, asked: &FxHashSet<Value>) -> FxHashSet<Value> {
    let mut wanted: Vec<Value> = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Select(c, ..) = f.insts[*i].op {
            wanted.push(c);
        }
    }
    let mut seen = FxHashSet::default();
    while let Some(v) = wanted.pop() {
        if !seen.insert(v) {
            continue;
        }
        match f.def_inst(v) {
            Some(Inst::Bin(BinOp::And | BinOp::Or, a, b)) => wanted.extend([a, b]),
            Some(Inst::Un(UnOp::Not, a)) => wanted.push(a),
            _ => {}
        }
    }
    seen.retain(|v| asked.contains(v));
    seen
}

pub fn asked_of_all(f: &Function, within: &[Within], word_at: &dyn Fn(Value) -> Option<i32>, told: &FxHashSet<Value>) -> Vec<Asked> {
    let cfg = Cfg::compute(f);
    let mut all = vec![];
    for w in within {
        let x = f.blocks[Function::ENTRY].params[w.input];
        let ways = ways(f, &cfg, x, &|v| word_at(v) == Some(w.at));
        for b in &cfg.rpo {
            let Some((_, most)) = ways.iter().find(|(way, _)| cfg.dominates(*way, *b)) else { continue };
            for i in &f.blocks[*b].insts {
                let Inst::Cmp(cc, a, b) = f.insts[*i].op else { continue };
                let size = if a == x && cc == Cc::Ult { b } else if b == x && cc == Cc::Ugt { a } else { continue };
                if told.contains(&size) && size != *most {
                    all.push(Asked { cond: f.insts[*i].first, most: *most, size });
                }
            }
        }
    }
    let useful = chooses(f, &all.iter().map(|a| a.cond).collect());
    all.retain(|a| useful.contains(&a.cond));
    all.truncate(MOST);
    all
}

pub fn is_answered(f: &mut Function, asked: &[Asked]) {
    let mut known: FxHashMap<Value, bool> = asked.iter().map(|a| (a.cond, true)).collect();
    let mut same: FxHashMap<Value, Value> = FxHashMap::default();
    let less = |f: &Function, x: Value, k: Value| {
        asked.iter().any(|a| {
            let of = match f.def_inst(a.cond) {
                Some(Inst::Cmp(_, p, q)) => if p == a.size { q } else { p },
                _ => return false,
            };
            of == x && matches!(f.def_inst(k), Some(Inst::Bin(BinOp::Add, s, one)) if s == a.size && f.as_iconst(one).is_some_and(|k| k as i32 == -1))
        })
    };
    let mut nearer: Vec<(InstId, Value)> = vec![];
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Inst::Bin(BinOp::UMin, x, k) = f.insts[*i].op {
            if less(f, x, k) {
                nearer.push((*i, x));
            } else if less(f, k, x) {
                nearer.push((*i, k));
            }
        }
    }
    nearer.into_iter().for_each(|(i, x)| _ = same.insert(f.insts[i].first, x));
    for b in Cfg::compute(f).rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| same.get(&v).copied().unwrap_or(v));
            let v = f.insts[i].first;
            let of = |v: Value| known.get(&v).copied();
            match f.insts[i].op {
                Inst::Bin(o @ (BinOp::And | BinOp::Or), a, b) if of(a).is_some() || of(b).is_some() => {
                    let (is, other) = if let Some(is) = of(a) { (is, b) } else { (of(b).unwrap(), a) };
                    if is == (o == BinOp::And) {
                        match of(other) {
                            Some(k) => _ = known.insert(v, k),
                            None => _ = same.insert(v, other),
                        }
                    } else {
                        known.insert(v, is);
                    }
                }
                Inst::Un(UnOp::Not, a) if of(a).is_some() => _ = known.insert(v, !of(a).unwrap()),
                Inst::Select(c, a, b) if of(c).is_some() => _ = same.insert(v, if of(c).unwrap() { a } else { b }),
                _ => {}
            }
            if let Some(x) = same.get(&v).copied() {
                same.insert(v, same.get(&x).copied().unwrap_or(x));
            }
        }
        f.map_term_operands(b, |v| same.get(&v).copied().unwrap_or(v));
        if let Term::Br { cond, then, els, .. } = f.blocks[b].term
            && let Some(is) = known.get(&cond)
        {
            f.blocks[b].term = Term::Jump(if *is { then } else { els });
        }
    }
    for (v, is) in known {
        let Def::Inst(i, _) = f.values[v].def else { continue };
        f.insts[i].op = Inst::Iconst(dream_ir::Type::B1, is as i64);
    }
}
