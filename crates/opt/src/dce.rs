use crate::pm::{Body, Change, ModCx, Pass};
use dream_base::{BitSet, List};
use dream_ir::*;

pub const DCE: Pass = Pass { name: "dce", run: |b| sweep(b) };

pub const DROP_FACTS: Pass = Pass { name: "drop-facts", run: drop_facts };

fn drop_facts(b: &mut Body) -> Change {
    let mut changed = false;
    let Function { blocks, insts, .. } = &mut b.f;
    for bd in blocks.iter_mut() {
        let n = bd.insts.len();
        bd.insts.retain(|i| !matches!(insts[*i].op, Inst::Assume(_) | Inst::Valid(..)));
        changed |= bd.insts.len() != n;
    }
    if changed { sweep(b).max(Change::Marks) } else { Change::None }
}

pub fn removable_call(cx: &ModCx, op: &Inst) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if cx.summary(*g).removable)
}

pub fn sweep(b: &mut Body) -> Change {
    let cfg = b.cfg();
    eliminate(&mut b.f, b.cx, &cfg.rpo)
}

fn eliminate(f: &mut Function, cx: &ModCx, rpo: &[Block]) -> Change {
    let mut live = BitSet::new(f.values.len());
    let mut keep = BitSet::new(f.insts.len());
    let mut work: Vec<Value> = vec![];
    let mark = |v: Value, live: &mut BitSet, work: &mut Vec<Value>| {
        if live.insert(v.0 as usize) {
            work.push(v);
        }
    };
    let mut start = vec![0u32; f.blocks.len() + 1];
    for &b in rpo {
        f.successors(b, |t| start[t.block.0 as usize + 1] += 1);
    }
    for i in 0..f.blocks.len() {
        start[i + 1] += start[i];
    }
    let mut incoming = vec![List::EMPTY; start[f.blocks.len()] as usize];
    let mut fill = start.clone();
    for &b in rpo {
        f.successors(b, |t| {
            let k = &mut fill[t.block.0 as usize];
            incoming[*k as usize] = t.args;
            *k += 1;
        });
        for &i in &f.blocks[b].insts {
            let op = &f.insts[i].op;
            if op.has_effect() && !removable_call(cx, op) {
                keep.insert(i.0 as usize);
                f.operands(op, |v| mark(v, &mut live, &mut work));
            }
        }
        match f.blocks[b].term {
            Term::Jump(_) => {}
            Term::Br { cond, .. } => mark(cond, &mut live, &mut work),
            Term::Switch { val, .. } => mark(val, &mut live, &mut work),
            Term::Invoke { callee, args, .. } => {
                if let Callee::Indirect(v, _) = callee {
                    mark(v, &mut live, &mut work);
                }
                f.vals[args].iter().for_each(|v| mark(*v, &mut live, &mut work));
            }
            ref t => f.term_operands(t, |v| mark(v, &mut live, &mut work)),
        }
    }
    let edges = |b: Block| start[b.0 as usize] as usize..start[b.0 as usize + 1] as usize;
    let lead = |f: &Function, b: Block| {
        let n = f.blocks[b].params.len();
        incoming[edges(b)].iter().map(|l| n - l.len()).max().unwrap_or(n)
    };
    for &b in rpo {
        let lead = lead(f, b);
        if lead > 0 {
            for l in &incoming[edges(b)] {
                let off = f.blocks[b].params.len() - l.len();
                f.vals[*l][..lead - off].iter().for_each(|v| mark(*v, &mut live, &mut work));
            }
        }
    }
    while let Some(v) = work.pop() {
        match f.values[v].def {
            Def::Inst(i, _) => {
                if keep.insert(i.0 as usize) {
                    f.operands(&f.insts[i].op, |v| mark(v, &mut live, &mut work));
                }
            }
            Def::Param(b, k) => {
                let n = f.blocks[b].params.len();
                for l in &incoming[edges(b)] {
                    if let Some(j) = (k as usize + l.len()).checked_sub(n) {
                        mark(f.vals[*l][j], &mut live, &mut work);
                    }
                }
            }
        }
    }
    let mut change = Change::None;
    let Function { blocks, insts, .. } = &mut *f;
    for &b in rpo {
        blocks[b].insts.retain(|i| {
            let kept = keep.contains(i.0 as usize);
            if !kept {
                change = change.max(if crate::simplify::is_leaf(&insts[*i].op) { Change::Marks } else { Change::Insts });
            }
            kept
        });
    }
    let mut trimmed: Vec<Option<Vec<bool>>> = vec![None; f.blocks.len()];
    let mut any = false;
    for &b in &rpo[1..] {
        if f.blocks[b].params.iter().all(|p| live.contains(p.0 as usize)) {
            continue;
        }
        let lead = lead(f, b);
        let kept: Vec<bool> = f.blocks[b].params.iter().enumerate().map(|(k, p)| k < lead || live.contains(p.0 as usize)).collect();
        if kept.iter().all(|k| *k) {
            continue;
        }
        any = true;
        let mut at = 0;
        f.blocks[b].params.retain(|_| {
            at += 1;
            kept[at - 1]
        });
        for (k, p) in f.blocks[b].params.iter().enumerate() {
            f.values[*p].def = Def::Param(b, k as u32);
        }
        trimmed[b.0 as usize] = Some(kept);
    }
    if any {
        let mut vals = std::mem::take(&mut f.vals);
        for &p in rpo {
            f.map_targets(p, |t| {
                let Some(kept) = &trimmed[t.block.0 as usize] else { return t };
                let off = kept.len() - t.args.len();
                let list = &mut vals[t.args];
                let mut at = 0;
                for j in 0..list.len() {
                    if kept[off + j] {
                        list[at] = list[j];
                        at += 1;
                    }
                }
                Target { block: t.block, args: t.args.sub(0, at) }
            });
        }
        f.vals = vals;
    }
    if any { Change::Insts } else { change }
}
