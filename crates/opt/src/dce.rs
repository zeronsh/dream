use crate::pm::{Body, Change, ModCx, Pass};
use dream_base::BitSet;
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const DCE: Pass = Pass { name: "dce", run: |b| sweep(b) };

pub const DROP_FACTS: Pass = Pass { name: "drop-facts", run: drop_facts };

pub fn drop_facts(b: &mut Body) -> Change {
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
    eliminate(&mut b.f, b.cx, &cfg)
}
pub fn sweep_with(b: &mut Body, cfg: &Cfg) -> Change {
    eliminate(&mut b.f, b.cx, cfg)
}

struct Marks {
    live: BitSet,
    keep: BitSet,
    work: Vec<Value>,
}
impl Marks {
    #[inline]
    fn mark(&mut self, v: Value) {
        self.live.insert(v.0 as usize);
    }
    #[inline]
    fn revive(&mut self, v: Value) {
        if self.live.insert(v.0 as usize) {
            self.work.push(v);
        }
    }
    #[inline]
    fn is_live(&self, v: Value) -> bool {
        self.live.contains(v.0 as usize)
    }
}

fn given_results(f: &Function, rpo: &[Block]) -> Vec<u32> {
    let mut lead = vec![];
    for &b in rpo {
        if let Term::Invoke { ok, err, .. } = f.blocks[b].term {
            lead.resize(f.blocks.len(), 0u32);
            for t in [ok, err] {
                let n = (f.blocks[t.block].params.len() - t.args.len()) as u32;
                let l = &mut lead[t.block.0 as usize];
                *l = n.max(*l);
            }
        }
    }
    lead
}

fn frees_nothing(f: &Function, keep: &BitSet, dead: InstId) -> bool {
    let mut nothing = crate::simplify::is_leaf(&f.insts[dead].op) || matches!(f.insts[dead].op, Inst::Bin(..) | Inst::Cmp(..) | Inst::Cast(..));
    f.operands(&f.insts[dead].op, |v| {
        if let Def::Inst(i, _) = f.values[v].def {
            let op = &f.insts[i].op;
            nothing &= !keep.contains(i.0 as usize) || crate::simplify::is_leaf(op) || matches!(op, Inst::Call(..));
        }
    });
    nothing
}

fn eliminate(f: &mut Function, cx: &ModCx, cfg: &Cfg) -> Change {
    let rpo = &cfg.rpo[..];
    let mut m = Marks { live: BitSet::new(f.values.len()), keep: BitSet::new(f.insts.len()), work: vec![] };
    let mut back: Vec<Target> = vec![];
    let mut doomed = 0;
    let given = given_results(f, rpo);
    let lead = |b: Block| given.get(b.0 as usize).map_or(0, |l| *l as usize);
    for &b in rpo.iter().rev() {
        let here = cfg.order[b];
        f.successors(b, |t| {
            if t.args.is_empty() {
                return;
            }
            let params = &f.blocks[t.block].params;
            let (off, lead) = (params.len() - t.args.len(), lead(t.block));
            if cfg.order[t.block] <= here {
                back.push(t);
            }
            for (k, &v) in f.vals[t.args].iter().enumerate() {
                if k + off < lead || m.is_live(params[k + off]) {
                    m.mark(v);
                }
            }
        });
        match f.blocks[b].term {
            Term::Jump(_) => {}
            Term::Br { cond, .. } => m.mark(cond),
            Term::Switch { val, .. } => m.mark(val),
            Term::Invoke { callee, args, .. } => {
                if let Callee::Indirect(v, _) = callee {
                    m.mark(v);
                }
                f.vals[args].iter().for_each(|v| m.mark(*v));
            }
            ref t => f.term_operands(t, |v| m.mark(v)),
        }
        for &i in f.blocks[b].insts.iter().rev() {
            let node = &f.insts[i];
            let wanted = node.count > 0 && (m.is_live(node.first) || node.count > 1 && node.results().any(|r| m.is_live(r)));
            if wanted || node.op.has_effect() && !removable_call(cx, &node.op) {
                m.keep.insert(i.0 as usize);
                f.operands(&node.op, |v| m.mark(v));
            } else {
                doomed += 1;
            }
        }
    }
    let revive_edge = |m: &mut Marks, t: Target, k: usize| {
        if let Some(j) = (k + t.args.len()).checked_sub(f.blocks[t.block].params.len()) {
            m.revive(f.vals[t.args][j]);
        }
    };
    for t in back {
        for (k, p) in f.blocks[t.block].params.iter().enumerate() {
            if m.is_live(*p) {
                revive_edge(&mut m, t, k);
            }
        }
    }
    while let Some(v) = m.work.pop() {
        match f.values[v].def {
            Def::Inst(i, _) => {
                if m.keep.insert(i.0 as usize) {
                    doomed -= 1;
                    f.operands(&f.insts[i].op, |v| m.revive(v));
                }
            }
            Def::Param(b, k) => {
                let mut last = Block::NONE;
                for &p in &cfg.preds[b] {
                    if p != last {
                        f.successors(p, |t| {
                            if t.block == b {
                                revive_edge(&mut m, t, k as usize);
                            }
                        });
                    }
                    last = p;
                }
            }
        }
    }
    let mut change = Change::None;
    if doomed > 0 {
        for &b in rpo {
            let mut left = std::mem::take(&mut f.blocks[b].insts);
            left.retain(|i| {
                let kept = m.keep.contains(i.0 as usize);
                if !kept {
                    change = change.max(if frees_nothing(f, &m.keep, *i) { Change::Marks } else { Change::Insts });
                }
                kept
            });
            f.blocks[b].insts = left;
        }
    }
    let mut trimmed: Vec<Option<Vec<bool>>> = vec![];
    for &b in &rpo[1..] {
        if f.blocks[b].params.iter().all(|p| m.is_live(*p)) {
            continue;
        }
        let lead = lead(b);
        let kept: Vec<bool> = f.blocks[b].params.iter().enumerate().map(|(k, p)| k < lead || m.is_live(*p)).collect();
        if kept.iter().all(|k| *k) {
            continue;
        }
        let mut at = 0;
        f.blocks[b].params.retain(|_| {
            at += 1;
            kept[at - 1]
        });
        for (k, p) in f.blocks[b].params.iter().enumerate() {
            f.values[*p].def = Def::Param(b, k as u32);
        }
        trimmed.resize(f.blocks.len(), None);
        trimmed[b.0 as usize] = Some(kept);
    }
    if trimmed.is_empty() {
        return change;
    }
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
    Change::Insts
}
