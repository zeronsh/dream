use super::edit::*;
use crate::clone::Cloner;
use dream_base::{BitSet, FxHashMap, IndexVec, List};
use dream_ir::cfg::{Cfg, Edges, LoopId, Loops};
use dream_ir::*;

const ROTATE_LIMIT: usize = 24;

struct Canon<'a> {
    f: &'a mut Function,
    loops: Loops,
    preds: IndexVec<Block, Vec<Block>>,
    ends: Vec<(Block, Block)>,
    changed: bool,
}

fn fold_branches(f: &mut Function, cfg: &Cfg) -> bool {
    let mut changed = false;
    for &b in &cfg.rpo {
        if let Term::Br { cond, then, els, .. } = f.blocks[b].term
            && let Some(c) = const_cond(f, cond)
        {
            f.blocks[b].term = Term::Jump(if c { then } else { els });
            changed = true;
        }
    }
    changed
}

pub fn run(f: &mut Function) -> bool {
    let mut cfg = Cfg::compute(f);
    let folded = fold_branches(f, &cfg);
    if folded {
        cfg = Cfg::compute(f);
    }
    let loops = Loops::compute(f, &cfg);
    if loops.loops.is_empty() {
        return folded;
    }
    let mut c = Canon { f, loops, preds: edges(&cfg), ends: vec![], changed: folded };
    c.entries_and_latches();
    c.rotate();
    let mut changed = c.changed;
    changed |= merge_chains(f, |_| false);
    changed |= simplify(f);
    changed
}

fn trivial_params(f: &mut Function, cfg: &Cfg, loops: &Loops) -> bool {
    let mut home: IndexVec<Value, Block> = IndexVec::from_elem(Block::NONE, f.values.len());
    for &b in &cfg.rpo {
        for &p in &f.blocks[b].params {
            home[p] = b;
        }
        for &i in &f.blocks[b].insts {
            for r in f.insts[i].results() {
                home[r] = b;
            }
        }
    }
    let mut map = Subst::default();
    let mut dead: FxHashMap<Block, Vec<bool>> = FxHashMap::default();
    loop {
        let before = map.len();
        for &b in &cfg.rpo[1..] {
            let preds = &cfg.preds[b];
            if f.blocks[b].params.is_empty() || preds.iter().any(|p| !matches!(f.blocks[*p].term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. })) {
                continue;
            }
            for k in 0..f.blocks[b].params.len() {
                let q = f.blocks[b].params[k];
                if map.contains_key(&q) {
                    continue;
                }
                let mut only: Option<Value> = None;
                let mut same = true;
                for &p in preds {
                    f.successors(p, |t| {
                        if t.block == b {
                            let mut v = f.vals[t.args][k];
                            while let Some(&x) = map.get(&v) {
                                v = x;
                            }
                            if v != q {
                                same &= only.is_none_or(|o| o == v);
                                only = Some(v);
                            }
                        }
                    });
                }
                if let (true, Some(v)) = (same, only)
                    && (loops.of[home[v]].is_none() || loops.contains(loops.of[home[v]], b))
                {
                    map.insert(q, v);
                    dead.entry(b).or_insert_with(|| vec![false; f.blocks[b].params.len()])[k] = true;
                }
            }
        }
        if map.len() == before {
            break;
        }
    }
    if map.is_empty() {
        return false;
    }
    resolve_map(&mut map);
    replace_uses(f, cfg.rpo.iter().copied(), &map);
    for (b, dead) in dead {
        remove_params(f, b, &cfg.preds[b], &dead);
    }
    true
}

pub fn simplify(f: &mut Function) -> bool {
    let mut cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    if loops.loops.is_empty() {
        return false;
    }
    let trimmed = trivial_params(f, &cfg, &loops);
    let mut c = Canon { f, loops, preds: edges(&cfg), ends: vec![], changed: trimmed };
    c.entries_and_latches();
    c.exits();
    if c.changed {
        cfg = Cfg::compute(c.f);
        c.loops = Loops::compute(c.f, &cfg);
    }
    while c.close(&cfg) {
        c.changed = true;
    }
    c.changed
}

fn edges(cfg: &Cfg) -> IndexVec<Block, Vec<Block>> {
    let mut e = IndexVec::from_elem(vec![], cfg.order.len());
    for &b in &cfg.rpo {
        e[b] = cfg.preds[b].to_vec();
    }
    e
}

impl Canon<'_> {
    fn move_edge(&mut self, from: Block, old: Block, new: Block) {
        retarget(self.f, from, old, new);
        let before = self.preds[old].len();
        self.preds[old].retain(|p| *p != from);
        for _ in self.preds[old].len()..before {
            self.preds[new].push(from);
        }
        self.changed = true;
    }
    fn funnel(&mut self, froms: &[Block], to: Block, owner: LoopId) -> Block {
        let n = self.f.add_block();
        self.preds.push(vec![]);
        self.loops.of.push(owner);
        let args = self.pass_through(froms, to).unwrap_or_else(|| {
            let tys: Vec<Type> = self.f.blocks[to].params.iter().map(|p| self.f.ty(*p)).collect();
            let ps: Vec<Value> = tys.into_iter().map(|t| self.f.add_param(n, t)).collect();
            self.f.vals.extend(ps)
        });
        self.f.blocks[n].term = Term::Jump(Target { block: to, args });
        self.f.blocks[n].term_span = self.f.blocks[to].term_span;
        self.f.blocks[n].cold = self.f.blocks[to].cold || froms.iter().all(|b| self.f.blocks[*b].cold);
        for &p in froms {
            self.move_edge(p, to, n);
        }
        self.preds[to].push(n);
        n
    }
    fn pass_through(&mut self, froms: &[Block], to: Block) -> Option<List<Value>> {
        let &[from] = froms else { return None };
        if !matches!(self.f.blocks[from].term, Term::Jump(_) | Term::Br { .. } | Term::Switch { .. }) {
            return None;
        }
        let mut found = vec![];
        self.f.successors(from, |t| if t.block == to { found.push(t.args) });
        let &[args] = &found[..] else { return None };
        for_targets(self.f, from, |t, _| {
            if t.block == to {
                t.args = List::EMPTY;
            }
        });
        Some(args)
    }
    fn entries_and_latches(&mut self) {
        for id in self.loops.loops.ids() {
            let l = self.loops.loops[id].clone();
            let h = l.header;
            let (mut inside, mut outside): (Vec<Block>, Vec<Block>) = self.preds[h].iter().copied().partition(|p| self.loops.contains(id, *p));
            let pre = if outside.len() == 1 && matches!(self.f.blocks[outside[0]].term, Term::Jump(_)) {
                outside[0]
            } else {
                outside.sort();
                outside.dedup();
                self.funnel(&outside, h, l.parent)
            };
            let latch = if inside.len() == 1
                && match self.f.blocks[inside[0]].term {
                    Term::Jump(_) => true,
                    Term::Br { then, els, .. } => {
                        self.loops.of[inside[0]] == id
                            && [then, els].iter().any(|t| !self.loops.contains(id, t.block))
                            && !(inside[0] != h && self.counted(id, h) && !self.counted(id, inside[0]))
                    }
                    _ => false,
                } {
                inside[0]
            } else {
                inside.sort();
                inside.dedup();
                self.funnel(&inside, h, id)
            };
            self.ends.push((pre, latch));
        }
    }
    fn counted(&self, id: LoopId, b: Block) -> bool {
        let Term::Br { cond, then, els, .. } = self.f.blocks[b].term else { return false };
        if [then, els].iter().all(|t| self.loops.contains(id, t.block)) {
            return false;
        }
        let Some(Inst::Cmp(_, x, y)) = self.f.def_inst(cond) else { return false };
        let h = self.loops.loops[id].header;
        let home = |v: Value| match self.f.values[v].def {
            Def::Param(b, _) => self.loops.contains(id, b).then_some(b),
            Def::Inst(i, _) => self.loops.loops[id].blocks.iter().copied().find(|b| self.f.blocks[*b].insts.contains(&i)),
        };
        let steps = |v: Value| match self.f.def_inst(v) {
            Some(Inst::Bin(BinOp::Add | BinOp::Sub, p, d) | Inst::Ck(_, p, d)) => home(p) == Some(h) && matches!(self.f.values[p].def, Def::Param(..)) && self.f.as_iconst(d).is_some(),
            None => home(v) == Some(h),
            _ => false,
        };
        let fixed = |v: Value| self.f.as_iconst(v).is_some() || home(v).is_none();
        steps(x) && fixed(y) || steps(y) && fixed(x)
    }
    fn rotate(&mut self) {
        let mut home: FxHashMap<Value, u32> = FxHashMap::default();
        let mut fixes: Vec<(Block, Block, Vec<(Value, Value)>)> = vec![];
        for id in self.loops.loops.ids() {
            let h = self.loops.loops[id].header;
            let (pre, latch) = self.ends[id.0 as usize];
            let Term::Br { then, els, .. } = self.f.blocks[h].term else { continue };
            let (body, out) = match (self.loops.contains(id, then.block), self.loops.contains(id, els.block)) {
                (true, false) => (then.block, els.block),
                (false, true) => (els.block, then.block),
                _ => continue,
            };
            if body == h || out == h || !matches!(self.f.blocks[latch].term, Term::Jump(_)) {
                continue;
            }
            let Term::Jump(entry) = self.f.blocks[pre].term else { continue };
            let live = self.f.blocks[h].insts.iter().filter(|i| self.f.insts[**i].op != Inst::Nop);
            if live.clone().count() > ROTATE_LIMIT || live.clone().any(|i| matches!(self.f.insts[*i].op, Inst::Call(..) | Inst::SwitchStack { .. } | Inst::Syscall(_))) {
                continue;
            }
            if self.preds[body].len() != 1 {
                self.funnel(&[h], body, id);
            }
            let mut cl = Cloner::default();
            for k in 0..self.f.blocks[h].params.len() {
                cl.vals.set(self.f.blocks[h].params[k], self.f.vals[entry.args][k]);
            }
            for k in 0..self.f.blocks[h].insts.len() {
                let i = self.f.blocks[h].insts[k];
                if self.f.insts[i].op != Inst::Nop {
                    let n = cl.inst(self.f, i);
                    self.f.blocks[pre].insts.push(n);
                }
            }
            let mut t = cl.term(self.f, self.f.blocks[h].term);
            if let Term::Br { cond, then, els, .. } = t
                && let Some(c) = const_cond(self.f, cond)
            {
                t = Term::Jump(if c { then } else { els });
            }
            self.f.blocks[pre].term = t;
            self.f.blocks[pre].term_span = self.f.blocks[h].term_span;
            self.preds[h].retain(|p| *p != pre);
            let mut succ = vec![];
            self.f.successors(pre, |t| succ.push(t.block));
            for s in succ {
                self.preds[s].push(pre);
            }
            let mut pairs: Vec<(Value, Value)> = vec![];
            for &p in &self.f.blocks[h].params {
                pairs.push((p, cl.vals.get(p)));
            }
            for &i in &self.f.blocks[h].insts {
                for r in self.f.insts[i].results() {
                    if cl.vals.get(r) != r {
                        pairs.push((r, cl.vals.get(r)));
                    }
                }
            }
            for &(v, _) in &pairs {
                home.insert(v, fixes.len() as u32);
            }
            fixes.push((h, pre, pairs));
            self.changed = true;
        }
        if fixes.is_empty() {
            return;
        }
        let cfg = Cfg::compute(self.f);
        let mut uses: FxHashMap<Value, Vec<(Block, Site)>> = FxHashMap::default();
        for &b in &cfg.rpo {
            let mut note = |v: Value, s: Site| {
                if let Some(&x) = home.get(&v)
                    && fixes[x as usize].0 != b
                {
                    uses.entry(v).or_default().push((b, s));
                }
            };
            for &i in &self.f.blocks[b].insts {
                self.f.operands(&self.f.insts[i].op, |v| note(v, Site::Inst(i)));
            }
            self.f.term_operands(&self.f.blocks[b].term, |v| note(v, Site::Term(b)));
        }
        let mut queue: Vec<(Value, u32, Value)> = vec![];
        for (k, (_, _, pairs)) in fixes.iter().enumerate().rev() {
            for &(v, x) in pairs {
                queue.push((v, k as u32, x));
            }
        }
        for (v, k, x) in queue {
            let Some(us) = uses.remove(&v) else { continue };
            let (h, pre, _) = fixes[k as usize];
            let mut fix = SsaFix::new(&cfg.preds, self.f.ty(v));
            fix.define(h, v);
            fix.define(pre, x);
            for &(b, s) in &us {
                fix.read_start(b, s);
            }
            let (reads, pushed) = fix.finish_tracked(self.f);
            let mut follow = |b: Block, s: Site, r: Value| {
                if r != v
                    && let Some(&x) = home.get(&r)
                    && fixes[x as usize].0 != b
                {
                    uses.entry(r).or_default().push((b, s));
                }
            };
            for ((s, r), (b, _)) in reads.into_iter().zip(us) {
                follow(b, s, r);
                set_operand(self.f, s, v, r);
            }
            for (p, r) in pushed {
                follow(p, Site::Term(p), r);
            }
        }
    }
    fn exits(&mut self) {
        for id in self.loops.loops.ids().rev() {
            let blocks = self.loops.loops[id].blocks.clone();
            let mut targets: Vec<Block> = vec![];
            for b in blocks {
                self.f.successors(b, |t| {
                    if !self.loops.contains(id, t.block) && !targets.contains(&t.block) {
                        targets.push(t.block);
                    }
                });
            }
            for e in targets {
                let (mut inn, out): (Vec<Block>, Vec<Block>) = self.preds[e].iter().copied().partition(|p| self.loops.contains(id, *p));
                if !out.is_empty() {
                    inn.sort();
                    inn.dedup();
                    let owner = self.loops.of[e];
                    self.funnel(&inn, e, owner);
                }
            }
        }
    }
    fn close(&mut self, cfg: &Cfg) -> bool {
        let loops = &self.loops;
        let mut block_of: IndexVec<Value, Block> = IndexVec::from_elem(Block::NONE, self.f.values.len());
        for &b in &cfg.rpo {
            if loops.of[b].is_none() {
                continue;
            }
            for &p in &self.f.blocks[b].params {
                block_of[p] = b;
            }
            for &i in &self.f.blocks[b].insts {
                for r in self.f.insts[i].results() {
                    block_of[r] = b;
                }
            }
        }
        let mut order: Vec<Value> = vec![];
        let mut seen = BitSet::new(self.f.values.len());
        for &b in &cfg.rpo {
            let mut note = |v: Value| {
                let d = block_of[v];
                if d.is_some() && !loops.contains(loops.of[d], b) && seen.insert(v.0 as usize) {
                    order.push(v);
                }
            };
            for &i in &self.f.blocks[b].insts {
                self.f.operands(&self.f.insts[i].op, &mut note);
            }
            self.f.term_operands(&self.f.blocks[b].term, &mut note);
        }
        if order.is_empty() {
            return false;
        }
        let mut uses: FxHashMap<Value, Vec<(Block, Site)>> = FxHashMap::default();
        for &b in &cfg.rpo {
            for &i in &self.f.blocks[b].insts {
                self.f.operands(&self.f.insts[i].op, |v| {
                    if seen.contains(v.0 as usize) {
                        uses.entry(v).or_default().push((b, Site::Inst(i)));
                    }
                });
            }
            self.f.term_operands(&self.f.blocks[b].term, |v| {
                if seen.contains(v.0 as usize) {
                    uses.entry(v).or_default().push((b, Site::Term(b)));
                }
            });
        }
        let mut exits: FxHashMap<LoopId, Vec<Block>> = FxHashMap::default();
        for v in order {
            let l = loops.of[block_of[v]];
            let ty = self.f.ty(v);
            let outside: Vec<(Block, Site)> = uses[&v].iter().copied().filter(|(b, _)| !loops.contains(l, *b)).collect();
            let es = exits.entry(l).or_insert_with(|| {
                let mut es: Vec<Block> = vec![];
                for &b in &loops.loops[l].blocks {
                    self.f.successors(b, |t| {
                        if !loops.contains(l, t.block) && !es.contains(&t.block) {
                            es.push(t.block);
                        }
                    });
                }
                es
            });
            let mut walk: Vec<Block> = outside.iter().map(|u| u.0).collect();
            let mut reached = BitSet::new(self.f.blocks.len());
            let mut fix = SsaFix::new(&cfg.preds, ty);
            while let Some(b) = walk.pop() {
                if !reached.insert(b.0 as usize) {
                    continue;
                }
                if es.contains(&b) {
                    let p = self.f.add_param(b, ty);
                    push_exit_args(self.f, &cfg.preds, b, v);
                    fix.define_start(b, p);
                } else {
                    walk.extend_from_slice(&cfg.preds[b]);
                }
            }
            for &(b, s) in &outside {
                fix.read_start(b, s);
            }
            for (s, r) in fix.finish(self.f) {
                set_operand(self.f, s, v, r);
            }
        }
        true
    }
}

fn push_exit_args(f: &mut Function, preds: &Edges, e: Block, v: Value) {
    for (k, &p) in preds[e].iter().enumerate() {
        if !preds[e][..k].contains(&p) {
            push_args(f, p, e, &[v]);
        }
    }
}
