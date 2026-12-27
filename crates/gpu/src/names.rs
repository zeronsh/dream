use crate::shader::{How, Shader, writes};
use dream_base::{BitSet, FxHashMap};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{Block, InstId, Term, Value};

const MOST: usize = 1500;

struct Lives<'a> {
    s: &'a Shader<'a>,
    own: Vec<Value>,
    at: FxHashMap<Value, usize>,
}

impl Lives<'_> {
    fn read_by(&self, v: Value, into: &mut BitSet) {
        let s = self.s;
        if let Some(k) = self.at.get(&v) {
            into.insert(*k);
            return;
        }
        if let Some(at) = s.at[v] {
            at.terms().for_each(|t| self.read_by(t.0, into));
            return;
        }
        if s.how[v] == How::Inline
            && let Some(op) = s.f.def_inst(v)
        {
            s.f.operands(&op, |x| self.read_by(x, into));
        }
    }
    fn read_at(&self, b: Block) -> Vec<BitSet> {
        let insts = &self.s.f.blocks[b].insts;
        let place: FxHashMap<InstId, usize> = insts.iter().enumerate().map(|(k, i)| (*i, k)).collect();
        let mut all: Vec<BitSet> = insts.iter().map(|_| BitSet::new(self.own.len())).collect();
        for (k, i) in insts.iter().enumerate() {
            let mut own = BitSet::new(self.own.len());
            self.s.f.operands(&self.s.f.insts[*i].op, |v| self.read_by(v, &mut own));
            if let Some((_, whole, false)) = self.s.whole_at(*i) {
                all[place[&whole.shown_at]].union_with(&own);
            }
            all[k].union_with(&own);
        }
        all
    }
    fn read_behind(&self, b: Block) -> BitSet {
        let mut all = BitSet::new(self.own.len());
        match self.s.f.blocks[b].term {
            Term::Jump(_) => self.s.moves(b).into_iter().for_each(|m| self.read_by(m.1, &mut all)),
            t => self.s.f.term_operands(&t, |v| self.read_by(v, &mut all)),
        }
        all
    }
    fn made(&self, i: InstId) -> impl Iterator<Item = usize> + '_ {
        self.s.f.insts[i].results().filter_map(|v| self.at.get(&v).copied())
    }
    fn params(&self, b: Block) -> impl Iterator<Item = usize> + '_ {
        self.s.f.blocks[b].params.iter().filter_map(|v| self.at.get(v).copied())
    }
}

fn clashes(l: &Lives, cfg: &Cfg) -> Vec<BitSet> {
    let (f, n) = (l.s.f, l.own.len());
    let reads: FxHashMap<Block, (Vec<BitSet>, BitSet)> = cfg.rpo.iter().map(|b| (*b, (l.read_at(*b), l.read_behind(*b)))).collect();
    let mut first: FxHashMap<Block, BitSet> = cfg.rpo.iter().map(|b| (*b, BitSet::new(n))).collect();
    let behind = |b: Block, first: &FxHashMap<Block, BitSet>| {
        let mut live = BitSet::new(n);
        f.successors(b, |t| {
            let mut own = first[&t.block].clone();
            l.params(t.block).for_each(|p| own.remove(p));
            live.union_with(&own);
        });
        live
    };
    let mut again = true;
    while again {
        again = false;
        for &b in cfg.rpo.iter().rev() {
            let mut live = behind(b, &first);
            live.union_with(&reads[&b].1);
            for (k, i) in f.blocks[b].insts.iter().enumerate().rev() {
                l.made(*i).for_each(|r| live.remove(r));
                live.union_with(&reads[&b].0[k]);
            }
            again |= first.get_mut(&b).unwrap().union_with(&live);
        }
    }
    let mut all: Vec<BitSet> = (0..n).map(|_| BitSet::new(n)).collect();
    let mut clash = |a: usize, live: &BitSet| {
        for b in live.iter().filter(|b| *b != a) {
            all[a].insert(b);
            all[b].insert(a);
        }
    };
    for &b in &cfg.rpo {
        let mut live = behind(b, &first);
        f.successors(b, |t| {
            let mut set = live.clone();
            l.params(t.block).for_each(|p| _ = set.insert(p));
            l.params(t.block).for_each(|p| clash(p, &set));
        });
        live.union_with(&reads[&b].1);
        for (k, i) in f.blocks[b].insts.iter().enumerate().rev() {
            let node = f.insts[*i];
            let made: Vec<usize> = l.made(*i).collect();
            if node.count > 1 || writes(&node.op) {
                let mut set = reads[&b].0[k].clone();
                made.iter().for_each(|r| _ = set.insert(*r));
                made.iter().for_each(|r| clash(*r, &set));
            }
            made.iter().for_each(|r| clash(*r, &live));
            made.iter().for_each(|r| live.remove(*r));
            live.union_with(&reads[&b].0[k]);
        }
    }
    all
}

pub fn shared(s: &Shader, may_share: &dyn Fn(Value) -> bool) -> FxHashMap<Value, Value> {
    let f = s.f;
    let own: Vec<Value> = f.values.ids().filter(|v| !matches!(s.how[*v], How::Unused | How::Inline | How::Input) && may_share(*v)).collect();
    if own.len() < 2 || own.len() > MOST {
        return Default::default();
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut moves: Vec<(u32, Value, Value)> = cfg.rpo.iter().flat_map(|b| s.moves(*b).into_iter().map(|(p, a)| (loops.depth(*b), p, a)).collect::<Vec<_>>()).collect();
    moves.sort_by_key(|m| std::cmp::Reverse(m.0));
    let at = own.iter().enumerate().map(|(k, v)| (*v, k)).collect();
    let l = Lives { s, own, at };
    moves.retain(|(_, p, a)| l.at.contains_key(p) && l.at.contains_key(a));
    if moves.is_empty() {
        return Default::default();
    }
    let mut clash = clashes(&l, &cfg);
    let mut home: Vec<usize> = (0..l.own.len()).collect();
    fn root(home: &mut [usize], mut k: usize) -> usize {
        while home[k] != k {
            home[k] = home[home[k]];
            k = home[k];
        }
        k
    }
    let mut together: Vec<Vec<usize>> = (0..l.own.len()).map(|k| vec![k]).collect();
    for (_, p, a) in moves {
        let (x, y) = (root(&mut home, l.at[&p]), root(&mut home, l.at[&a]));
        if x == y || together[y].iter().any(|k| clash[x].contains(*k)) {
            continue;
        }
        let (kept, gone) = (x.min(y), x.max(y));
        home[gone] = kept;
        let more = std::mem::take(&mut together[gone]);
        together[kept].extend(more);
        let more = clash[gone].clone();
        clash[kept].union_with(&more);
    }
    (0..l.own.len()).filter_map(|k| Some(root(&mut home, k)).filter(|r| *r != k).map(|r| (l.own[k], l.own[r]))).collect()
}

pub fn reads_any(s: &Shader, names: &[u32], v: Value, name: u32) -> bool {
    if !matches!(s.how[v], How::Unused | How::Inline) {
        return names[v.0 as usize] == name;
    }
    let Some(op) = s.f.def_inst(v).filter(|_| s.how[v] == How::Inline) else { return false };
    if let Some(at) = s.at[v] {
        return at.terms().any(|t| reads_any(s, names, t.0, name));
    }
    let mut found = false;
    s.f.operands(&op, |x| found |= reads_any(s, names, x, name));
    found
}
