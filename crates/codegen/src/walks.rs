use dream_base::{FxHashMap, IndexVec, Span};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::*;

const MOST_WALKS: usize = 8;
const MOST_BESIDE_COUNTERS: usize = 3;
const DEEPEST: u32 = 6;
const MOST_BITS_A_STEP: u32 = 10;

pub struct Reach {
    pub scales: bool,
    pub folds: bool,
    pub farthest: i64,
}

pub fn walked(f: &Function, reach: Reach) -> Option<Function> {
    if !f.insts.iter().any(|i| matches!(i.op, Inst::Addr { index, .. } if index.is_some())) {
        return None;
    }
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    if loops.loops.is_empty() || cfg.has_loops_with_several_entries() {
        return None;
    }
    let mut w = Walks { f: f.clone(), cfg, loops, reach, home: IndexVec::from_elem(Block::NONE, f.insts.len()), uses: IndexVec::from_elem(0, f.values.len()), moved: FxHashMap::default(), last: (Block::NONE, 0) };
    w.look();
    let ids: Vec<LoopId> = w.loops.loops.ids().collect();
    let changed = ids.into_iter().rev().fold(false, |any, l| w.walk(l) | w.anchor(l) | any);
    changed.then(|| {
        w.f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| w.f.insts[*i].op != Inst::Nop));
        w.f
    })
}

struct Walks {
    f: Function,
    cfg: Cfg,
    loops: Loops,
    reach: Reach,
    home: IndexVec<InstId, Block>,
    uses: IndexVec<Value, u32>,
    moved: FxHashMap<(Value, Value), Value>,
    last: (Block, usize),
}

#[derive(Clone, Debug, Default, PartialEq)]
struct Form {
    counter: Option<Value>,
    by: i64,
    factor: Option<Value>,
    terms: Vec<(Value, i64)>,
    more: i64,
    steps: u32,
}
struct Place {
    inst: InstId,
    base: Value,
    form: Form,
    often: f32,
}
struct Walk {
    base: Value,
    form: Form,
    places: Vec<usize>,
    saved: f32,
    pointer: Value,
    begins: Value,
}
struct Counter {
    value: Value,
    step: Option<i64>,
}
struct Exit {
    block: Block,
    cmp: InstId,
    next: Value,
    end: Value,
    out: Block,
    stays_when: bool,
}

impl Walks {
    fn look(&mut self) {
        for &b in &self.cfg.rpo {
            for k in 0..self.f.blocks[b].insts.len() {
                let i = self.f.blocks[b].insts[k];
                self.home[i] = b;
                self.f.operands(&self.f.insts[i].op, |v| self.uses[v] += 1);
            }
            self.f.term_operands(&self.f.blocks[b].term, |v| self.uses[v] += 1);
        }
    }
    fn lives(&self, v: Value) -> Block {
        match self.f.values[v].def {
            Def::Param(b, _) => b,
            Def::Inst(i, _) => self.home[i],
        }
    }
    fn outside(&self, l: LoopId, v: Value) -> bool {
        let b = self.lives(v);
        b.is_some() && !self.loops.contains(l, b)
    }
    fn before(&self, l: LoopId) -> Block {
        self.cfg.idom[self.loops.loops[l].header]
    }

    fn put(&mut self, b: Block, at: usize, op: Inst) -> Value {
        let ty = self.f.result_types(&op).unwrap().as_slice()[0];
        let i = self.f.make_inst(op, &[ty], Span::NONE);
        self.home.push(b);
        self.uses.push(0);
        self.f.operands(&op, |v| self.uses[v] += 1);
        self.f.blocks[b].insts.insert(at, i);
        self.f.insts[i].first
    }
    fn append(&mut self, b: Block, op: Inst) -> Value {
        let end = self.f.blocks[b].insts.len();
        self.put(b, end, op)
    }
    fn hoisted(&mut self, from: Block, op: Inst) -> Value {
        let mut b = from;
        loop {
            let l = self.loops.of[b];
            let mut free = l.is_some();
            self.f.operands(&op, |v| free = free && self.outside(l, v));
            if !free {
                break;
            }
            let before = self.before(l);
            if self.loops.of[before] != self.loops.loops[l].parent {
                break;
            }
            b = before;
        }
        self.append(b, op)
    }
    fn released(&mut self, v: Value) {
        self.uses[v] -= 1;
        if self.uses[v] > 0 {
            return;
        }
        if let Def::Inst(i, _) = self.f.values[v].def
            && self.f.insts[i].op.is_pure()
            && self.f.insts[i].results().all(|r| self.uses[r] == 0)
        {
            let op = std::mem::replace(&mut self.f.insts[i].op, Inst::Nop);
            let mut held = vec![];
            self.f.operands(&op, |v| held.push(v));
            held.into_iter().for_each(|v| self.released(v));
        }
    }
    fn change(&mut self, i: InstId, op: Inst) {
        let old = std::mem::replace(&mut self.f.insts[i].op, op);
        self.f.operands(&op, |v| self.uses[v] += 1);
        let mut held = vec![];
        self.f.operands(&old, |v| held.push(v));
        held.into_iter().for_each(|v| self.released(v));
    }

    fn offset(&self, from: Value, mut v: Value) -> Option<i64> {
        let mut sum = 0i64;
        loop {
            if v == from {
                return Some(sum);
            }
            let (x, k) = match self.f.def_inst(v)? {
                Inst::Bin(BinOp::Add, x, k) => (x, self.f.as_iconst(k)?),
                Inst::Bin(BinOp::Sub, x, k) => (x, self.f.as_iconst(k)?.wrapping_neg()),
                _ => return None,
            };
            sum = sum.wrapping_add(k);
            v = x;
        }
    }
    fn entries(&self, from: Block, to: Block, at: usize) -> Vec<Value> {
        let mut found = vec![];
        self.f.successors(from, |t| {
            if t.block == to {
                found.push(self.f.vals[t.args][at]);
            }
        });
        found
    }
    fn at(&self, h: Block, v: Value) -> usize {
        self.f.blocks[h].params.iter().position(|p| *p == v).unwrap()
    }
    fn counters(&self, l: LoopId) -> Vec<Counter> {
        let own = &self.loops.loops[l];
        let params = self.f.blocks[own.header].params.iter().enumerate().filter(|p| self.f.ty(*p.1) == Type::I64);
        params
            .filter_map(|(at, &value)| {
                let mut steps = own.latches.iter().flat_map(|b| self.entries(*b, own.header, at)).map(|a| self.offset(value, a));
                let first = steps.next()??;
                let mut all = (first, first != 0);
                for s in steps {
                    let s = s?;
                    all = (if s == all.0 { s } else { 0 }, all.1 || s != 0);
                }
                all.1.then_some(Counter { value, step: Some(all.0).filter(|s| *s != 0) })
            })
            .collect()
    }

    fn linear(&self, l: LoopId, counters: &[Counter], v: Value, by: i64, deep: u32, form: &mut Form) -> Option<()> {
        if let Some(k) = self.f.as_iconst(v) {
            form.more = form.more.wrapping_add(k.wrapping_mul(by));
            return Some(());
        }
        if self.outside(l, v) {
            match form.terms.iter_mut().find(|t| t.0 == v) {
                Some(t) => t.1 = t.1.wrapping_add(by),
                None => form.terms.push((v, by)),
            }
            return Some(());
        }
        if counters.iter().any(|c| c.value == v) {
            if form.factor.is_some() || form.counter.is_some_and(|c| c != v) {
                return None;
            }
            form.counter = Some(v);
            form.by = form.by.wrapping_add(by);
            return Some(());
        }
        if deep == DEEPEST {
            return None;
        }
        form.steps += 1;
        match self.f.def_inst(v)? {
            Inst::Bin(BinOp::Add, x, y) => {
                self.linear(l, counters, x, by, deep + 1, form)?;
                self.linear(l, counters, y, by, deep + 1, form)
            }
            Inst::Bin(BinOp::Sub, x, y) => {
                self.linear(l, counters, x, by, deep + 1, form)?;
                self.linear(l, counters, y, by.wrapping_neg(), deep + 1, form)
            }
            Inst::Bin(BinOp::Shl, x, k) => {
                let k = self.f.as_iconst(k).filter(|k| (0..32).contains(k))?;
                self.linear(l, counters, x, by.wrapping_shl(k as u32), deep + 1, form)
            }
            Inst::Bin(BinOp::Mul, x, y) => {
                if let Some(k) = self.f.as_iconst(y).or(self.f.as_iconst(x)) {
                    return self.linear(l, counters, if self.f.as_iconst(y).is_some() { x } else { y }, by.wrapping_mul(k), deep + 1, form);
                }
                let (x, y) = if self.outside(l, y) { (x, y) } else { (y, x) };
                if !self.outside(l, y) || form.counter.is_some() {
                    return None;
                }
                let (c, k) = counters.iter().find_map(|c| Some((c.value, self.offset(c.value, x)?)))?;
                (form.counter, form.by, form.factor) = (Some(c), by, Some(y));
                if k != 0 {
                    form.terms.push((y, by.wrapping_mul(k)));
                }
                Some(())
            }
            _ => None,
        }
    }
    fn place(&self, l: LoopId, counters: &[Counter], inst: InstId, often: f32) -> Option<Place> {
        let mut form = Form::default();
        let mut at = self.f.insts[inst].first;
        let mut deep = 0;
        while !self.outside(l, at) {
            let Inst::Addr { base, index, scale, disp } = self.f.def_inst(at)? else { return None };
            form.more = form.more.wrapping_add(disp as i64);
            if index.is_some() {
                self.linear(l, counters, index, scale as i64, 0, &mut form)?;
            }
            at = base;
            deep += 1;
            if deep > DEEPEST {
                return None;
            }
        }
        if form.counter.is_none() || form.by == 0 || form.terms.len() > 4 {
            return None;
        }
        form.terms.retain(|t| t.1 != 0);
        form.terms.sort_unstable_by_key(|t| (t.1, t.0.0));
        Some(Place { inst, base: at, form, often })
    }
    fn cost(&self, inst: InstId) -> f32 {
        match self.f.insts[inst].op {
            Inst::Addr { index, .. } if index.is_none() => 0.0,
            Inst::Addr { scale: 1 | 2 | 4 | 8, .. } if self.reach.folds => 0.0,
            Inst::Addr { scale, .. } if self.reach.folds && matches!(scale, 3 | 5 | 9) => 1.0,
            Inst::Addr { .. } if self.reach.folds => 2.0,
            Inst::Addr { scale: 1, .. } => 1.0,
            Inst::Addr { scale: 2 | 4 | 8, .. } if self.reach.scales => 1.0,
            Inst::Addr { scale, .. } if scale.is_power_of_two() => 2.0,
            _ => 3.0,
        }
    }
    fn ways_out(&self, l: LoopId) -> usize {
        let leaves = |b: &Block| {
            let mut found = false;
            self.f.successors(*b, |t| found |= !self.loops.contains(l, t.block) && !self.f.blocks[t.block].cold);
            found && !self.f.blocks[*b].cold
        };
        self.loops.loops[l].blocks.iter().filter(|b| leaves(b)).count()
    }

    fn walk(&mut self, l: LoopId) -> bool {
        let own = self.loops.loops[l].clone();
        let h = own.header;
        let entering: Vec<Block> = self.cfg.preds[h].iter().copied().filter(|b| !self.loops.contains(l, *b)).collect();
        if h == Function::ENTRY || self.f.blocks[h].cold || self.begins_by_a_call(l) || entering.is_empty() {
            return false;
        }
        let counters = self.counters(l);
        if counters.is_empty() {
            return false;
        }
        let places = self.places(l, &counters);
        let mut walks = self.gathered(&places);
        let mut dying: Vec<usize> = vec![];
        let mut exits: Vec<Vec<Exit>> = vec![];
        for (k, c) in counters.iter().enumerate() {
            let own: Vec<usize> = (0..walks.len()).filter(|w| walks[*w].form.counter == Some(c.value)).collect();
            if !own.is_empty()
                && let Some(found) = self.dies(l, c, &places, &walks, &entering)
            {
                dying.push(k);
                exits.push(found);
            }
        }
        let gain = |w: &Walk| w.saved - 1.0;
        let mut worth = dying.len() as f32 + walks.iter().map(gain).sum::<f32>();
        let is_kept = |c: Option<Value>| dying.iter().any(|k| Some(counters[*k].value) == c);
        let few = !self.reach.folds || walks.len() <= MOST_BESIDE_COUNTERS;
        let least = if self.reach.folds && self.ways_out(l) > 1 { 1.0 } else { 0.0 };
        let pays = |w: &Walk| is_kept(w.form.counter) || few && gain(w) > least;
        if !walks.iter().all(pays) {
            walks.retain(pays);
            worth = dying.len() as f32 + walks.iter().map(gain).sum::<f32>();
        }
        if walks.is_empty() || walks.len() > MOST_WALKS || worth < 0.75 {
            return false;
        }
        self.last = (Block::NONE, 0);
        if let [latch] = own.latches[..] {
            let ends: Vec<InstId> = exits.iter().flatten().filter(|e| e.block == latch).map(|e| e.cmp).collect();
            let insts = &mut self.f.blocks[latch].insts;
            insts.retain(|i| !ends.contains(i));
            insts.extend(&ends);
            self.last = (latch, ends.len());
        }
        self.start(l, &entering, &mut walks);
        for w in &walks {
            for p in w.places.iter().map(|p| &places[*p]) {
                self.change(p.inst, Inst::Addr { base: w.pointer, index: Value::NONE, scale: 1, disp: (p.form.more - w.form.more) as i32 });
            }
        }
        for (k, exits) in dying.into_iter().zip(exits) {
            self.end(l, &counters[k], &walks, exits, entering[0]);
        }
        let dead: Vec<usize> = (0..self.f.blocks[h].params.len()).filter(|k| self.uses[self.f.blocks[h].params[*k]] == 0).collect();
        for k in dead.into_iter().rev() {
            for b in self.cfg.preds[h].to_vec() {
                self.entries(b, h, k).into_iter().for_each(|v| self.released(v));
            }
            self.forget(h, k);
        }
        true
    }
    fn begins_by_a_call(&self, l: LoopId) -> bool {
        self.cfg.preds[self.loops.loops[l].header].iter().any(|b| matches!(self.f.blocks[*b].term, Term::Invoke { .. }))
    }
    fn way_in(&self, l: LoopId) -> Option<Block> {
        let own = &self.loops.loops[l];
        let mut entering = self.cfg.preds[own.header].iter().filter(|b| !self.loops.contains(l, **b));
        let from = match (entering.next(), entering.next()) {
            (Some(b), None) => *b,
            _ => self.before(l),
        };
        let is_plain = own.header != Function::ENTRY && !self.f.blocks[own.header].cold && !self.begins_by_a_call(l) && self.loops.of[from] == own.parent;
        (is_plain && !matches!(self.f.blocks[from].term, Term::Invoke { .. })).then_some(from)
    }
    fn anchor(&mut self, l: LoopId) -> bool {
        if !self.reach.folds {
            return false;
        }
        let Some(from) = self.way_in(l) else { return false };
        let counters = self.counters(l);
        let fits = |p: &Place| matches!(p.form.by, 1 | 2 | 4 | 8) && p.form.factor.is_none() && !p.form.terms.is_empty() && p.form.steps > 0;
        let places: Vec<Place> = self.places(l, &counters).into_iter().filter(fits).collect();
        let groups = self.gathered(&places);
        if groups.is_empty() || groups.len() > MOST_WALKS {
            return false;
        }
        if self.is_worth_anchors(l, &places, &groups) {
            groups.iter().for_each(|w| self.put_anchor(from, &places, w));
            return true;
        }
        let mut changed = false;
        for w in groups.chunks(1) {
            if groups.len() > 1 && self.is_worth_anchors(l, &places, w) {
                self.put_anchor(from, &places, &w[0]);
                changed = true;
            }
        }
        changed
    }
    fn is_worth_anchors(&self, l: LoopId, places: &[Place], groups: &[Walk]) -> bool {
        let mut left: FxHashMap<Value, u32> = FxHashMap::default();
        let mut gone: Vec<Value> = vec![];
        let mut open: Vec<Value> = vec![];
        for k in groups.iter().flat_map(|w| &w.places) {
            self.f.operands(&self.f.insts[places[*k].inst].op, |v| open.push(v));
        }
        while let Some(v) = open.pop() {
            let n = left.entry(v).or_insert(self.uses[v]);
            *n -= 1;
            if *n == 0
                && !self.outside(l, v)
                && let Def::Inst(i, _) = self.f.values[v].def
                && self.f.insts[i].op.is_pure()
                && places.iter().all(|p| p.inst != i)
            {
                gone.push(v);
                self.f.operands(&self.f.insts[i].op, |v| open.push(v));
            }
        }
        let mut within: FxHashMap<Value, u32> = FxHashMap::default();
        for b in &self.loops.loops[l].blocks {
            let mut count = |v: Value| *within.entry(v).or_default() += 1;
            self.f.blocks[*b].insts.iter().for_each(|i| self.f.operands(&self.f.insts[*i].op, &mut count));
            self.f.term_operands(&self.f.blocks[*b].term, &mut count);
        }
        let holds_a_register = |v: Value| !matches!(self.f.def_inst(v), Some(Inst::Iconst(..) | Inst::SlotAddr(..) | Inst::GlobalAddr(..)));
        let freed = left.iter().filter(|(v, n)| self.outside(l, **v) && holds_a_register(**v) && within[v] == self.uses[**v] - **n).count();
        let latches = &self.loops.loops[l].latches;
        let always = gone.iter().filter(|v| matches!(self.f.def_inst(**v), Some(Inst::Bin(..))) && latches.iter().all(|x| self.cfg.dominates(self.lives(**v), *x))).count();
        always > 0 && 2 * always >= groups.len() && groups.len() <= freed
    }
    fn put_anchor(&mut self, from: Block, places: &[Place], w: &Walk) {
        let more = places[w.places[0]].form.more;
        let sum = self.sum_of_terms(w, from);
        let anchor = self.plus_known(from, sum, more);
        for p in w.places.iter().map(|p| &places[*p]) {
            let index = p.form.counter.unwrap();
            self.change(p.inst, Inst::Addr { base: anchor, index, scale: p.form.by as u32, disp: (p.form.more - more) as i32 });
        }
    }
    fn places(&self, l: LoopId, counters: &[Counter]) -> Vec<Place> {
        let own = &self.loops.loops[l];
        let mut places: Vec<Place> = vec![];
        for &b in own.blocks.iter().filter(|b| self.loops.of[**b] == l) {
            let often = match own.latches.iter().all(|x| self.cfg.dominates(b, *x)) {
                _ if self.f.blocks[b].cold => 0.05,
                true => 1.0,
                false => 0.5,
            };
            let ops = self.f.blocks[b].insts.iter().filter(|i| matches!(self.f.insts[**i].op, Inst::Addr { .. }) && self.uses[self.f.insts[**i].first] > 0);
            places.extend(ops.filter_map(|i| self.place(l, counters, *i, often)));
        }
        places
    }
    fn gathered(&self, places: &[Place]) -> Vec<Walk> {
        let mut walks: Vec<Walk> = vec![];
        let mut order: Vec<usize> = (0..places.len()).collect();
        order.sort_by_key(|p| places[*p].form.more);
        let farthest = self.reach.farthest;
        for k in order {
            let p = &places[k];
            let steps = if self.reach.folds { 0 } else { p.form.steps };
            let saved = p.often * (self.cost(p.inst) + steps as f32);
            let same = |w: &&mut Walk| w.base == p.base && w.form.by == p.form.by && w.form.counter == p.form.counter && w.form.factor == p.form.factor && w.form.terms == p.form.terms && (0..=farthest / 2).contains(&p.form.more.wrapping_sub(w.form.more));
            match walks.iter_mut().find(same) {
                Some(w) => {
                    w.places.push(k);
                    w.saved += saved;
                }
                None => {
                    let more = if (0..=farthest / 2).contains(&p.form.more) { 0 } else { p.form.more };
                    walks.push(Walk { base: p.base, form: Form { more, ..p.form.clone() }, places: vec![k], saved, pointer: Value::NONE, begins: Value::NONE });
                }
            }
        }
        walks
    }

    fn dies(&self, l: LoopId, c: &Counter, places: &[Place], walks: &[Walk], entering: &[Block]) -> Option<Vec<Exit>> {
        let own = &self.loops.loops[l];
        let step = c.step?;
        let &[from] = entering else { return None };
        let at = self.at(own.header, c.value);
        if self.measure(walks, c).is_none() || self.entries(from, own.header, at).len() != 1 {
            return None;
        }
        let mut left: FxHashMap<Value, u32> = FxHashMap::default();
        for p in places {
            self.f.operands(&self.f.insts[p.inst].op, |v| self.given_up(v, places, &mut left));
        }
        let remains = |v: Value| left.get(&v).copied().unwrap_or(self.uses[v]);
        let mut members = vec![(c.value, 0)];
        let mut allowed: FxHashMap<Value, u32> = FxHashMap::default();
        let mut exits: Vec<Exit> = vec![];
        for &b in &own.blocks {
            for &i in &self.f.blocks[b].insts {
                let node = &self.f.insts[i];
                match node.op {
                    Inst::Bin(BinOp::Add | BinOp::Sub, x, _) if self.f.ty(x) == Type::I64 && remains(node.first) > 0 => {
                        if let Some(k) = self.offset(c.value, node.first) {
                            members.push((node.first, k));
                            *allowed.entry(x).or_default() += 1;
                        }
                    }
                    Inst::Cmp(_, x, y) if self.f.ty(x) == Type::I64 => {
                        if let Some(e) = self.exit(l, c, b, i, x, y, step, from) {
                            *allowed.entry(e.next).or_default() += 1;
                            exits.push(e);
                        }
                    }
                    _ => {}
                }
            }
        }
        for b in &own.latches {
            for v in self.entries(*b, own.header, at) {
                *allowed.entry(v).or_default() += 1;
            }
        }
        for (v, _) in members {
            let (has, may) = (remains(v), allowed.get(&v).copied().unwrap_or(0));
            if has == may {
                continue;
            }
            let [e] = &exits[..] else { return None };
            if e.next != v || has < may || self.uses_behind(l, e) != has - may {
                return None;
            }
        }
        Some(exits)
    }
    fn given_up(&self, v: Value, places: &[Place], left: &mut FxHashMap<Value, u32>) {
        let n = left.entry(v).or_insert(self.uses[v]);
        *n -= 1;
        if *n == 0
            && let Def::Inst(i, _) = self.f.values[v].def
            && self.f.insts[i].op.is_pure()
            && places.iter().all(|p| p.inst != i)
        {
            self.f.operands(&self.f.insts[i].op, |v| self.given_up(v, places, left));
        }
    }
    fn is_behind(&self, l: LoopId, e: &Exit, b: Block) -> bool {
        !self.loops.contains(l, b) && self.cfg.preds[e.out].len() == 1 && self.cfg.reachable(b) && self.cfg.dominates(e.out, b)
    }
    fn uses_behind(&self, l: LoopId, e: &Exit) -> u32 {
        let mut n = 0;
        let mut count = |v: Value| n += (v == e.next) as u32;
        self.f.successors(e.block, |t| {
            if t.block == e.out {
                self.f.vals[t.args].iter().for_each(|v| count(*v));
            }
        });
        for &b in self.cfg.rpo.iter().filter(|b| self.is_behind(l, e, **b)) {
            self.f.blocks[b].insts.iter().for_each(|i| self.f.operands(&self.f.insts[*i].op, &mut count));
            self.f.term_operands(&self.f.blocks[b].term, &mut count);
        }
        n
    }
    fn exit(&self, l: LoopId, c: &Counter, block: Block, cmp: InstId, x: Value, y: Value, step: i64, from: Block) -> Option<Exit> {
        let Inst::Cmp(cc, ..) = self.f.insts[cmp].op else { return None };
        let Term::Br { cond, then, els, .. } = self.f.blocks[block].term else { return None };
        if cond != self.f.insts[cmp].first || self.uses[cond] != 1 || self.loops.of[block] != l {
            return None;
        }
        let (stays_when, out) = match (self.loops.contains(l, then.block), self.loops.contains(l, els.block)) {
            (true, false) => (true, els.block),
            (false, true) => (false, then.block),
            _ => return None,
        };
        let (cc, next, end, at) = match (self.offset(c.value, x), self.offset(c.value, y)) {
            (Some(at), None) => (cc, x, y, at),
            (None, Some(at)) => (cc.swap(), y, x, at),
            _ => return None,
        };
        let cc = if stays_when { cc } else { cc.negate() };
        let every_time = self.loops.loops[l].latches.iter().all(|b| self.cfg.dominates(block, *b));
        let is_exact = cc == Cc::Ne || cc == Cc::Ult && step == 1 && every_time && self.begins_below(l, c, at, end, from);
        (is_exact && self.outside(l, end)).then_some(Exit { block, cmp, next, end, out, stays_when })
    }
    fn begins_below(&self, l: LoopId, c: &Counter, at: i64, end: Value, from: Block) -> bool {
        let h = self.loops.loops[l].header;
        self.entries(from, h, self.at(h, c.value)).into_iter().all(|v| self.is_at_most(v, at, end, from))
    }
    fn measure<'w>(&self, walks: &'w [Walk], c: &Counter) -> Option<&'w Walk> {
        let bits = 64 - c.step?.unsigned_abs().leading_zeros();
        let all = walks.iter().filter(|w| w.form.counter == Some(c.value) && w.form.factor.is_none() && w.form.by.trailing_zeros() + bits <= MOST_BITS_A_STEP);
        all.min_by_key(|w| (w.form.by.trailing_zeros(), w.form.by.unsigned_abs().count_ones()))
    }
    fn is_at_most(&self, begin: Value, at: i64, end: Value, from: Block) -> bool {
        let known = self.f.as_iconst(begin).map(|k| k.wrapping_add(at) as u64);
        if known == Some(0) || begin == end && at == 0 {
            return true;
        }
        if let (Some(k), Some(n)) = (known, self.f.as_iconst(end)) {
            return k <= n as u64;
        }
        if known.is_none() && !(0..=1).contains(&at) {
            return false;
        }
        let tells = |cc: Cc, x: Value, y: Value| match known {
            Some(k) if y == end => match (cc, self.f.as_iconst(x).map(|x| x as u64)) {
                (Cc::Ne, Some(0)) => k <= 1,
                (Cc::Ult, Some(x)) => x.checked_add(1).is_some_and(|x| k <= x),
                (Cc::Ule | Cc::Eq, Some(x)) => k <= x,
                _ => false,
            },
            None if x == begin && y == end => cc == Cc::Ult || at == 0 && matches!(cc, Cc::Ule | Cc::Eq),
            _ => false,
        };
        let mut b = from;
        loop {
            let above = self.cfg.idom[b];
            if above.is_none() || above == b {
                return false;
            }
            if let [p] = self.cfg.preds[b]
                && let Term::Br { cond, then, els, .. } = self.f.blocks[p].term
                && then.block != els.block
                && let Some(Inst::Cmp(cc, x, y)) = self.f.def_inst(cond)
            {
                let cc = if then.block == b { cc } else { cc.negate() };
                if tells(cc, x, y) || tells(cc.swap(), y, x) {
                    return true;
                }
            }
            b = above;
        }
    }

    fn times(&mut self, from: Block, v: Value, by: i64) -> Value {
        if by == 1 {
            return v;
        }
        if let Some(k) = self.f.as_iconst(v) {
            return self.hoisted(from, Inst::Iconst(Type::I64, k.wrapping_mul(by)));
        }
        if by < 0 && by != i64::MIN {
            let v = self.times(from, v, by.wrapping_neg());
            let zero = self.hoisted(from, Inst::Iconst(Type::I64, 0));
            return self.hoisted(from, Inst::Bin(BinOp::Sub, zero, v));
        }
        let (op, k) = if by > 0 && by.count_ones() == 1 { (BinOp::Shl, by.trailing_zeros() as i64) } else { (BinOp::Mul, by) };
        let k = self.hoisted(from, Inst::Iconst(Type::I64, k));
        self.hoisted(from, Inst::Bin(op, v, k))
    }
    fn plus(&mut self, from: Block, p: Value, v: Value, by: i64) -> Value {
        if by > 0 && by <= u32::MAX as i64 {
            return self.hoisted(from, Inst::Addr { base: p, index: v, scale: by as u32, disp: 0 });
        }
        let index = self.times(from, v, by);
        self.hoisted(from, Inst::Addr { base: p, index, scale: 1, disp: 0 })
    }
    fn plus_known(&mut self, from: Block, p: Value, k: i64) -> Value {
        if k == 0 {
            return p;
        }
        if k == k as i32 as i64 {
            return self.hoisted(from, Inst::Addr { base: p, index: Value::NONE, scale: 1, disp: k as i32 });
        }
        let index = self.hoisted(from, Inst::Iconst(Type::I64, k));
        self.hoisted(from, Inst::Addr { base: p, index, scale: 1, disp: 0 })
    }
    fn sum_of_terms(&mut self, w: &Walk, from: Block) -> Value {
        let mut p = w.base;
        for of_one in w.form.terms.chunk_by(|a, b| a.1 == b.1) {
            let mut sum = of_one[0].0;
            for (v, _) in &of_one[1..] {
                sum = self.hoisted(from, Inst::Bin(BinOp::Add, sum, *v));
            }
            p = self.plus(from, p, sum, of_one[0].1);
        }
        p
    }
    fn begin(&mut self, w: &Walk, from: Block, first: Value) -> Value {
        let mut p = self.sum_of_terms(w, from);
        let mut more = w.form.more;
        match (self.f.as_iconst(first), w.form.factor) {
            (Some(k), None) => more = more.wrapping_add(k.wrapping_mul(w.form.by)),
            (Some(0), Some(_)) => {}
            (_, None) => p = self.plus(from, p, first, w.form.by),
            (_, Some(m)) => {
                let index = self.hoisted(from, Inst::Bin(BinOp::Mul, first, m));
                p = self.plus(from, p, index, w.form.by);
            }
        }
        self.plus_known(from, p, more)
    }
    fn start(&mut self, l: LoopId, entering: &[Block], walks: &mut [Walk]) {
        let own = self.loops.loops[l].clone();
        let h = own.header;
        let mut added: FxHashMap<Block, Vec<Vec<Value>>> = FxHashMap::default();
        for w in walks.iter_mut() {
            let ty = self.f.ty(w.base);
            w.pointer = self.f.add_param(h, ty);
            self.uses.push(0);
            for &b in entering {
                let firsts = self.entries(b, h, self.at(h, w.form.counter.unwrap()));
                let begins: Vec<Value> = firsts.into_iter().map(|v| self.begin(w, b, v)).collect();
                w.begins = begins[0];
                added.entry(b).or_default().push(begins);
            }
        }
        for w in walks.iter() {
            let counter = w.form.counter.unwrap();
            for &b in &own.latches {
                let moved: Vec<Value> = self.entries(b, h, self.at(h, counter)).into_iter().map(|v| self.moved(l, w, counter, v)).collect();
                added.entry(b).or_default().push(moved);
            }
        }
        for (b, all) in added {
            let mut edge = 0;
            let mut f = std::mem::take(&mut self.f);
            let mut vals = std::mem::take(&mut f.vals);
            f.map_targets(b, |t| {
                if t.block != h {
                    return t;
                }
                let mut args = vals[t.args].to_vec();
                args.extend(all.iter().map(|w| w[edge]));
                all.iter().for_each(|w| self.uses[w[edge]] += 1);
                edge += 1;
                Target { block: h, args: vals.extend(args) }
            });
            f.vals = vals;
            self.f = f;
        }
    }
    fn moved(&mut self, l: LoopId, w: &Walk, counter: Value, v: Value) -> Value {
        let k = self.offset(counter, v).unwrap().wrapping_mul(w.form.by);
        if k == 0 {
            return w.pointer;
        }
        if let Some(made) = self.moved.get(&(w.pointer, v)) {
            return *made;
        }
        let op = match w.form.factor {
            None if k.unsigned_abs() <= self.reach.farthest as u64 => Inst::Addr { base: w.pointer, index: Value::NONE, scale: 1, disp: k as i32 },
            factor => {
                let before = self.before(l);
                let index = match factor {
                    None => self.hoisted(before, Inst::Iconst(Type::I64, k)),
                    Some(m) => self.times(before, m, k),
                };
                Inst::Addr { base: w.pointer, index, scale: 1, disp: 0 }
            }
        };
        let Def::Inst(i, _) = self.f.values[v].def else { unreachable!() };
        let b = self.home[i];
        let insts = &self.f.blocks[b].insts;
        let after = if self.last.0 == b { insts.len() - self.last.1 } else { insts.iter().position(|x| *x == i).unwrap() + 1 };
        let made = self.put(b, after, op);
        self.moved.insert((w.pointer, v), made);
        made
    }

    fn end(&mut self, l: LoopId, c: &Counter, walks: &[Walk], exits: Vec<Exit>, from: Block) {
        let h = self.loops.loops[l].header;
        let w = self.measure(walks, c).unwrap();
        let at = self.at(h, c.value);
        let first = self.entries(from, h, at)[0];
        exits.iter().for_each(|e| self.uses[e.end] += 1);
        for e in &exits {
            let end = self.finish(w, c, from, first, e.end);
            let next = self.moved(l, w, c.value, e.next);
            self.change(e.cmp, Inst::Cmp(if e.stays_when { Cc::Ne } else { Cc::Eq }, next, end));
            if self.uses_behind(l, e) > 0 {
                self.settle(l, e);
            }
        }
        exits.iter().for_each(|e| self.released(e.end));
        for b in self.loops.loops[l].latches.clone() {
            self.entries(b, h, at).into_iter().for_each(|v| self.released(v));
        }
        debug_assert!(self.uses[c.value] == 0, "a counter that goes away is still used");
        self.entries(from, h, at).into_iter().for_each(|v| self.released(v));
        self.forget(h, at);
    }
    fn finish(&mut self, w: &Walk, c: &Counter, from: Block, first: Value, end: Value) -> Value {
        let by = w.form.by;
        let lost = by.trailing_zeros();
        let step = c.step.unwrap();
        if let (Some(x), Some(y)) = (self.f.as_iconst(first), self.f.as_iconst(end)) {
            let distance = y.wrapping_sub(x);
            let known = distance.checked_mul(by).unwrap_or(distance.wrapping_mul(by) | (lost > 0) as i64);
            return self.plus_known(from, w.begins, known);
        }
        let (distance, by) = match (self.f.as_iconst(first), step > 0) {
            (Some(0), true) => (end, by),
            (_, true) => (self.hoisted(from, Inst::Bin(BinOp::Sub, end, first)), by),
            (_, false) => (self.hoisted(from, Inst::Bin(BinOp::Sub, first, end)), by.wrapping_neg()),
        };
        let mut all = self.times(from, distance, by);
        if lost > 0 {
            let k = self.hoisted(from, Inst::Iconst(Type::I64, 64 - lost as i64));
            let over = self.hoisted(from, Inst::Bin(BinOp::LShr, distance, k));
            all = self.hoisted(from, Inst::Bin(BinOp::Add, all, over));
        }
        self.hoisted(from, Inst::Addr { base: w.begins, index: all, scale: 1, disp: 0 })
    }
    fn settle(&mut self, l: LoopId, e: &Exit) {
        let mut n = 0;
        let behind: Vec<Block> = self.cfg.rpo.iter().copied().filter(|b| self.is_behind(l, e, *b)).collect();
        let mut settled = |v: Value| {
            n += (v == e.next) as u32;
            if v == e.next { e.end } else { v }
        };
        for b in behind {
            for k in 0..self.f.blocks[b].insts.len() {
                self.f.map_operands(self.f.blocks[b].insts[k], &mut settled);
            }
            self.f.map_term_operands(b, &mut settled);
        }
        let mut vals = std::mem::take(&mut self.f.vals);
        self.f.map_targets(e.block, |t| {
            if t.block != e.out {
                return t;
            }
            let args: Vec<Value> = vals[t.args].iter().map(|v| settled(*v)).collect();
            Target { block: t.block, args: vals.extend(args) }
        });
        self.f.vals = vals;
        self.uses[e.end] += n;
        self.uses[e.next] -= n;
    }

    fn forget(&mut self, h: Block, at: usize) {
        self.f.blocks[h].params.remove(at);
        for (k, v) in self.f.blocks[h].params.clone().into_iter().enumerate() {
            self.f.values[v].def = Def::Param(h, k as u32);
        }
        let mut preds = self.cfg.preds[h].to_vec();
        preds.sort_unstable();
        preds.dedup();
        let mut vals = std::mem::take(&mut self.f.vals);
        for b in preds {
            self.f.map_targets(b, |t| {
                if t.block != h {
                    return t;
                }
                let mut args = vals[t.args].to_vec();
                args.remove(at);
                Target { block: h, args: vals.extend(args) }
            });
        }
        self.f.vals = vals;
    }
}
