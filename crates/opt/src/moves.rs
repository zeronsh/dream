use crate::apiece::crosses_what_was_stored;
use crate::bytes::place;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const JOIN_MOVES: Pass = Pass { name: "join-moves", run };

const WIDEST: u32 = 8;
const DEEPEST: u32 = 4;

struct Group {
    stores: Vec<InstId>,
    lanes: Vec<Value>,
}

pub fn part(ty: Type) -> bool {
    !ty.is_vector() && ty != Type::B1 && !ty.is_ptr() && ty.bytes() < WIDEST
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let small = body.cx.opts.small || body.f.attrs.is_small();
    let f = &mut body.f;
    let stored = |f: &Function, i: InstId| matches!(f.insts[i].op, Inst::Store(v, ..) if part(f.ty(v)));
    if !cfg.rpo.iter().any(|b| f.blocks[*b].insts.iter().filter(|i| stored(f, **i)).nth(1).is_some()) {
        return Change::None;
    }
    let groups: Vec<Group> = cfg.rpo.iter().flat_map(|b| side_by_side(f, *b)).collect();
    if groups.is_empty() {
        return Change::None;
    }
    let mut uses = vec![0i32; f.values.len()];
    let mut times = FxHashMap::default();
    for &b in &cfg.rpo {
        let mut version = 0u32;
        for i in &f.blocks[b].insts {
            let op = &f.insts[*i].op;
            f.operands(op, |v| uses[v.0 as usize] += 1);
            if let Inst::Load(..) = op {
                times.insert(*i, (b, version));
            }
            version += (op.writes_mem() || op.has_effect() && !matches!(op, Inst::Check(..) | Inst::Ck(..) | Inst::Assume(_) | Inst::Valid(..) | Inst::Prefetch(_))) as u32;
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let mut j = Joiner { f, cfg: &cfg, small, times, uses, made: FxHashMap::default(), after: vec![] };
    let mut gone: FxHashSet<InstId> = FxHashSet::default();
    let mut before: FxHashMap<InstId, Vec<InstId>> = FxHashMap::default();
    for g in &groups {
        if !j.pays(g) {
            continue;
        }
        let mut new = vec![];
        let last = *g.stores.last().unwrap();
        let span = j.f.spans[last];
        let wide = j.wide(&g.lanes, span, &mut new);
        let Inst::Store(_, p, off, m) = j.f.insts[g.stores[0]].op else { unreachable!() };
        let mem = shared(j.f, &g.stores, m.align_log2);
        j.f.insts[last].op = Inst::Store(wide, p, off, mem);
        gone.extend(&g.stores[..g.stores.len() - 1]);
        before.insert(last, new);
    }
    if before.is_empty() {
        return Change::None;
    }
    let mut after: FxHashMap<InstId, Vec<InstId>> = FxHashMap::default();
    for (at, i) in std::mem::take(&mut j.after) {
        after.entry(at).or_default().push(i);
    }
    for b in f.blocks.iter_mut() {
        if !b.insts.iter().any(|i| gone.contains(i) || before.contains_key(i) || after.contains_key(i)) {
            continue;
        }
        let old = std::mem::take(&mut b.insts);
        for i in old {
            b.insts.extend(before.remove(&i).into_iter().flatten());
            if !gone.contains(&i) {
                b.insts.push(i);
            }
            b.insts.extend(after.remove(&i).into_iter().flatten());
        }
    }
    Change::Insts
}

pub fn shared(f: &Function, all: &[InstId], align_log2: u8) -> Mem {
    let mems = all.iter().map(|i| match f.insts[*i].op {
        Inst::Load(.., m) | Inst::Store(.., m) => m,
        _ => unreachable!(),
    });
    let one = mems.reduce(|a, b| {
        let (x, y) = (a.alias, b.alias);
        Mem { flags: Mem::claims_of_both(a.flags, b.flags), alias: if x == y { x } else { AliasId::NONE }, ..a }
    });
    Mem { align_log2, ..one.unwrap() }
}

pub fn special(m: &Mem) -> bool {
    m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD)
}

fn side_by_side(f: &Function, b: Block) -> Vec<Group> {
    let mut out: Vec<Group> = vec![];
    let mut run: Vec<InstId> = vec![];
    let mut close = |run: &mut Vec<InstId>| {
        let mut rest = &run[..];
        while !rest.is_empty() {
            let value = |i: &InstId| if let Inst::Store(v, ..) = f.insts[*i].op { v } else { unreachable!() };
            let bytes = |k: usize| rest[..k].iter().map(|i| f.ty(value(i)).bytes()).sum::<u32>();
            let count = (1..=next_to(f, rest)).rev().find(|k| matches!(bytes(*k), 2 | 4 | 8)).unwrap_or(1);
            if count > 1 {
                out.push(Group { stores: rest[..count].to_vec(), lanes: rest[..count].iter().map(value).collect() });
            }
            rest = &rest[count..];
        }
        run.clear();
    };
    for i in &f.blocks[b].insts {
        let op = &f.insts[*i].op;
        match op {
            Inst::Store(v, _, _, m) if part(f.ty(*v)) && !special(m) => run.push(*i),
            _ if op.reads_mem() || op.writes_mem() || op.has_effect() => close(&mut run),
            _ => {}
        }
    }
    close(&mut run);
    out
}

fn next_to(f: &Function, run: &[InstId]) -> usize {
    let at = |i: InstId| match f.insts[i].op {
        Inst::Store(v, p, off, _) => (f.ty(v), place(f, p, off)),
        Inst::Load(ty, p, off, _) => (ty, place(f, p, off)),
        _ => unreachable!(),
    };
    let (ty, first) = at(run[0]);
    let mut bytes = ty.bytes();
    1 + run[1..].iter().take_while(|i| {
        let (ty, here) = at(**i);
        let next = here == first.beyond(bytes as i64);
        bytes += ty.bytes();
        next && bytes <= WIDEST
    }).count()
}

struct Joiner<'a> {
    f: &'a mut Function,
    cfg: &'a Cfg,
    small: bool,
    times: FxHashMap<InstId, (Block, u32)>,
    uses: Vec<i32>,
    made: FxHashMap<Vec<Value>, Value>,
    after: Vec<(InstId, InstId)>,
}

impl Joiner<'_> {
    fn pays(&mut self, g: &Group) -> bool {
        let mut changed = vec![];
        let gain = self.gain(&g.lanes, 0, &mut changed);
        let least = self.chosen(&self.bare(&g.lanes)).is_none() as i32;
        let pays = gain.is_some_and(|n| n + g.stores.len() as i32 - 1 >= least);
        if !pays {
            changed.iter().for_each(|v| self.uses[v.0 as usize] += 1);
        }
        pays
    }
    fn uncast(&self, v: Value) -> Option<Value> {
        match self.f.def_inst(v) {
            Some(Inst::Cast(CastOp::Bitcast, _, x)) if part(self.f.ty(x)) => Some(x),
            _ => None,
        }
    }
    fn bare(&self, lanes: &[Value]) -> Vec<Value> {
        lanes.iter().map(|v| std::iter::successors(Some(*v), |v| self.uncast(*v)).last().unwrap()).collect()
    }
    fn release(&mut self, mut v: Value, changed: &mut Vec<Value>) -> (i32, bool) {
        let mut freed = 0;
        loop {
            self.uses[v.0 as usize] -= 1;
            changed.push(v);
            if self.uses[v.0 as usize] > 0 {
                return (freed, false);
            }
            freed += 1;
            let Some(x) = self.uncast(v) else { return (freed, true) };
            v = x;
        }
    }
    fn gain(&mut self, lanes: &[Value], depth: u32, changed: &mut Vec<Value>) -> Option<i32> {
        let (mut freed, mut all_die) = (0, true);
        for v in lanes {
            let (n, dies) = self.release(*v, changed);
            freed += n;
            all_die &= dies;
        }
        let lanes = &self.bare(lanes)[..];
        if self.made.contains_key(lanes) {
            return Some(freed);
        }
        if let Some((_, a, b)) = self.chosen(lanes) {
            if depth == DEEPEST || !all_die {
                return None;
            }
            return Some(freed - 1 + self.gain(&a, depth + 1, changed)? + self.gain(&b, depth + 1, changed)?);
        }
        let all = self.loaded(lanes)?;
        let read_once = |i: &InstId| matches!(self.f.insts[*i].op, Inst::Load(.., m) if m.has(Mem::ONCE));
        (all_die || !all.iter().any(read_once)).then_some(freed - 1)
    }
    fn chosen(&self, lanes: &[Value]) -> Option<(Value, Vec<Value>, Vec<Value>)> {
        let one = |v: &Value| if let Some(Inst::Select(c, a, b)) = self.f.def_inst(*v) { Some((c, a, b)) } else { None };
        let all = lanes.iter().map(one).collect::<Option<Vec<_>>>()?;
        let c = all[0].0;
        (self.f.ty(c) == Type::B1 && all.iter().all(|x| x.0 == c)).then(|| (c, all.iter().map(|x| x.1).collect(), all.iter().map(|x| x.2).collect()))
    }
    fn loaded(&self, lanes: &[Value]) -> Option<Vec<InstId>> {
        let f = &*self.f;
        let one = |v: &Value| match f.values[*v].def {
            Def::Inst(i, _) if matches!(&f.insts[i].op, Inst::Load(.., m) if !special(m)) => Some(i),
            _ => None,
        };
        let all = lanes.iter().map(one).collect::<Option<Vec<_>>>()?;
        let time = self.times.get(&all[0])?;
        if !all.iter().all(|i| self.times.get(i) == Some(time)) || next_to(f, &all) != all.len() {
            return None;
        }
        let bytes = lanes.iter().map(|v| f.ty(*v).bytes() as i64).sum();
        (self.small || !crosses_what_was_stored(f, self.cfg, time.0, all[0], bytes)).then_some(all)
    }
    fn wide(&mut self, lanes: &[Value], span: Span, new: &mut Vec<InstId>) -> Value {
        let lanes = &self.bare(lanes)[..];
        if let Some(v) = self.made.get(lanes) {
            return *v;
        }
        let ty = Type::int_of_bytes(lanes.iter().map(|v| self.f.ty(*v).bytes()).sum());
        if let Some((c, a, b)) = self.chosen(lanes) {
            let (a, b) = (self.wide(&a, span, new), self.wide(&b, span, new));
            let i = self.f.make_inst(Inst::Select(c, a, b), &[ty], span);
            new.push(i);
            return self.f.insts[i].first;
        }
        let all = self.loaded(lanes).unwrap();
        let Inst::Load(_, p, off, m) = self.f.insts[all[0]].op else { unreachable!() };
        let block = self.times[&all[0]].0;
        let last = *self.f.blocks[block].insts.iter().rfind(|i| all.contains(i)).unwrap();
        let i = self.f.make_inst(Inst::Load(ty, p, off, shared(self.f, &all, m.align_log2)), &[ty], self.f.spans[last]);
        self.after.push((last, i));
        let v = self.f.insts[i].first;
        self.made.insert(lanes.to_vec(), v);
        v
    }
}
