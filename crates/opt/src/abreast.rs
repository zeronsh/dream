use crate::alias::{Place, Pointers, meet};
use crate::dce;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet, Span};
use dream_ir::*;

pub const LEAST_VECTOR: u32 = 32;

pub const ABREAST: Pass = Pass { name: "abreast", run };

const WIDTHS: [u32; 2] = [64, 32];
const LARGEST_BLOCK: usize = 2048;
const MOST_ACCESSES: usize = 256;
const DEEPEST: u32 = 24;
const MOST_TUPLES: usize = 400;
const WORTH: f32 = 1.0;

type Key = (Value, Value, u32);

struct Access {
    at: usize,
    inst: InstId,
    place: Place,
    write: bool,
    once: bool,
}

struct Tuple {
    from: From,
    ty: Type,
    old: Vec<Value>,
}

enum From {
    Op(Inst, Vec<usize>),
    Load(InstId),
    Lanes(usize, Vec<u8>),
    Repeat(Value),
    Const(Vec<u8>),
}

struct Joiner<'a> {
    f: &'a Function,
    uses: &'a [u32],
    all: &'a [Access],
    of: &'a FxHashMap<InstId, usize>,
    group: &'a [usize],
    last: usize,
    after: Option<usize>,
    tuples: Vec<Tuple>,
    known: FxHashMap<Vec<Value>, usize>,
    spans: FxHashMap<(usize, Type), usize>,
}

fn vector_store(f: &Function, i: InstId) -> Option<Type> {
    match f.insts[i].op {
        Inst::Store(v, _, _, m) if f.ty(v).is_vector() && matches!(f.ty(v).bytes(), 16 | 32) && !m.has(Mem::VOLATILE | Mem::NONTEMPORAL | Mem::AHEAD) => Some(f.ty(v)),
        _ => None,
    }
}

fn run(body: &mut Body) -> Change {
    let widest = body.cx.opts.cpu.vector_bytes();
    if widest < LEAST_VECTOR || body.f.attrs.scalar {
        return Change::None;
    }
    let cfg = body.cfg();
    let f = &body.f;
    let stores = |b: &Block| f.blocks[*b].insts.iter().filter(|i| vector_store(f, **i).is_some_and(|ty| ty.bytes() < widest)).nth(1).is_some();
    let blocks: Vec<Block> = cfg.rpo.iter().copied().filter(|b| f.blocks[*b].insts.len() <= LARGEST_BLOCK && stores(b)).collect();
    if blocks.is_empty() {
        return Change::None;
    }
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| uses[v.0 as usize] += 1);
        }
        f.term_operands(&f.blocks[b].term, |v| uses[v.0 as usize] += 1);
    }
    let pointers = Pointers::compute(f, &cfg, body.cx);
    let mut joined = vec![];
    for b in blocks {
        joined.extend(groups(f, &pointers, &uses, b, widest).into_iter().map(|g| (b, g)));
    }
    if joined.is_empty() {
        return Change::None;
    }
    let mut repeated = FxHashMap::default();
    for (b, (stores, tuples)) in joined {
        emit(&mut body.f, b, &stores, tuples, &mut repeated);
    }
    dce::sweep(body);
    Change::Insts
}

fn groups(f: &Function, pointers: &Pointers, uses: &[u32], b: Block, widest: u32) -> Vec<(Vec<InstId>, Vec<Tuple>)> {
    let mut all = vec![];
    let mut of = FxHashMap::default();
    let mut barriers = vec![];
    for (at, &i) in f.blocks[b].insts.iter().enumerate() {
        let (p, off, size, m, write) = match f.insts[i].op {
            Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE) => (p, off, ty.bytes(), m, false),
            Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => (p, off, f.ty(v).bytes(), m, true),
            op => {
                if op.has_effect() && !matches!(op, Inst::Assume(_) | Inst::Valid(..)) || op.reads_mem() {
                    barriers.push(at);
                }
                continue;
            }
        };
        of.insert(i, all.len());
        all.push(Access { at, inst: i, place: pointers.place(f, p, off as i64, size as u64, m), write, once: m.has(Mem::ONCE) });
    }
    if all.len() > MOST_ACCESSES {
        return vec![];
    }
    let mut runs: FxHashMap<(Key, Type), Vec<(i64, usize)>> = FxHashMap::default();
    let mut keys = vec![];
    for (k, a) in all.iter().enumerate() {
        let Some(ty) = vector_store(f, a.inst) else { continue };
        let (base, index, scale, off) = a.place.parts();
        let key = ((base, index, scale), ty);
        runs.entry(key).or_insert_with(|| {
            keys.push(key);
            vec![]
        }).push((off, k));
    }
    let mut out = vec![];
    for key in keys {
        let mut run = runs.remove(&key).unwrap();
        run.sort();
        let size = key.1.bytes();
        let mut k = 0;
        while k < run.len() {
            let near = (k + 1..run.len()).take_while(|j| run[*j].0 == run[j - 1].0 + size as i64).count() + 1;
            let found = WIDTHS.iter().filter(|w| **w <= widest && **w > size).map(|w| (w / size) as usize).filter(|n| *n <= near).find_map(|n| {
                let group: Vec<usize> = run[k..k + n].iter().map(|r| r.1).collect();
                Some((n, join(f, uses, &all, &of, &barriers, &group)?))
            });
            if let Some((n, tuples)) = found {
                out.push((run[k..k + n].iter().map(|r| all[r.1].inst).collect(), tuples));
                k += n;
            } else {
                k += 1;
            }
        }
    }
    let mut places: FxHashMap<InstId, usize> = FxHashMap::default();
    all.iter().for_each(|a| _ = places.insert(a.inst, a.at));
    out.sort_by_key(|(stores, _): &(Vec<InstId>, Vec<Tuple>)| stores.iter().map(|i| places[i]).max());
    out
}

fn join<'a>(f: &'a Function, uses: &'a [u32], all: &'a [Access], of: &'a FxHashMap<InstId, usize>, barriers: &[usize], group: &'a [usize]) -> Option<Vec<Tuple>> {
    let (first, last) = (group.iter().map(|k| all[*k].at).min()?, group.iter().map(|k| all[*k].at).max()?);
    if barriers.iter().any(|b| (first..last).contains(b)) {
        return None;
    }
    let after = barriers.iter().copied().filter(|b| *b < first).max();
    let moved = |g: &Access| all.iter().filter(|a| a.at > g.at && a.at < last).any(|a| !group.iter().any(|k| all[*k].at == a.at) && meet(f, &g.place, &a.place));
    if group.iter().any(|k| moved(&all[*k])) {
        return None;
    }
    let mut j = Joiner { f, uses, all, of, group, last, after, tuples: vec![], known: FxHashMap::default(), spans: FxHashMap::default() };
    let stored: Vec<Value> = group.iter().map(|k| match f.insts[all[*k].inst].op {
        Inst::Store(v, ..) => v,
        _ => unreachable!(),
    }).collect();
    j.tuple(&stored, DEEPEST)?;
    (j.gain() >= WORTH).then_some(j.tuples)
}

impl Joiner<'_> {
    fn access(&self, v: Value) -> Option<&Access> {
        match self.f.values[v].def {
            Def::Inst(i, 0) => self.of.get(&i).map(|k| &self.all[*k]).filter(|a| !a.write),
            _ => None,
        }
    }
    fn stays(&self, load: &Access) -> bool {
        !matches!(self.f.insts[load.inst].op, Inst::Load(.., m) if m.has(Mem::AHEAD)) && load.at < self.last && self.after.is_none_or(|b| load.at > b) && !self.all.iter().any(|s| s.write && s.at > load.at && s.at < self.last && !self.group.iter().any(|g| self.all[*g].at == s.at) && meet(self.f, &load.place, &s.place))
    }
    fn add(&mut self, from: From, ty: Type, old: &[Value]) -> Option<usize> {
        self.tuples.push(Tuple { from, ty, old: old.to_vec() });
        let k = self.tuples.len() - 1;
        self.known.insert(old.to_vec(), k);
        (self.tuples.len() <= MOST_TUPLES).then_some(k)
    }

    fn tuple(&mut self, old: &[Value], depth: u32) -> Option<usize> {
        if let Some(k) = self.known.get(old) {
            return Some(*k);
        }
        let f = self.f;
        let ty = f.ty(old[0]);
        if depth == 0 || old.iter().any(|v| f.ty(*v) != ty) {
            return None;
        }
        let wide = ty.scalar().vec(ty.lanes() * old.len() as u32);
        let ops = old.iter().map(|v| f.def_inst(*v)).collect::<Option<Vec<Inst>>>();
        if let Some(bytes) = ops.as_ref().and_then(|ops| {
            ops.iter().map(|o| if let Inst::Vconst(_, c) = o { Some(f.consts[*c].to_vec()) } else { None }).collect::<Option<Vec<_>>>()
        }) {
            return self.add(From::Const(bytes.concat()), wide, old);
        }
        if old.iter().all(|v| *v == old[0]) {
            return self.add(From::Repeat(old[0]), wide, old);
        }
        let ops = ops?;
        let same = |a: &[Value]| a.windows(2).all(|w| w[0] == w[1]);
        match ops[0] {
            Inst::Load(..) => {
                let found = old.iter().map(|v| self.access(*v)).collect::<Option<Vec<&Access>>>()?;
                let next = (1..old.len()).all(|k| follows(found[0], found[k], k as i64 * ty.bytes() as i64));
                (next && found.iter().all(|a| self.stays(a))).then_some(())?;
                let first = found[0].inst;
                self.add(From::Load(first), wide, old)
            }
            Inst::Splat(..) => {
                let of = ops.iter().map(|o| if let Inst::Splat(_, x) = o { Some(*x) } else { None }).collect::<Option<Vec<Value>>>()?;
                let (from, lane) = self.covered(&of, ty)?;
                let lanes = ty.lanes() as u8;
                let picks = (0..old.len() as u8).flat_map(|k| std::iter::repeat_n(k * lanes + lane, lanes as usize)).collect();
                self.add(From::Lanes(from, picks), wide, old)
            }
            Inst::Bin(o, ..) => {
                let fine = matches!(o, BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv | BinOp::FMin | BinOp::FMax | BinOp::Add | BinOp::Sub | BinOp::And | BinOp::Or | BinOp::Xor);
                if !fine {
                    return None;
                }
                let (mut a, mut b) = (vec![], vec![]);
                for op in &ops {
                    match op {
                        Inst::Bin(p, x, y) if *p == o => {
                            a.push(*x);
                            b.push(*y);
                        }
                        _ => return None,
                    }
                }
                if o.commutative() && !same(&a) && !same(&b) {
                    let shared = [a[0], b[0]].into_iter().find(|s| (1..a.len()).all(|k| a[k] == *s || b[k] == *s));
                    if let Some(shared) = shared {
                        for k in 0..a.len() {
                            if a[k] != shared {
                                (a[k], b[k]) = (b[k], a[k]);
                            }
                        }
                    }
                }
                let parts = vec![self.tuple(&a, depth - 1)?, self.tuple(&b, depth - 1)?];
                self.add(From::Op(ops[0], parts), wide, old)
            }
            Inst::Un(o @ (UnOp::FNeg | UnOp::FAbs | UnOp::FSqrt), _) => {
                let a = ops.iter().map(|x| if let Inst::Un(p, a) = x { (*p == o).then_some(*a) } else { None }).collect::<Option<Vec<Value>>>()?;
                let part = self.tuple(&a, depth - 1)?;
                self.add(From::Op(ops[0], vec![part]), wide, old)
            }
            Inst::Fma(..) => {
                let mut parts = vec![];
                for k in 0..3 {
                    let a = ops.iter().map(|x| if let Inst::Fma(a, b, c) = x { Some([*a, *b, *c][k]) } else { None }).collect::<Option<Vec<Value>>>()?;
                    parts.push(self.tuple(&a, depth - 1)?);
                }
                self.add(From::Op(ops[0], parts), wide, old)
            }
            _ => None,
        }
    }

    fn covered(&mut self, scalars: &[Value], ty: Type) -> Option<(usize, u8)> {
        let found = scalars.iter().map(|v| self.access(*v)).collect::<Option<Vec<&Access>>>()?;
        let (each, step) = (ty.scalar_bytes() as i64, ty.bytes() as i64);
        if ty.scalar() == Type::B1 || found[0].place.size != each as u64 || !(1..found.len()).all(|k| follows(found[0], found[k], k as i64 * step)) {
            return None;
        }
        let whole = step * scalars.len() as i64;
        let (base, index, scale, at) = found[0].place.parts();
        let mut near: Vec<(i64, i64, usize)> = vec![];
        for (k, a) in self.all.iter().enumerate().filter(|(_, a)| !a.write) {
            let (b, i, s, off) = a.place.parts();
            if (b, i, s) == (base, index, scale) && off > at - step && off < at + whole && !a.once && self.stays(a) {
                near.push((off, off + a.place.size as i64, k));
            }
        }
        near.sort();
        let start = near.iter().filter(|n| n.0 <= at && (at - n.0) % each == 0).find(|n| {
            let mut end = n.0;
            near.iter().filter(|m| m.0 >= n.0).for_each(|m| if m.0 <= end { end = end.max(m.1) });
            end >= n.0 + whole
        })?;
        let (lane, first) = (((at - start.0) / each) as u8, self.all[start.2].inst);
        let wide = ty.scalar().vec(ty.lanes() * scalars.len() as u32);
        let key = (start.2, wide);
        let load = match self.spans.get(&key) {
            Some(k) => *k,
            None => {
                self.tuples.push(Tuple { from: From::Load(first), ty: wide, old: vec![] });
                self.spans.insert(key, self.tuples.len() - 1);
                self.tuples.len() - 1
            }
        };
        Some((load, lane))
    }

    fn is_made_once(&self, v: Value) -> bool {
        matches!(self.f.def_inst(v), Some(Inst::Load(.., m)) if m.has(Mem::ONCE))
    }
    fn gain(&self) -> f32 {
        let mut gone: FxHashMap<Value, u32> = FxHashMap::default();
        let mut open: Vec<Value> = self.group.iter().filter_map(|k| match self.f.insts[self.all[*k].inst].op {
            Inst::Store(v, ..) => Some(v),
            _ => None,
        }).collect();
        let mut dead: FxHashSet<Value> = FxHashSet::default();
        let mut saved = self.group.len() as f32 - 1.0;
        while let Some(v) = open.pop() {
            let n = gone.entry(v).or_default();
            *n += 1;
            if *n < self.uses[v.0 as usize] || !dead.insert(v) {
                continue;
            }
            let Some(op) = self.f.def_inst(v) else { continue };
            saved += match op {
                Inst::Load(..) => 0.5,
                Inst::Splat(..) => 0.5,
                op if op.is_const() => 0.0,
                op if op.is_pure() => heavy(&op),
                _ => continue,
            };
            self.f.operands(&op, |x| open.push(x));
        }
        let mut again: FxHashSet<Value> = FxHashSet::default();
        for v in self.tuples.iter().filter(|t| matches!(t.from, From::Load(_))).flat_map(|t| &t.old) {
            if self.is_made_once(*v) && !(dead.contains(v) && again.insert(*v)) {
                return f32::NEG_INFINITY;
            }
        }
        let spent: f32 = self.tuples.iter().map(|t| match &t.from {
            From::Op(op, _) => heavy(op),
            From::Load(_) => 0.5,
            From::Lanes(..) => 1.0,
            From::Repeat(v) => if matches!(self.f.def_inst(*v), Some(Inst::Load(..))) { 0.5 } else { 1.0 },
            From::Const(_) => 0.0,
        }).sum();
        saved - spent
    }
}

fn heavy(op: &Inst) -> f32 {
    if matches!(op, Inst::Bin(BinOp::FDiv, ..) | Inst::Un(UnOp::FSqrt, _)) { 4.0 } else { 1.0 }
}

fn follows(a: &Access, b: &Access, by: i64) -> bool {
    let (x, y) = (a.place.parts(), b.place.parts());
    (x.0, x.1, x.2) == (y.0, y.1, y.2) && a.place.size == b.place.size && x.3.checked_add(by) == Some(y.3)
}

fn emit(f: &mut Function, b: Block, stores: &[InstId], tuples: Vec<Tuple>, repeated: &mut FxHashMap<(Block, Value, Type), Value>) {
    let at = f.blocks[b].insts.iter().rposition(|i| stores.contains(i)).unwrap();
    let span = f.spans[f.blocks[b].insts[at]];
    let mut made = vec![];
    let mut values: Vec<Value> = vec![];
    let plain = |f: &Function, m: Mem, others: &mut dyn Iterator<Item = Mem>| {
        let mut all = m;
        for x in others {
            all.flags = Mem::claims_of_both(all.flags, x.flags);
            all.alias = f.shared_alias(all.alias, x.alias);
        }
        all
    };
    for t in &tuples {
        let op = match &t.from {
            From::Op(op, parts) => match *op {
                Inst::Bin(o, ..) => Inst::Bin(o, values[parts[0]], values[parts[1]]),
                Inst::Un(o, _) => Inst::Un(o, values[parts[0]]),
                _ => Inst::Fma(values[parts[0]], values[parts[1]], values[parts[2]]),
            },
            From::Load(first) => {
                let Inst::Load(_, p, off, m) = f.insts[*first].op else { unreachable!() };
                let mut others = t.old.iter().filter_map(|v| match f.def_inst(*v) {
                    Some(Inst::Load(.., m)) => Some(m),
                    _ => None,
                });
                let m = if t.old.is_empty() { Mem { flags: 0, alias: AliasId::NONE, ..m } } else { plain(f, m, &mut others) };
                Inst::Load(t.ty, p, off, m)
            }
            From::Lanes(from, picks) => {
                let c = f.consts.push(picks.clone().into());
                Inst::Shuffle(values[*from], values[*from], c)
            }
            From::Repeat(v) => {
                if let Some(known) = repeated.get(&(b, *v, t.ty)) {
                    values.push(*known);
                    continue;
                }
                let lanes = f.ty(*v).lanes() as u8;
                let c = f.consts.push((0..t.old.len()).flat_map(|_| 0..lanes).collect());
                Inst::Shuffle(*v, *v, c)
            }
            From::Const(bytes) => {
                let c = f.consts.push(bytes.clone().into());
                Inst::Vconst(t.ty, c)
            }
        };
        let value = put(f, &mut made, op, t.ty, span);
        if let From::Repeat(v) = t.from {
            repeated.insert((b, v, t.ty), value);
        }
        values.push(value);
    }
    let Inst::Store(_, p, off, m) = f.insts[stores[0]].op else { unreachable!() };
    let all: Vec<Mem> = stores.iter().map(|i| if let Inst::Store(.., m) = f.insts[*i].op { m } else { m }).collect();
    let whole = f.make_inst(Inst::Store(*values.last().unwrap(), p, off, plain(f, m, &mut all.into_iter())), &[], span);
    made.push(whole);
    f.blocks[b].insts.splice(at..=at, made);
    f.blocks[b].insts.retain(|i| !stores.contains(i));
}

fn put(f: &mut Function, out: &mut Vec<InstId>, op: Inst, ty: Type, span: Span) -> Value {
    let i = f.make_inst(op, &[ty], span);
    out.push(i);
    f.insts[i].first
}
