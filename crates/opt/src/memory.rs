use crate::alias::{Overlaps, Place, Pointers, Root, UNBOUNDED};
use crate::facts::Fact;
use crate::edit::{Emitter, append_args, rename};
use crate::pm::{Body, Change, Pass};
use crate::loops::licm::speculative;
use dream_base::{BitSet, FxHashMap, List};
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const MEMORY: Pass = Pass { name: "memory", run };

const MAX_PLACES: usize = 512;
const MAX_TABLE: usize = 1 << 20;
const MAX_CLIMB: usize = 8;
const MAX_REGION: usize = 16;
const MAX_INSERTED: usize = 8;
const MOST_GUARDS: usize = 24;
const MOST_WAYS: usize = 4;
const MOST_LINKS: usize = 4;
const FARTHEST_INDEX: u64 = 1 << 40;

#[derive(Clone, Copy)]
struct Loc {
    place: Place,
    ty: Type,
    loaded: bool,
    header: bool,
}

#[derive(Clone, Copy)]
enum Event {
    Load(u32, InstId),
    Store(u32, InstId),
    Fill(u32, u32, u64, InstId),
    Copy(u32, u32, u32, InstId),
    Effect(u32, u32),
    Barrier,
    Trap,
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Source {
    Value(Value),
    Part(Value, u32),
    Byte(u8),
}

struct Memory<'a> {
    f: &'a mut Function,
    cfg: &'a Cfg,
    ptrs: Pointers<'a>,
    locs: Vec<Loc>,
    places: Overlaps,
    ids: FxHashMap<(Value, i64, u64), u32>,
    by_ptr: FxHashMap<Value, Vec<u32>>,
    words: usize,
    rows: Vec<u64>,
    overlap: Vec<u32>,
    contained: Vec<Vec<u32>>,
    events: Vec<Event>,
    ranges: Vec<(u32, u32)>,
    known: Vec<(u32, Source)>,
    known_in: Vec<(u32, u32)>,
    added: FxHashMap<(Block, u32), Source>,
    pointers: BitSet,
    made: Vec<u64>,
    killed: Vec<u64>,
    avail_in: Vec<u64>,
    homes: Vec<Block>,
    cyclic: bool,
    headers: Vec<u64>,
    crossing: Vec<Block>,
    leads_on: bool,
}

fn run(b: &mut Body) -> Change {
    let (mut change, mut crossing, mut leads_on) = settled(b);
    for _ in 1..MOST_LINKS {
        if !leads_on || !crossing.is_empty() {
            break;
        }
        b.invalidate(change);
        let next = settled(b);
        change = change.max(next.0);
        (crossing, leads_on) = (next.1, next.2);
    }
    if crossing.is_empty() {
        return change;
    }
    crossing.iter().for_each(|&p| returns_alone(&mut b.f, p));
    b.invalidate(Change::Cfg);
    settled(b);
    Change::Cfg
}

fn returns_alone(f: &mut Function, p: Block) {
    let Term::Invoke { callee, args, ok, err } = f.blocks[p].term else { return };
    let given = f.vals[ok.args].to_vec();
    let results = f.blocks[ok.block].params.len() - given.len();
    let types: Vec<Type> = f.blocks[ok.block].params[..results].iter().map(|v| f.ty(*v)).collect();
    let between = f.add_block();
    f.blocks[between].cold = f.blocks[p].cold;
    f.blocks[between].term_span = f.blocks[p].term_span;
    let mut passed: Vec<Value> = types.into_iter().map(|t| f.add_param(between, t)).collect();
    passed.extend(given);
    let passed = f.vals.extend(passed);
    f.blocks[between].term = Term::Jump(Target { block: ok.block, args: passed });
    f.blocks[p].term = Term::Invoke { callee, args, ok: Target { block: between, args: List::default() }, err };
}

fn settled(b: &mut Body) -> (Change, Vec<Block>, bool) {
    let cfg = b.cfg();
    let mut accesses = 0;
    for &x in &cfg.rpo {
        for &i in &b.f.blocks[x].insts {
            accesses += matches!(b.f.insts[i].op, Inst::Load(..) | Inst::Store(..)) as usize;
        }
    }
    if accesses < 1 {
        return (Change::None, vec![], false);
    }
    let ptrs = Pointers::compute(&b.f, &cfg, b.cx);
    let mut m = Memory {
        f: &mut b.f,
        cfg: &cfg,
        ptrs,
        locs: vec![],
        places: Overlaps::new(vec![]),
        ids: FxHashMap::default(),
        by_ptr: FxHashMap::default(),
        words: 0,
        rows: vec![],
        overlap: vec![],
        contained: vec![],
        events: vec![],
        ranges: vec![],
        known: vec![],
        known_in: vec![],
        added: FxHashMap::default(),
        pointers: BitSet::default(),
        made: vec![],
        killed: vec![],
        avail_in: vec![],
        homes: vec![],
        cyclic: false,
        headers: vec![],
        crossing: vec![],
        leads_on: false,
    };
    if !m.collect() {
        return (Change::None, vec![], false);
    }
    let changed = m.forward();
    (Change::insts(m.dead_stores() | changed), m.crossing, m.leads_on)
}

fn has(row: &[u64], l: u32) -> bool {
    row[l as usize / 64] >> (l % 64) & 1 != 0
}
fn set(row: &mut [u64], l: u32) {
    row[l as usize / 64] |= 1 << (l % 64);
}
fn clear(row: &mut [u64], l: u32) {
    row[l as usize / 64] &= !(1 << (l % 64));
}

fn index_range(f: &Function, cfg: &Cfg, index: Value, b: Block) -> Option<(u64, u64)> {
    let mut moved = vec![];
    let here = guarded(f, cfg, index, b, None, &mut moved);
    let mut known = match f.values[index].def {
        Def::Param(home, k) if home != Function::ENTRY && cfg.preds[home].len() <= MOST_WAYS => {
            let mut into = Fact::EMPTY;
            for &p in &cfg.preds[home] {
                f.successors(p, |t| {
                    let lead = f.blocks[home].params.len() - if t.block == home { t.args.len() } else { 0 };
                    if t.block == home && k as usize >= lead {
                        into = into.join(&guarded(f, cfg, f.vals[t.args][k as usize - lead], p, Some(home), &mut vec![]));
                    } else if t.block == home {
                        into = into.join(&Fact::top(f.ty(index)));
                    }
                });
            }
            if into.is_empty() { here } else { here.meet(&into, f.ty(index)) }
        }
        _ => here,
    };
    let ty = f.ty(index);
    for (cc, by, k) in moved.into_iter().rev() {
        let end = |v: u64| v.checked_add_signed(by).filter(|v| *v <= FARTHEST_INDEX);
        if known.umax <= FARTHEST_INDEX
            && let (Some(least), Some(most)) = (end(known.umin), end(known.umax))
        {
            let next = Fact::unsigned(ty, least, most).refine(cc, &Fact::constant(ty, k), ty);
            if next.is_empty() {
                return None;
            }
            known = known.meet(&Fact::unsigned(ty, next.umin.wrapping_add_signed(-by), next.umax.wrapping_add_signed(-by)), ty);
        }
    }
    (!known.is_empty() && known.umax <= FARTHEST_INDEX).then_some((known.umin, known.umax))
}
fn made_small(f: &Function, v: Value) -> Fact {
    let ty = f.ty(v);
    let constant = |k: Value| f.as_iconst(k).map(|k| Fact::constant(ty, k as u64));
    match f.def_inst(v) {
        Some(Inst::Bin(o @ (BinOp::URem | BinOp::And | BinOp::LShr), _, k)) => constant(k).map_or(Fact::top(ty), |k| Fact::bin(o, ty, &Fact::top(ty), &k)),
        _ => Fact::top(ty),
    }
}

fn guarded(f: &Function, cfg: &Cfg, v: Value, b: Block, onto: Option<Block>, moved: &mut Vec<(Cc, i64, u64)>) -> Fact {
    let ty = f.ty(v);
    if let Some(k) = f.as_iconst(v) {
        return Fact::constant(ty, k as u64);
    }
    let narrow = match f.def_inst(v) {
        Some(Inst::Cast(CastOp::Zext, _, x)) if Fact::tracks(f.ty(x)) => Some(x),
        _ => None,
    };
    let mut wide = made_small(f, v);
    let mut inner = narrow.map(|x| made_small(f, x));
    let mut learn = |from: Block, to: Block| {
        if let Term::Br { cond, then, els, .. } = &f.blocks[from].term
            && then.block != els.block
            && let Some(Inst::Cmp(cc, x, y)) = f.def_inst(*cond)
            && let Some(k) = f.as_iconst(y)
        {
            let cc = if then.block == to { cc } else { cc.negate() };
            let known = Fact::constant(f.ty(x), k as u64);
            if x == v {
                wide = wide.refine(cc, &known, ty);
            } else if Some(x) == narrow {
                inner = inner.map(|i| i.refine(cc, &known, f.ty(x)));
            } else if let Some(Inst::Bin(BinOp::Add, y, by)) = f.def_inst(x)
                && y == v
                && ty == Type::I64
                && let Some(by) = f.as_iconst(by).filter(|by| by.unsigned_abs() <= FARTHEST_INDEX)
            {
                moved.push((cc, by, k as u64));
            }
        }
    };
    if let Some(to) = onto {
        learn(b, to);
    }
    let mut at = b;
    for _ in 0..MOST_GUARDS {
        let above = cfg.idom[at];
        if above.is_none() || above == at {
            break;
        }
        if cfg.preds[at].len() == 1 {
            learn(above, at);
        }
        at = above;
    }
    inner.map_or(wide, |i| wide.meet(&Fact::unsigned(ty, i.umin, i.umax), ty))
}

impl Memory<'_> {
    fn loc(&mut self, b: Block, ptr: Value, off: i32, ty: Type, mem: Mem, load: bool) -> Option<u32> {
        let size = ty.bytes() as u64;
        let mut place = self.ptrs.place(self.f, ptr, off as i64, size, mem);
        if let Some(index) = place.indexed()
            && let Some((least, most)) = index_range(self.f, self.cfg, index, b)
        {
            place.bound(self.ptrs.offset(place.parts().0), least, most);
        }
        if let Some(&l) = self.ids.get(&(ptr, off as i64, size)) {
            let known = &mut self.locs[l as usize];
            known.loaded |= load;
            known.header &= load && mem.has(Mem::HEADER);
            if known.ty.scalar() == Type::B1 && ty.scalar() != Type::B1 {
                known.ty = ty;
            }
            known.place.widen(&place);
            known.place.frozen &= place.frozen;
            known.place.apart &= place.apart;
            known.place.alias = self.f.shared_alias(known.place.alias, place.alias);
            return Some(l);
        }
        if self.locs.len() >= MAX_PLACES.min(MAX_TABLE * 64 / self.f.blocks.len().max(1)) {
            return None;
        }
        let l = self.locs.len() as u32;
        self.locs.push(Loc { place, ty, loaded: load, header: load && mem.has(Mem::HEADER) });
        self.ids.insert((ptr, off as i64, size), l);
        self.by_ptr.entry(ptr).or_default().push(l);
        self.pointers.insert(ptr.0 as usize);
        Some(l)
    }

    fn collect(&mut self) -> bool {
        let cfg = self.cfg;
        self.homes = vec![Block::NONE; self.f.insts.len()];
        for &b in &cfg.rpo {
            for k in 0..self.f.blocks[b].insts.len() {
                let i = self.f.blocks[b].insts[k];
                self.homes[i.0 as usize] = b;
                match self.f.insts[i].op {
                    Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE | Mem::ONCE) => {
                        self.loc(b, p, off, ty, m, true);
                    }
                    Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => {
                        let ty = self.f.ty(v);
                        self.loc(b, p, off, ty, m, false);
                    }
                    _ => {}
                }
            }
        }
        if self.locs.is_empty() {
            return false;
        }
        self.places = Overlaps::new(self.locs.iter().map(|l| l.place).collect());
        self.words = self.places.words;
        self.headers = vec![0; self.words];
        for (l, _) in self.locs.iter().enumerate().filter(|(_, l)| l.header) {
            set(&mut self.headers, l as u32);
        }
        for l in 0..self.locs.len() {
            let place = self.locs[l].place;
            let row = self.row(&place, true);
            self.overlap.push(row);
            let same = &self.by_ptr[&place.ptr];
            let inside = |m: &&u32| {
                let q = &self.locs[**m as usize].place;
                **m as usize != l && q.off >= place.off && q.off + q.size as i64 <= place.off + place.size as i64
            };
            let list = same.iter().filter(inside).copied().collect();
            self.contained.push(list);
        }
        self.ranges = vec![(0, 0); self.f.blocks.len()];
        self.cyclic = cfg.rpo.iter().any(|b| cfg.preds[*b].iter().any(|p| cfg.order[*p] >= cfg.order[*b]));
        for &b in &cfg.rpo {
            let start = self.events.len() as u32;
            if self.cyclic {
                for k in 0..self.f.blocks[b].params.len() {
                    self.redefined(self.f.blocks[b].params[k]);
                }
            }
            for k in 0..self.f.blocks[b].insts.len() {
                let i = self.f.blocks[b].insts[k];
                self.event(i);
                if self.cyclic && !crate::simplify::is_leaf(&self.f.insts[i].op) {
                    self.f.insts[i].results().for_each(|v| self.redefined(v));
                }
            }
            if let Term::Invoke { callee, args, .. } | Term::TailCall(callee, args) = self.f.blocks[b].term {
                self.call(callee, args);
            }
            self.ranges[b.0 as usize] = (start, self.events.len() as u32);
        }
        true
    }

    fn row(&mut self, p: &Place, writes: bool) -> u32 {
        self.new_row(|m, row| {
            m.places.add(m.f, p, row);
            if writes {
                m.places.thaw(row);
            }
        })
    }
    fn new_row(&mut self, fill: impl FnOnce(&Self, &mut [u64])) -> u32 {
        let id = (self.rows.len() / self.words) as u32;
        let at = self.rows.len();
        self.rows.resize(at + self.words, 0);
        let mut rows = std::mem::take(&mut self.rows);
        fill(self, &mut rows[at..]);
        self.rows = rows;
        id
    }
    fn redefined(&mut self, ptr: Value) {
        if self.pointers.contains(ptr.0 as usize) {
            let row = self.new_row(|m, row| m.by_ptr[&ptr].iter().for_each(|l| set(row, *l)));
            self.events.push(Event::Effect(row, row));
        }
    }
    fn empty_row(&mut self) -> u32 {
        self.new_row(|_, _| {})
    }
    fn bits(&self, row: u32) -> &[u64] {
        &self.rows[row as usize * self.words..(row as usize + 1) * self.words]
    }

    fn event(&mut self, i: InstId) {
        let op = self.f.insts[i].op;
        let len = |f: &Function, n: Value| f.as_iconst(n).map_or(UNBOUNDED / 2, |n| n as u64);
        let bulk = |m: &Self, p: Value, n: u64| m.ptrs.place(m.f, p, 0, n, Mem::align(1));
        let e = match op {
            Inst::Load(ty, p, off, m) if !m.has(Mem::VOLATILE) => match self.ids.get(&(p, off as i64, ty.bytes() as u64)).filter(|_| !m.has(Mem::ONCE)) {
                Some(&l) => Event::Load(l, i),
                None => {
                    let place = self.ptrs.place(self.f, p, off as i64, ty.bytes() as u64, m);
                    let (r, w) = (self.row(&place, false), self.empty_row());
                    Event::Effect(r, w)
                }
            },
            Inst::Store(v, p, off, m) if !m.has(Mem::VOLATILE) => {
                let size = self.f.ty(v).bytes() as u64;
                match self.ids.get(&(p, off as i64, size)) {
                    Some(&l) => Event::Store(l, i),
                    None => {
                        let place = self.ptrs.place(self.f, p, off as i64, size, m);
                        let (r, w) = (self.empty_row(), self.row(&place, true));
                        Event::Effect(r, w)
                    }
                }
            }
            Inst::MaskLoad(ty, _, p, off, m) => {
                let place = self.ptrs.place(self.f, p, off as i64, ty.bytes() as u64, m);
                let (r, w) = (self.row(&place, false), self.empty_row());
                Event::Effect(r, w)
            }
            Inst::MaskStore(v, _, p, off, m) => {
                let place = self.ptrs.place(self.f, p, off as i64, self.f.ty(v).bytes() as u64, m);
                let (r, w) = (self.empty_row(), self.row(&place, true));
                Event::Effect(r, w)
            }
            Inst::MemSet(d, byte, n, _) => {
                let n = len(self.f, n);
                let place = bulk(self, d, n);
                let w = self.row(&place, true);
                match self.f.as_iconst(byte) {
                    Some(k) => Event::Fill(w, k as u8 as u32, n, i),
                    None => {
                        let r = self.empty_row();
                        Event::Effect(r, w)
                    }
                }
            }
            Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                let n = len(self.f, n);
                let (from, to) = (bulk(self, s, n), bulk(self, d, n));
                let (r, w) = (self.row(&from, false), self.row(&to, true));
                let known = if n < UNBOUNDED / 2 { n.min(u32::MAX as u64) as u32 } else { 0 };
                Event::Copy(r, w, known, i)
            }
            Inst::MemEq(a, b, n) | Inst::MemCmp(a, b, n) => {
                let n = len(self.f, n);
                let (a, b) = (bulk(self, a, n), bulk(self, b, n));
                let (x, y, w) = (self.row(&a, false), self.row(&b, false), self.empty_row());
                self.events.push(Event::Effect(x, w));
                Event::Effect(y, w)
            }
            Inst::Call(c, l) => return self.call(c, l),
            Inst::Check(..) | Inst::Ck(..) => Event::Trap,
            Inst::Load(..) | Inst::Store(..) | Inst::AtomicLoad(..) | Inst::AtomicStore(..) | Inst::AtomicRmw(..) | Inst::CmpXchg(..) | Inst::Fence(_) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::SwitchStack { .. } => {
                let published = matches!(op, Inst::Fence(_));
                let mut used = vec![];
                self.f.operands(&op, |v| used.push(v));
                used.retain(|v| self.f.ty(*v).is_ptr());
                let used: Vec<Place> = used.iter().map(|v| self.ptrs.anywhere(self.f, *v)).collect();
                let row = self.new_row(|m, row| {
                    row.copy_from_slice(m.places.shared());
                    used.iter().for_each(|p| m.places.add(m.f, p, row));
                });
                let seen = if published {
                    self.new_row(|m, row| {
                        row.copy_from_slice(m.places.shared());
                        let given = |l: &usize| matches!(m.ptrs.root(m.locs[*l].place.ptr), Root::Param(_));
                        (0..m.locs.len()).filter(given).for_each(|l| set(row, l as u32));
                    })
                } else {
                    row
                };
                self.events.push(Event::Barrier);
                Event::Effect(seen, row)
            }
            _ => return,
        };
        self.events.push(e);
    }
    fn call(&mut self, c: Callee, args: List<Value>) {
        let e = self.ptrs.effects(self.f, c, args);
        let r = self.new_row(|m, row| m.places.touched(m.f, e.reads, &e.args, row));
        let w = self.new_row(|m, row| {
            m.places.touched(m.f, e.writes, &e.args, row);
            m.places.thaw(row);
        });
        self.events.push(if self.ptrs.cx.may_trap(c) { Event::Trap } else { Event::Barrier });
        self.events.push(Event::Effect(r, w));
    }

    fn forward(&mut self) -> bool {
        let (nb, w) = (self.f.blocks.len(), self.words);
        let cfg = self.cfg;
        self.made = vec![0; nb * w];
        self.killed = vec![0; nb * w];
        self.known_in = vec![(0, 0); nb];
        let mut exposed: Vec<(Block, u32, InstId, bool)> = vec![];
        let mut replaced: Vec<(InstId, Source)> = vec![];
        let mut dropped: Vec<InstId> = vec![];
        let mut values: Vec<Option<Source>> = vec![None; self.locs.len()];
        let mut aliases: FxHashMap<Value, Value> = FxHashMap::default();
        let (mut made, mut killed) = (vec![0u64; w], vec![0u64; w]);
        for &b in &cfg.rpo {
            let row = b.0 as usize * w;
            made.fill(0);
            killed.fill(0);
            let mut early = true;
            let (s, e) = self.ranges[b.0 as usize];
            for k in s..e {
                match self.events[k as usize] {
                    Event::Load(l, i) => {
                        if has(&made, l) {
                            let src = values[l as usize].unwrap();
                            if let Source::Value(v) = src {
                                if self.f.ty(v) == self.f.ty(self.f.insts[i].first) {
                                    let v = *aliases.get(&v).unwrap_or(&v);
                                    aliases.insert(self.f.insts[i].first, v);
                                }
                            }
                            replaced.push((i, src));
                        } else {
                            if !has(&killed, l) {
                                exposed.push((b, l, i, early));
                            }
                            set(&mut made, l);
                            values[l as usize] = Some(Source::Value(self.f.insts[i].first));
                        }
                    }
                    Event::Store(l, i) => {
                        let Inst::Store(v, _, _, mem) = self.f.insts[i].op else { unreachable!() };
                        let v = *aliases.get(&v).unwrap_or(&v);
                        if has(&made, l) && values[l as usize] == Some(Source::Value(v)) {
                            dropped.push(i);
                            continue;
                        }
                        let over = self.bits(self.overlap[l as usize]);
                        let spared = |x: usize| if mem.has(Mem::PLAIN) { self.headers[x] } else { 0 };
                        for x in 0..w {
                            let over = over[x] & !spared(x);
                            made[x] &= !over;
                            killed[x] |= over;
                        }
                        set(&mut made, l);
                        values[l as usize] = Some(Source::Value(v));
                        let place = self.locs[l as usize].place;
                        let vt = self.f.ty(v);
                        for &m in &self.contained[l as usize] {
                            let q = &self.locs[m as usize];
                            let at = (q.place.off - place.off) as u32;
                            let scalar = !vt.is_vector() || matches!(q.place.size, 4 | 8) && !q.ty.is_vector();
                            if q.loaded && q.place.size.is_power_of_two() && scalar && at as u64 % q.place.size == 0 {
                                set(&mut made, m);
                                values[m as usize] = Some(Source::Part(v, at));
                            }
                        }
                    }
                    Event::Fill(row, byte, n, i) => {
                        let over = self.bits(row);
                        for x in 0..w {
                            made[x] &= !over[x];
                            killed[x] |= over[x];
                        }
                        let Inst::MemSet(d, ..) = self.f.insts[i].op else { unreachable!() };
                        if n < UNBOUNDED / 2 {
                            for &m in self.by_ptr.get(&d).map_or(&[][..], |v| v) {
                                let q = &self.locs[m as usize];
                                if q.loaded && q.place.off >= 0 && q.place.off as u64 + q.place.size <= n {
                                    set(&mut made, m);
                                    values[m as usize] = Some(Source::Byte(byte as u8));
                                }
                            }
                        }
                    }
                    Event::Copy(_, row, n, i) => {
                        let (Inst::MemCopy(d, s, ..) | Inst::MemMove(d, s, ..)) = self.f.insts[i].op else { unreachable!() };
                        let mut carried = vec![];
                        for &m in self.by_ptr.get(&d).map_or(&[][..], |v| v) {
                            let q = &self.locs[m as usize];
                            if q.loaded && q.place.off >= 0 && q.place.off as u64 + q.place.size <= n as u64 {
                                if let Some(&from) = self.ids.get(&(s, q.place.off, q.place.size)) {
                                    if has(&made, from) {
                                        carried.push((m, values[from as usize]));
                                    }
                                }
                            }
                        }
                        let over = self.bits(row);
                        for x in 0..w {
                            made[x] &= !over[x];
                            killed[x] |= over[x];
                        }
                        for (m, src) in carried {
                            set(&mut made, m);
                            values[m as usize] = src;
                        }
                    }
                    Event::Effect(_, row) => {
                        let over = self.bits(row);
                        for x in 0..w {
                            made[x] &= !over[x];
                            killed[x] |= over[x];
                        }
                    }
                    Event::Barrier | Event::Trap => early = false,
                }
            }
            let from = self.known.len() as u32;
            self.known.extend(bits(&made).map(|l| (l, values[l as usize].unwrap())));
            self.known_in[b.0 as usize] = (from, self.known.len() as u32);
            self.made[row..row + w].copy_from_slice(&made);
            self.killed[row..row + w].copy_from_slice(&killed);
        }
        self.availability();
        let mut inserted: FxHashMap<Block, Vec<(InstId, u32)>> = FxHashMap::default();
        if self.partially_redundant(&exposed, &mut inserted) {
            self.availability();
        }
        let mut params: FxHashMap<(Block, u32), Value> = FxHashMap::default();
        let mut order: Vec<(Block, u32)> = vec![];
        for &(b, l, i, _) in &exposed {
            if has(&self.avail_in[b.0 as usize * w..], l) {
                let src = self.incoming(b, l, &mut params, &mut order);
                replaced.push((i, src));
            }
        }
        if replaced.is_empty() && dropped.is_empty() && inserted.is_empty() {
            return false;
        }
        self.leads_on = replaced.iter().any(|(i, _)| self.by_ptr.contains_key(&self.f.insts[*i].first));
        self.rewrite(replaced, dropped, inserted, params, order);
        true
    }

    fn availability(&mut self) {
        let w = self.words;
        let cfg = self.cfg;
        self.avail_in = vec![u64::MAX; self.f.blocks.len() * w];
        self.avail_in[..w].fill(0);
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &cfg.rpo[1..] {
                let (preds, row) = (&cfg.preds[b], b.0 as usize * w);
                for x in 0..w {
                    let v = preds.iter().fold(u64::MAX, |v, p| {
                        let r = p.0 as usize * w + x;
                        v & (self.made[r] | self.avail_in[r] & !self.killed[r])
                    });
                    changed |= self.avail_in[row + x] != v;
                    self.avail_in[row + x] = v;
                }
            }
            changed &= self.cyclic;
        }
    }
    fn available_out(&self, b: Block, l: u32) -> bool {
        let r = b.0 as usize * self.words..;
        has(&self.made[r.clone()], l) || has(&self.avail_in[r.clone()], l) && !has(&self.killed[r], l)
    }

    fn partially_redundant(&mut self, exposed: &[(Block, u32, InstId, bool)], inserted: &mut FxHashMap<Block, Vec<(InstId, u32)>>) -> bool {
        let cfg = self.cfg;
        let mut any = false;
        for &(user, l, i, early) in exposed {
            if has(&self.avail_in[user.0 as usize * self.words..], l) {
                continue;
            }
            let Some(b) = self.merge_above(user, l) else { continue };
            let preds = &cfg.preds[b];
            let Inst::Load(ty, ptr, off, mem) = self.f.insts[i].op else { unreachable!() };
            if !(early && b == user) && (ty.scalar() == Type::B1 || !mem.has(Mem::DEREF) && !self.ptrs.dereferenceable(self.f, ptr, off as i64, ty.bytes() as u64)) {
                continue;
            }
            let mut lacking = preds.iter().copied().filter(|p| !self.available_out(*p, l));
            let (Some(p), None) = (lacking.next(), lacking.next()) else { continue };
            let home = match self.f.values[ptr].def {
                Def::Inst(d, _) => self.homes[d.0 as usize],
                Def::Param(h, _) => h,
            };
            if cfg.dominates(b, p) || !cfg.dominates(home, p) || inserted.get(&p).is_some_and(|n| n.len() == MAX_INSERTED) {
                continue;
            }
            match self.f.blocks[p].term {
                Term::Jump(_) => {}
                Term::Invoke { ok, err, .. } if ok.block == b && err.block != b => {
                    if !self.crossing.contains(&p) {
                        self.crossing.push(p);
                    }
                    continue;
                }
                _ => continue,
            }
            let mem = if early && b == user { mem } else { speculative(mem) };
            let n = self.f.make_inst(Inst::Load(ty, ptr, off, mem), &[ty], self.f.spans[i]);
            inserted.entry(p).or_default().push((n, l));
            set(&mut self.made[p.0 as usize * self.words..], l);
            self.added.insert((p, l), Source::Value(self.f.insts[n].first));
            any = true;
        }
        any
    }
    fn merge_above(&self, user: Block, l: u32) -> Option<Block> {
        let cfg = self.cfg;
        let passes = |b: Block| !has(&self.killed[b.0 as usize * self.words..], l) && !has(&self.made[b.0 as usize * self.words..], l);
        let mut b = user;
        for _ in 0..MAX_CLIMB {
            let preds = &cfg.preds[b];
            if preds.len() > 1 && preds.iter().any(|p| self.available_out(*p, l)) {
                let hotter = self.f.blocks[user].cold && !self.f.blocks[b].cold;
                return (!hotter).then_some(b);
            }
            if preds.len() > MAX_REGION {
                return None;
            }
            let top = cfg.idom[b];
            let mut between = preds.to_vec();
            let mut next = 0;
            while next < between.len() {
                let x = between[next];
                next += 1;
                if !passes(x) || next > MAX_REGION {
                    return None;
                }
                if x != top {
                    between.extend(cfg.preds[x].iter().filter(|p| !between.contains(p)).copied().collect::<Vec<_>>());
                }
            }
            if top == b || b == Function::ENTRY {
                return None;
            }
            b = top;
        }
        None
    }
    fn known_at_end(&self, b: Block, l: u32) -> Option<Source> {
        let (from, to) = self.known_in[b.0 as usize];
        let list = &self.known[from as usize..to as usize];
        list.binary_search_by_key(&l, |k| k.0).ok().map(|at| list[at].1).or_else(|| self.added.get(&(b, l)).copied())
    }
    fn incoming(&mut self, b: Block, l: u32, params: &mut FxHashMap<(Block, u32), Value>, order: &mut Vec<(Block, u32)>) -> Source {
        let cfg = self.cfg;
        let mut b = b;
        loop {
            if let [p] = cfg.preds[b] {
                if let Some(s) = self.known_at_end(p, l) {
                    return s;
                }
                b = p;
                continue;
            }
            let ty = self.locs[l as usize].ty;
            let v = *params.entry((b, l)).or_insert_with(|| {
                order.push((b, l));
                self.f.add_param(b, ty)
            });
            return Source::Value(v);
        }
    }

    fn rewrite(&mut self, replaced: Vec<(InstId, Source)>, dropped: Vec<InstId>, inserted: FxHashMap<Block, Vec<(InstId, u32)>>, mut params: FxHashMap<(Block, u32), Value>, mut order: Vec<(Block, u32)>) {
        let cfg = self.cfg;
        let mut edges: FxHashMap<(Block, Block), Vec<(Type, Source)>> = FxHashMap::default();
        let mut k = 0;
        while k < order.len() {
            let (b, l) = order[k];
            k += 1;
            let ty = self.locs[l as usize].ty;
            let mut last = Block::NONE;
            for &p in &cfg.preds[b] {
                if p == last {
                    continue;
                }
                last = p;
                let src = match self.known_at_end(p, l) {
                    Some(s) => s,
                    None => self.incoming(p, l, &mut params, &mut order),
                };
                edges.entry((p, b)).or_default().push((ty, src));
            }
        }
        let mut gone = BitSet::new(self.f.insts.len());
        dropped.iter().for_each(|i| {
            gone.insert(i.0 as usize);
        });
        let mut swap: FxHashMap<InstId, Source> = FxHashMap::default();
        swap.extend(replaced);
        let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
        let mut e = Emitter::new(self.f);
        for &b in &cfg.rpo {
            let insts = std::mem::take(&mut e.f.blocks[b].insts);
            e.out = Vec::with_capacity(insts.len());
            for i in insts {
                if gone.contains(i.0 as usize) {
                    continue;
                }
                if let Some(s) = swap.get(&i) {
                    let first = e.f.insts[i].first;
                    e.span = e.f.spans[i];
                    let ty = e.f.ty(first);
                    let v = materialize(&mut e, *s, ty);
                    repl.insert(first, v);
                    continue;
                }
                e.out.push(i);
            }
            if let Some(l) = inserted.get(&b) {
                e.out.extend(l.iter().map(|i| i.0));
            }
            e.span = e.f.blocks[b].term_span;
            let mut added: Vec<(Block, Vec<Value>)> = vec![];
            let mut succ = vec![];
            e.f.successors(b, |t| succ.push(t.block));
            succ.dedup();
            for s in succ {
                if let Some(l) = edges.get(&(b, s)) {
                    if !added.iter().any(|a| a.0 == s) {
                        let vals = l.iter().map(|(ty, src)| materialize(&mut e, *src, *ty)).collect();
                        added.push((s, vals));
                    }
                }
            }
            if !added.is_empty() {
                append_args(e.f, b, |_, s| added.iter().find(|a| a.0 == s).map_or(vec![], |a| a.1.clone()));
            }
            let out = std::mem::take(&mut e.out);
            e.f.blocks[b].insts = out;
        }
        e.flush_leaves();
        rename(self.f, &cfg.rpo, &repl);
        for ev in &mut self.events {
            match *ev {
                Event::Load(_, i) if swap.contains_key(&i) => *ev = Event::Barrier,
                Event::Store(_, i) if gone.contains(i.0 as usize) => *ev = Event::Barrier,
                _ => {}
            }
        }
        for (b, l) in inserted {
            for (i, id) in l {
                let (s, n) = self.ranges[b.0 as usize];
                let copied: Vec<Event> = self.events[s as usize..n as usize].to_vec();
                let start = self.events.len() as u32;
                self.events.extend(copied);
                self.events.push(Event::Load(id, i));
                self.ranges[b.0 as usize] = (start, self.events.len() as u32);
            }
        }
    }

    fn dead_stores(&mut self) -> bool {
        let w = self.words;
        let cfg = self.cfg;
        let mut stores = false;
        for e in &self.events {
            stores |= matches!(e, Event::Store(..));
        }
        if !stores {
            return false;
        }
        let mut frame = vec![0u64; w];
        let mut private = vec![0u64; w];
        for (l, loc) in self.locs.iter().enumerate() {
            let root = self.ptrs.root(loc.place.ptr);
            if matches!(root, Root::Slot(_)) {
                set(&mut frame, l as u32);
                if self.ptrs.private(root) {
                    set(&mut private, l as u32);
                }
            }
        }
        let traps_return = self.ptrs.cx.opts.traps_return;
        let mut dead_in = vec![u64::MAX; self.f.blocks.len() * w];
        let mut state = vec![0u64; w];
        let out = |f: &Function, b: Block, dead_in: &[u64], state: &mut [u64]| {
            state.fill(u64::MAX);
            f.successors(b, |t| {
                for x in 0..w {
                    state[x] &= dead_in[t.block.0 as usize * w + x];
                }
            });
            match f.blocks[b].term {
                Term::Ret(_) | Term::Fail(_) => state.copy_from_slice(&frame),
                Term::TailCall(..) => state.copy_from_slice(&private),
                Term::Trap(_) if traps_return => state.copy_from_slice(&frame),
                _ => {}
            }
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in cfg.rpo.iter().rev() {
                out(self.f, b, &dead_in, &mut state);
                self.backward(b, &frame, &mut state, |_| {});
                let at = &mut dead_in[b.0 as usize * w..(b.0 as usize + 1) * w];
                if at != state {
                    at.copy_from_slice(&state);
                    changed = self.cyclic;
                }
            }
        }
        let mut gone = vec![];
        for &b in &cfg.rpo {
            out(self.f, b, &dead_in, &mut state);
            self.backward(b, &frame, &mut state, |i| gone.push(i));
        }
        let sunk = self.sink(&frame, &dead_in, &mut gone);
        if gone.is_empty() {
            return false;
        }
        let mut dead = BitSet::new(self.f.insts.len());
        gone.iter().for_each(|i| {
            dead.insert(i.0 as usize);
        });
        for &b in &cfg.rpo {
            self.f.blocks[b].insts.retain(|i| !dead.contains(i.0 as usize));
        }
        for (b, i) in sunk {
            self.f.blocks[b].insts.insert(0, i);
        }
        true
    }

    fn sink(&mut self, frame: &[u64], dead_in: &[u64], gone: &mut Vec<InstId>) -> Vec<(Block, InstId)> {
        let mut sunk = vec![];
        let mut touched = vec![0u64; self.words];
        for &b in &self.cfg.rpo {
            touched.fill(0);
            let (s, e) = self.ranges[b.0 as usize];
            for k in (s..e).rev() {
                let ev = self.events[k as usize];
                if let Event::Store(l, i) = ev {
                    if has(frame, l) && !has(&touched, l) && !gone.contains(&i) {
                        if let Some(users) = self.sole_users(b, l, dead_in) {
                            gone.push(i);
                            for u in users {
                                let copy = self.f.make_inst(self.f.insts[i].op, &[], self.f.spans[i]);
                                sunk.push((u, copy));
                            }
                        }
                    }
                }
                self.touch(ev, &mut touched);
            }
        }
        sunk
    }
    fn touch(&self, ev: Event, touched: &mut [u64]) {
        let rows = match ev {
            Event::Load(l, _) | Event::Store(l, _) => [self.overlap[l as usize]; 2],
            Event::Fill(w, ..) => [w; 2],
            Event::Copy(r, w, ..) | Event::Effect(r, w) => [r, w],
            Event::Barrier | Event::Trap => return,
        };
        for row in rows {
            touched.iter_mut().zip(self.bits(row)).for_each(|(t, o)| *t |= o);
        }
    }
    fn sole_users(&self, from: Block, l: u32, dead_in: &[u64]) -> Option<Vec<Block>> {
        let cfg = self.cfg;
        let mut passed = vec![from];
        let mut users = vec![];
        let mut skipped = false;
        let mut next = 0;
        while next < passed.len() {
            let x = passed[next];
            next += 1;
            let mut succ = vec![];
            self.f.successors(x, |t| succ.push(t.block));
            for s in succ {
                if has(&dead_in[s.0 as usize * self.words..], l) {
                    skipped = true;
                    continue;
                }
                if s == from || passed.len() > MAX_REGION {
                    return None;
                }
                if passed.contains(&s) || users.contains(&s) {
                    continue;
                }
                let mut origins: Vec<Block> = vec![];
                for p in &cfg.preds[s] {
                    if !origins.contains(p) {
                        origins.push(*p);
                    }
                    if origins.len() > MAX_REGION + 1 {
                        return None;
                    }
                }
                let (a, z) = self.ranges[s.0 as usize];
                let mut touched = vec![0u64; self.words];
                self.events[a as usize..z as usize].iter().for_each(|ev| self.touch(*ev, &mut touched));
                if has(&touched, l) { users.push(s) } else { passed.push(s) }
                if users.len() > 2 {
                    return None;
                }
            }
        }
        let entered = |b: &Block| cfg.preds[*b].iter().all(|p| passed.contains(p));
        (skipped && users.iter().all(entered) && passed[1..].iter().all(entered)).then_some(users)
    }

    fn backward(&self, b: Block, frame: &[u64], dead: &mut [u64], mut kill: impl FnMut(InstId)) {
        let (s, e) = self.ranges[b.0 as usize];
        let traps_return = self.ptrs.cx.opts.traps_return;
        for ev in self.events[s as usize..e as usize].iter().rev() {
            match *ev {
                Event::Store(l, i) => {
                    if has(dead, l) {
                        kill(i);
                        continue;
                    }
                    set(dead, l);
                    self.contained[l as usize].iter().for_each(|m| set(dead, *m));
                }
                Event::Load(l, _) => {
                    let over = self.bits(self.overlap[l as usize]);
                    dead.iter_mut().zip(over).for_each(|(d, o)| *d &= !o);
                    clear(dead, l);
                }
                Event::Effect(r, _) | Event::Copy(r, ..) => {
                    let over = self.bits(r);
                    dead.iter_mut().zip(over).for_each(|(d, o)| *d &= !o);
                }
                Event::Trap if traps_return => dead.iter_mut().zip(frame).for_each(|(d, f)| *d &= f),
                Event::Fill(..) | Event::Barrier | Event::Trap => {}
            }
        }
    }
}

fn materialize(e: &mut Emitter, s: Source, ty: Type) -> Value {
    match s {
        Source::Value(v) => e.coerce(v, ty),
        Source::Part(v, at) => e.extract_bytes(v, at, ty),
        Source::Byte(b) => {
            if ty == Type::B1 {
                return e.constant(ty, b as u64);
            }
            if ty.is_ptr() {
                let v = e.constant(Type::int_of_bytes(ty.bytes()), b as u64 * 0x0101_0101_0101_0101);
                return e.coerce(v, ty);
            }
            e.constant(ty, b as u64 * 0x0101_0101_0101_0101)
        }
    }
}

fn bits(row: &[u64]) -> impl Iterator<Item = u32> + '_ {
    row.iter().enumerate().flat_map(|(k, w)| {
        let mut w = *w;
        std::iter::from_fn(move || {
            (w != 0).then(|| {
                let b = w.trailing_zeros();
                w &= w - 1;
                k as u32 * 64 + b
            })
        })
    })
}
