use crate::alias::{Pointers, Root};
use crate::pm::{Body, Change, Pass};
use dream_base::{BitSet, IndexVec};
use dream_cpu::Arch;
use dream_ir::cfg::Cfg;
use dream_ir::*;

pub const SHARE_HOMES: Pass = Pass { name: "share-homes", run };

const MOST_SLOTS: usize = 4096;
const MOST_WORK: usize = 1 << 26;
const LARGEST_FOLLOWED: usize = 1024;

#[derive(Clone, Copy)]
enum Bytes {
    Known(u32, u32),
    Some,
}

#[derive(Clone, Copy)]
struct Touch {
    slot: usize,
    reads: bool,
    writes: Option<Bytes>,
}

struct Point {
    from: u32,
    to: u32,
}

struct Touches {
    all: Vec<Touch>,
    points: Vec<Point>,
    of_block: Vec<(u32, u32)>,
    pinned: BitSet,
}
impl Touches {
    fn points(&self, b: Block) -> &[Point] {
        let (from, to) = self.of_block[b.0 as usize];
        &self.points[from as usize..to as usize]
    }
    fn at(&self, p: &Point) -> &[Touch] {
        &self.all[p.from as usize..p.to as usize]
    }
    fn scan(f: &Function, cfg: &Cfg, ptrs: &Pointers) -> Touches {
        let n = f.slots.len();
        let mut t = Touches { all: vec![], points: vec![], of_block: vec![(0, 0); f.blocks.len()], pinned: BitSet::new(n) };
        (0..n).filter(|s| ptrs.is_captured(Root::Slot(Slot(*s as u32)))).for_each(|s| _ = t.pinned.insert(s));
        let slot = |v: Value| if let Root::Slot(s) = ptrs.root(v) { Some(s.0 as usize) } else { None };
        let bytes = |v: Value, off: i64, len: Option<u32>| {
            let from = ptrs.offset(v).and_then(|o| u32::try_from(o.checked_add(off)?).ok());
            from.zip(len).and_then(|(from, len)| Some(Bytes::Known(from, from.checked_add(len)?))).unwrap_or(Bytes::Some)
        };
        let length = |n: Value| f.as_iconst(n).and_then(|n| u32::try_from(n).ok());
        for &b in &cfg.rpo {
            let start = t.points.len() as u32;
            for &i in &f.blocks[b].insts {
                let from = t.all.len() as u32;
                let mut touch = |v: Value, reads: bool, writes: Option<Bytes>| {
                    if let Some(slot) = slot(v) {
                        t.all.push(Touch { slot, reads, writes });
                    }
                };
                match f.insts[i].op {
                    Inst::SlotAddr(..) | Inst::Addr { .. } | Inst::Valid(..) | Inst::Prefetch(_) => {}
                    Inst::Select(c, ..) if slot(c).is_none() => {}
                    Inst::Load(_, p, ..) | Inst::MaskLoad(_, _, p, ..) | Inst::AtomicLoad(_, p, _) => touch(p, true, None),
                    Inst::Store(v, p, off, _) => touch(p, false, Some(bytes(p, off as i64, Some(f.ty(v).bytes())))),
                    Inst::MaskStore(_, _, p, ..) => touch(p, true, Some(Bytes::Some)),
                    Inst::MemCopy(d, s, n, _) | Inst::MemMove(d, s, n, _) => {
                        touch(s, true, None);
                        touch(d, false, Some(bytes(d, 0, length(n))));
                    }
                    Inst::MemSet(d, _, n, _) => touch(d, false, Some(bytes(d, 0, length(n)))),
                    Inst::MemEq(x, y, _) | Inst::MemCmp(x, y, _) => {
                        touch(x, true, None);
                        touch(y, true, None);
                    }
                    Inst::Call(_, l) => f.vals[l].iter().for_each(|v| touch(*v, true, Some(Bytes::Some))),
                    op => f.operands(&op, |v| {
                        if let Some(s) = slot(v) {
                            t.pinned.insert(s);
                        }
                    }),
                }
                if t.all.len() as u32 > from {
                    t.points.push(Point { from, to: t.all.len() as u32 });
                }
            }
            let from = t.all.len() as u32;
            match f.blocks[b].term {
                Term::Invoke { args, .. } => {
                    for v in &f.vals[args] {
                        if let Some(slot) = slot(*v) {
                            t.all.push(Touch { slot, reads: true, writes: Some(Bytes::Some) });
                        }
                    }
                }
                term => f.term_operands(&term, |v| {
                    if let Some(s) = slot(v) {
                        t.pinned.insert(s);
                    }
                }),
            }
            if t.all.len() as u32 > from {
                t.points.push(Point { from, to: t.all.len() as u32 });
            }
            t.of_block[b.0 as usize] = (start, t.points.len() as u32);
        }
        t
    }
}

fn written_anywhere(f: &Function, t: &Touches) -> Vec<Option<BitSet>> {
    let mut all: Vec<Option<BitSet>> = f.slots.iter().map(|s| (s.size as usize <= LARGEST_FOLLOWED).then(|| BitSet::new(s.size as usize))).collect();
    for x in &t.all {
        match (x.writes, &mut all[x.slot]) {
            (Some(Bytes::Known(from, to)), Some(set)) if to <= f.slots[Slot(x.slot as u32)].size => (from..to).for_each(|k| _ = set.insert(k as usize)),
            (Some(_), any) => *any = None,
            _ => {}
        }
    }
    all
}

struct Ways {
    needed: Vec<BitSet>,
    made: Vec<BitSet>,
    new: Vec<Vec<usize>>,
}

fn flow(f: &Function, cfg: &Cfg, t: &Touches) -> Ways {
    let (n, blocks) = (f.slots.len(), f.blocks.len());
    let written = written_anywhere(f, t);
    let mut w = Ways { needed: vec![BitSet::new(n); blocks], made: vec![BitSet::new(n); blocks], new: vec![vec![]; blocks] };
    let (mut read, mut touched) = (vec![BitSet::new(n); blocks], vec![BitSet::new(n); blocks]);
    for &b in &cfg.rpo {
        let k = b.0 as usize;
        let mut begun: Vec<(usize, BitSet)> = vec![];
        for p in t.points(b) {
            for x in t.at(p) {
                touched[k].insert(x.slot);
                if read[k].contains(x.slot) || w.new[k].contains(&x.slot) {
                    continue;
                }
                let done = match (x.reads, x.writes, &written[x.slot]) {
                    (false, Some(Bytes::Known(from, to)), Some(all)) => {
                        let at = begun.iter().position(|s| s.0 == x.slot).unwrap_or_else(|| {
                            begun.push((x.slot, BitSet::new(0)));
                            begun.len() - 1
                        });
                        let have = &mut begun[at].1;
                        (from..to).for_each(|k| _ = have.insert(k as usize));
                        all.iter().all(|k| have.contains(k))
                    }
                    (false, ..) => false,
                    _ => {
                        read[k].insert(x.slot);
                        false
                    }
                };
                if done {
                    w.new[k].push(x.slot);
                }
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &cfg.rpo {
            let k = b.0 as usize;
            let mut made = touched[k].clone();
            cfg.preds[b].iter().for_each(|p| _ = made.union_with(&w.made[p.0 as usize]));
            changed |= w.made[k].union_with(&made);
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in cfg.rpo.iter().rev() {
            let k = b.0 as usize;
            let mut needed = needed_after(f, b, &w.needed, n);
            w.new[k].iter().for_each(|s| needed.remove(*s));
            needed.union_with(&read[k]);
            changed |= w.needed[k].union_with(&needed);
        }
    }
    w
}

fn needed_after(f: &Function, b: Block, needed: &[BitSet], n: usize) -> BitSet {
    let mut after = BitSet::new(n);
    f.successors(b, |s| _ = after.union_with(&needed[s.block.0 as usize]));
    after
}

fn conflicts(f: &Function, cfg: &Cfg, t: &Touches, w: &Ways) -> Vec<BitSet> {
    let n = f.slots.len();
    let mut meets = vec![BitSet::new(n); n];
    for &b in &cfg.rpo {
        let k = b.0 as usize;
        let points = t.points(b);
        let mut first: Vec<(usize, usize)> = vec![];
        for (at, p) in points.iter().enumerate() {
            for x in t.at(p) {
                if !first.iter().any(|s| s.0 == x.slot) {
                    first.push((x.slot, at));
                }
            }
        }
        let mut made_before = BitSet::new(n);
        cfg.preds[b].iter().for_each(|p| _ = made_before.union_with(&w.made[p.0 as usize]));
        let mut needed = needed_after(f, b, &w.needed, n);
        for (at, p) in points.iter().enumerate().rev() {
            let mut alive = BitSet::new(n);
            let is_made = |s: usize| made_before.contains(s) || first.iter().any(|x| x.0 == s && x.1 <= at);
            needed.iter().filter(|s| is_made(*s)).for_each(|s| _ = alive.insert(s));
            t.at(p).iter().for_each(|x| _ = alive.insert(x.slot));
            for x in t.at(p) {
                meets[x.slot].union_with(&alive);
            }
            for x in t.at(p) {
                if x.reads {
                    needed.insert(x.slot);
                } else if w.new[k].contains(&x.slot) && first.iter().any(|s| *s == (x.slot, at)) {
                    needed.remove(x.slot);
                }
            }
        }
    }
    for s in 0..n {
        for o in meets[s].clone().iter() {
            meets[o].insert(s);
        }
    }
    meets
}

struct Home {
    data: SlotData,
    meets: BitSet,
}

fn run(b: &mut Body) -> Change {
    let n = b.f.slots.len();
    if b.cx.opts.cpu.arch != Arch::Wasm32 || !(2..=MOST_SLOTS).contains(&n) {
        return Change::None;
    }
    let cfg = b.cfg();
    let ptrs = Pointers::compute(&b.f, &cfg, b.cx);
    let t = Touches::scan(&b.f, &cfg, &ptrs);
    if (t.points.len() + b.f.blocks.len()) * n > MOST_WORK {
        return Change::None;
    }
    let meets = conflicts(&b.f, &cfg, &t, &flow(&b.f, &cfg, &t));
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|s| {
        let d = b.f.slots[Slot(*s as u32)];
        std::cmp::Reverse((d.align_log2, d.size))
    });
    let mut homes: Vec<Home> = vec![];
    let (mut home_of, mut shared) = (vec![0; n], BitSet::new(n));
    for s in order {
        let data = b.f.slots[Slot(s as u32)];
        let is_free = |h: &Home| !t.pinned.contains(s) && !h.meets.contains(s);
        if let Some(k) = homes.iter().position(is_free) {
            let h = &mut homes[k];
            h.meets.union_with(&meets[s]);
            h.data.size = h.data.size.max(data.size);
            home_of[s] = k;
        } else {
            let mut own = meets[s].clone();
            if t.pinned.contains(s) {
                own.words = vec![!0; n.div_ceil(64)];
            }
            home_of[s] = homes.len();
            homes.push(Home { data, meets: own });
        }
    }
    let mut members = vec![0; homes.len()];
    home_of.iter().for_each(|h| members[*h] += 1);
    (0..n).filter(|s| members[home_of[*s]] > 1).for_each(|s| _ = shared.insert(s));
    let is_shared = |v: Value| matches!(ptrs.root(v), Root::Slot(s) if shared.contains(s.0 as usize));
    let forget = |m: &mut Mem| {
        m.alias = AliasId::NONE;
        m.flags &= !(Mem::INVARIANT | Mem::APART | Mem::AHEAD | Mem::HEADER);
    };
    for node in b.f.insts.iter_mut() {
        match &mut node.op {
            Inst::SlotAddr(s, _) => *s = Slot(home_of[s.0 as usize] as u32),
            Inst::Load(_, p, _, m) | Inst::Store(_, p, _, m) | Inst::MaskLoad(_, _, p, _, m) | Inst::MaskStore(_, _, p, _, m) if is_shared(*p) => forget(m),
            _ => {}
        }
    }
    b.f.slots = IndexVec::from_raw(homes.iter().map(|h| h.data).collect());
    Change::Insts
}
