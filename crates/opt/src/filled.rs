use crate::edit::Emitter;
use dream_ir::*;

const NOISE: u64 = 0xa5c3_96e1_5af0_7b2d;
const MOST_NOISE: u32 = 512;
const MOST_FOLLOWED: u32 = 256;

#[derive(Clone, Copy)]
enum At {
    Place(Slot, i64),
    Somewhere(Slot),
}

#[derive(Clone, Copy, PartialEq)]
enum How {
    Read,
    Write,
    Copy,
}

struct Touch {
    slot: Slot,
    lo: u32,
    hi: u32,
    how: How,
}

struct Bytes {
    size: u32,
    followed: bool,
    first: usize,
}

#[derive(Clone, PartialEq)]
struct Bits(Vec<u64>);

impl Bits {
    fn all(count: usize, on: bool) -> Bits {
        Bits(vec![if on { u64::MAX } else { 0 }; count.div_ceil(64)])
    }
    fn set(&mut self, mut range: std::ops::Range<usize>) {
        while range.start < range.end {
            let (word, from) = (range.start / 64, range.start % 64);
            let len = (64 - from).min(range.end - range.start);
            self.0[word] |= u64::MAX >> (64 - len) << from;
            range.start += len;
        }
    }
    fn has(&self, k: usize) -> bool {
        self.0[k / 64] >> (k % 64) & 1 == 1
    }
}

pub struct Filled {
    slots: Vec<Bytes>,
    written: Bits,
    read: Bits,
    unsure: Bits,
}

impl Filled {
    pub fn of(f: &Function) -> Filled {
        let mut slots: Vec<Bytes> = vec![];
        let mut count = 0;
        for s in &f.slots.raw {
            let followed = !s.lent && s.size <= MOST_FOLLOWED;
            slots.push(Bytes { size: s.size, followed, first: count });
            count += if followed { s.size as usize } else { 0 };
        }
        let mut found = Filled { slots, written: Bits::all(count, false), read: Bits::all(count, false), unsure: Bits::all(count, false) };
        if count == 0 {
            return found;
        }
        let cfg = cfg::Cfg::compute(f);
        let touches = found.touches(f, &cfg);
        let mut ends: Vec<Option<Bits>> = vec![None; f.blocks.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &cfg.rpo {
                let mut now = found.at_the_begin_of(&cfg, b, &ends, count);
                for t in touches[b.0 as usize].iter().filter(|t| t.how == How::Write) {
                    now.set(found.bytes(t));
                }
                if ends[b.0 as usize].as_ref() != Some(&now) {
                    ends[b.0 as usize] = Some(now);
                    changed = true;
                }
            }
        }
        for &b in &cfg.rpo {
            let mut now = found.at_the_begin_of(&cfg, b, &ends, count);
            for t in &touches[b.0 as usize] {
                let bytes = found.bytes(t);
                if t.how == How::Read {
                    for k in bytes.clone().filter(|k| !now.has(*k)) {
                        found.unsure.set(k..k + 1);
                    }
                    found.read.set(bytes);
                    continue;
                }
                if t.how == How::Write {
                    now.set(bytes.clone());
                }
                found.written.set(bytes);
            }
        }
        found
    }

    fn at_the_begin_of(&self, cfg: &cfg::Cfg, b: Block, ends: &[Option<Bits>], count: usize) -> Bits {
        if b == Function::ENTRY {
            return Bits::all(count, false);
        }
        let mut now = Bits::all(count, true);
        for end in cfg.preds[b].iter().filter_map(|p| ends[p.0 as usize].as_ref()) {
            now.0.iter_mut().zip(&end.0).for_each(|(n, e)| *n &= e);
        }
        now
    }

    fn bytes(&self, t: &Touch) -> std::ops::Range<usize> {
        let first = self.slots[t.slot.0 as usize].first;
        if self.slots[t.slot.0 as usize].followed { first + t.lo as usize..first + t.hi as usize } else { 0..0 }
    }

    fn touches(&mut self, f: &Function, cfg: &cfg::Cfg) -> Vec<Vec<Touch>> {
        let slots = &mut self.slots;
        let mut touches: Vec<Vec<Touch>> = f.blocks.iter().map(|_| vec![]).collect();
        let mut at: Vec<Option<At>> = vec![None; f.values.len()];
        let mut is_used = vec![false; f.values.len()];
        for &b in &cfg.rpo {
            f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| is_used[v.0 as usize] = true));
            f.term_operands(&f.blocks[b].term, |v| is_used[v.0 as usize] = true);
        }
        for &b in &cfg.rpo {
            for i in &f.blocks[b].insts {
                let node = &f.insts[*i];
                let of = |v: Value| if v.is_some() { at[v.0 as usize] } else { None };
                let mut touch = |p: Value, off: i64, len: Option<i64>, how: How| match (of(p), len) {
                    (Some(At::Place(slot, o)), Some(len)) => {
                        let size = slots[slot.0 as usize].size as i64;
                        let (lo, hi) = ((o + off).clamp(0, size) as u32, (o + off + len).clamp(0, size) as u32);
                        if lo < hi {
                            touches[b.0 as usize].push(Touch { slot, lo, hi, how });
                        }
                    }
                    (Some(At::Place(s, _) | At::Somewhere(s)), _) if how != How::Read => slots[s.0 as usize].followed = false,
                    _ => {}
                };
                let mut made = None;
                match node.op {
                    Inst::SlotAddr(s, o) => made = Some(At::Place(s, o as i64)),
                    Inst::Addr { base, index, disp, .. } => {
                        made = match of(base) {
                            Some(At::Place(s, o)) if index.is_none() => Some(At::Place(s, o + disp as i64)),
                            Some(At::Place(s, _) | At::Somewhere(s)) => Some(At::Somewhere(s)),
                            None => None,
                        }
                    }
                    Inst::Load(_, _, _, m) if m.has(Mem::AHEAD) || !m.has(Mem::VOLATILE) && !is_used[node.first.0 as usize] => {}
                    Inst::Load(ty, p, off, _) => touch(p, off as i64, Some(ty.bytes() as i64), How::Read),
                    Inst::Store(v, p, off, _) => {
                        touch(p, off as i64, Some(f.ty(v).bytes() as i64), How::Write);
                        if let Some(At::Place(s, _) | At::Somewhere(s)) = of(v) {
                            slots[s.0 as usize].followed = false;
                        }
                    }
                    Inst::MemCopy(d, _, n, _) | Inst::MemMove(d, _, n, _) => touch(d, 0, f.as_iconst(n), How::Copy),
                    Inst::MemSet(d, _, n, _) => touch(d, 0, f.as_iconst(n), How::Write),
                    _ => f.operands(&node.op, |v| {
                        if let Some(At::Place(s, _) | At::Somewhere(s)) = of(v) {
                            slots[s.0 as usize].followed = false;
                        }
                    }),
                }
                if made.is_some() {
                    at[node.first.0 as usize] = made;
                }
            }
            f.term_operands(&f.blocks[b].term, |v| {
                if let Some(At::Place(s, _) | At::Somewhere(s)) = at[v.0 as usize] {
                    slots[s.0 as usize].followed = false;
                }
            });
        }
        touches
    }

    pub fn is_lost_in(&self, after: &Filled) -> Option<(Slot, usize)> {
        if self.slots.len() != after.slots.len() || self.slots.iter().zip(&after.slots).any(|(a, b)| a.size != b.size) {
            return None;
        }
        self.slots.iter().zip(&after.slots).enumerate().filter(|(_, (a, b))| a.followed && b.followed).find_map(|(s, (a, b))| {
            let is_lost = |k: &usize| self.read.has(a.first + k) && !self.unsure.has(a.first + k) && after.read.has(b.first + k) && !after.written.has(b.first + k);
            Some((Slot(s as u32), (0..a.size as usize).find(is_lost)?))
        })
    }
}

pub fn fill_with_noise(f: &mut Function) {
    if f.sig.conv == Conv::Interrupt {
        return;
    }
    let slots: Vec<(Slot, u32)> = f.slots.iter_enumerated().filter(|(_, s)| !s.lent).map(|(s, d)| (s, d.size.min(MOST_NOISE))).collect();
    let mut e = Emitter::new(f);
    for (s, size) in slots {
        let p = e.emit(Inst::SlotAddr(s, 0));
        let mut at = 0;
        while at < size {
            let len = [8, 4, 2, 1].into_iter().find(|n| at + n <= size).unwrap();
            let v = e.constant(Type::int_of_bytes(len), NOISE.rotate_left(at + 7 * s.0));
            e.emit(Inst::Store(v, p, at as i32, Mem::align(1)));
            at += len;
        }
    }
    let made = std::mem::take(&mut e.out);
    e.f.blocks[Function::ENTRY].insts.splice(0..0, made);
    e.flush_leaves();
}
