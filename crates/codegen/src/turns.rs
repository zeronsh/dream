use crate::color::{Coloring, FixedUse, Groups, UNSET};
use crate::mir::*;
use crate::spill::{Frag, MEM, Plan};

const FARTHEST: usize = 48;
const PATIENCE: usize = 12;
const ROUNDS: usize = 2;
const EFFORT: usize = 256;
const SHARE: f32 = 1e-3;
const CLOSED: u32 = u32::MAX;

fn all_at(regs: &[u8], wanted: u8, mut found: impl FnMut(usize)) {
    const LOW: u64 = 0x7f7f_7f7f_7f7f_7f7f;
    let (eights, rest) = regs.as_chunks::<8>();
    let pattern = u64::from_le_bytes([wanted; 8]);
    for (k, eight) in eights.iter().enumerate() {
        let other = u64::from_le_bytes(*eight) ^ pattern;
        let mut same = !((other & LOW) + LOW | other | LOW);
        while same != 0 {
            found(8 * k + same.trailing_zeros() as usize / 8);
            same &= same - 1;
        }
    }
    for (k, r) in rest.iter().enumerate() {
        if *r == wanted {
            found(8 * eights.len() + k);
        }
    }
}

struct Room {
    first: u32,
    last: u32,
    start: u32,
    busy: Vec<u128>,
}

struct Turner<'a, M: Machine> {
    f: &'a MFunc<M>,
    p: &'a Plan,
    out: &'a mut Coloring,
    links: &'a Groups<(u32, f32)>,
    fixed: &'a [FixedUse],
    fixed_of: Groups<u32>,
    halves_lost: &'a [(u32, u128)],
    rooms: Vec<Room>,
    room_of: Vec<u32>,
    turned: Vec<bool>,
    changed: Vec<u32>,
    left: usize,
    trail: Vec<Turn>,
    pulled: Vec<(f32, u32, u8)>,
}

struct Turn {
    frag: u32,
    from: u8,
}

pub fn fewer<M: Machine>(f: &MFunc<M>, p: &Plan, out: &mut Coloring, links: &Groups<(u32, f32)>, fixed: &[FixedUse], halves_lost: &[(u32, u128)]) {
    let n = p.frags.len();
    let mut again = vec![true; n];
    let mut wishing = wishes(p, &out.reg, links, &again);
    if wishing.is_empty() {
        return;
    }
    let fixed_of = Groups::new(n, fixed.iter().enumerate().filter(|(_, x)| x.frag != MEM).map(|(k, x)| (x.frag, k as u32)));
    let mut t = Turner { f, p, out, links, fixed, fixed_of, halves_lost, rooms: vec![], room_of: vec![CLOSED; f.blocks.len()], turned: vec![false; n], changed: vec![], left: EFFORT * n, trail: vec![], pulled: vec![] };
    for _ in 0..ROUNDS {
        wishing.iter().for_each(|(_, i)| t.improve(*i));
        again.fill(false);
        for i in std::mem::take(&mut t.changed) {
            again[i as usize] = true;
            links.at(i).iter().for_each(|(j, _)| again[*j as usize] = true);
        }
        wishing = wishes(p, &t.out.reg, links, &again);
    }
    t.settle();
}

fn meet(p: &Plan, i: u32, j: u32) -> bool {
    let (x, y) = (&p.frags[i as usize], &p.frags[j as usize]);
    x.start < y.end && y.start < x.end
}

fn wishes(p: &Plan, reg: &[u8], links: &Groups<(u32, f32)>, among: &[bool]) -> Vec<(u32, u32)> {
    let apart = |i: u32| -> f32 {
        let r = reg[i as usize];
        links.at(i).iter().filter(|(j, _)| reg[*j as usize] != r && reg[*j as usize] < UNSET && !meet(p, i, *j)).map(|x| x.1).sum()
    };
    let some = (0..p.frags.len() as u32).filter(|i| among[*i as usize] && reg[*i as usize] < UNSET);
    let mut all: Vec<(u32, u32)> = some.map(|i| (apart(i), i)).filter(|x| x.0 > 0.0).map(|(w, i)| (!w.to_bits(), i)).collect();
    all.sort_unstable();
    all
}

impl<M: Machine> Turner<'_, M> {
    fn frag(&self, i: u32) -> &Frag {
        &self.p.frags[i as usize]
    }

    fn reg(&self, i: u32) -> u8 {
        self.out.reg[i as usize]
    }

    fn movable(&self, i: u32) -> bool {
        let x = self.frag(i);
        x.start < x.end && self.reg(i) < UNSET
    }

    fn open(&mut self, b: MBlock) -> usize {
        let known = self.room_of[b.0 as usize];
        if known != CLOSED {
            return known as usize;
        }
        let first = self.p.frags.partition_point(|x| x.block < b) as u32;
        let last = self.p.frags.partition_point(|x| x.block <= b) as u32;
        let insts = self.f.blocks[b].insts.clone();
        let start = 2 * insts.start;
        let mut busy = vec![0u128; 2 * insts.len()];
        for i in insts.clone() {
            busy[(2 * i + 1 - start) as usize] = self.f.clobbers(&self.f.insts[i as usize]).minus(M::HALF_SAVED).0;
        }
        let from = self.fixed.partition_point(|x| x.point < start);
        for x in self.fixed[from..].iter().take_while(|x| x.point < 2 * insts.end) {
            (x.point..x.point + x.points as u32).for_each(|q| busy[(q - start) as usize] |= 1 << x.reg);
        }
        for i in (first..last).filter(|i| !self.movable(*i)) {
            let x = self.frag(i);
            for q in x.start..x.end {
                busy[(q - start) as usize] |= 1 << self.out.at(i, q).0;
            }
        }
        self.left = self.left.saturating_sub(busy.len() + (last - first) as usize);
        self.room_of[b.0 as usize] = self.rooms.len() as u32;
        self.rooms.push(Room { first, last, start, busy });
        self.rooms.len() - 1
    }

    fn fits(&self, room: &Room, i: u32, to: u8) -> bool {
        let x = self.frag(i);
        let bit = 1u128 << to;
        if self.p.avail.inter(self.f.registers(x.v)).0 & bit == 0 {
            return false;
        }
        if self.f.kept().has(Reg(to)) && self.out.quiet.as_ref().is_some_and(|q| q[x.block.0 as usize]) {
            return false;
        }
        let own = |q: u32| self.fixed_of.at(i).iter().map(|k| &self.fixed[*k as usize]).any(|u| u.reg == to && (u.point..u.point + u.points as u32).contains(&q));
        if (x.start..x.end).any(|q| room.busy[(q - room.start) as usize] & bit != 0 && !own(q)) {
            return false;
        }
        let wide = self.f.is_wide(x.v) && self.f.class(x.v) != Class::Gpr;
        !wide || {
            let from = self.halves_lost.partition_point(|h| h.0 < x.start + 1);
            self.halves_lost[from..].iter().take_while(|h| h.0 < x.end).all(|h| h.1 & bit == 0)
        }
    }

    fn swap(&mut self, i: u32, to: u8, trail: &mut Vec<Turn>) -> bool {
        let room = self.open(self.frag(i).block);
        let from = self.reg(i);
        let (room, begun) = (&self.rooms[room], trail.len());
        trail.push(Turn { frag: i, from });
        let mut k = begun;
        while let Some(&Turn { frag: i, from: own }) = trail.get(k) {
            k += 1;
            let other = if own == from { to } else { from };
            if self.turned[i as usize] || !self.movable(i) || !self.fits(room, i, other) {
                trail.truncate(begun);
                return false;
            }
            let x = *self.frag(i);
            self.left = self.left.saturating_sub((room.last - room.first) as usize);
            all_at(&self.out.reg[room.first as usize..room.last as usize], other, |k| {
                let j = room.first + k as u32;
                let y = self.frag(j);
                if y.start < x.end && x.start < y.end && trail[begun..].iter().all(|t| t.frag != j) {
                    trail.push(Turn { frag: j, from: other });
                }
            });
        }
        true
    }

    fn turn(&mut self, turns: &[Turn], other: u8, pulled: &mut Vec<(f32, u32, u8)>) -> f32 {
        let mut gain = 0.0;
        for t in turns {
            let (from, to) = (t.from, t.from ^ other);
            self.left = self.left.saturating_sub(self.links.at(t.frag).len());
            for &(j, w) in self.links.at(t.frag).iter().filter(|x| x.0 != t.frag) {
                let r = self.reg(j);
                if r == from {
                    gain -= w;
                    if !self.turned[j as usize] {
                        pulled.push((w, j, from));
                    }
                } else if r == to {
                    gain += w;
                }
            }
            for x in self.fixed_of.at(t.frag).iter().map(|k| &self.fixed[*k as usize]) {
                gain += if x.reg == to { x.weight } else if x.reg == from { -x.weight } else { 0.0 };
            }
            self.out.reg[t.frag as usize] = to;
            self.turned[t.frag as usize] = true;
        }
        gain
    }

    fn improve(&mut self, i: u32) {
        if self.left == 0 || !self.movable(i) {
            return;
        }
        self.left = self.left.saturating_sub(self.links.at(i).len());
        let mut wanted: Vec<(f32, u8)> = vec![];
        for &(j, w) in self.links.at(i) {
            let r = self.reg(j);
            if r < UNSET && r != self.reg(i) && !meet(self.p, i, j) {
                match wanted.iter_mut().find(|x| x.1 == r) {
                    Some(x) => x.0 += w,
                    None => wanted.push((w, r)),
                }
            }
        }
        wanted.sort_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        wanted.into_iter().any(|(w, to)| self.left > 0 && self.follow(i, to, w));
    }

    fn follow(&mut self, i: u32, to: u8, wanted: f32) -> bool {
        let (mut trail, mut pulled) = (std::mem::take(&mut self.trail), std::mem::take(&mut self.pulled));
        let (mut gain, mut best, mut tries) = (0.0f32, (wanted * SHARE, 0), 0);
        let both = self.reg(i) ^ to;
        let mut next = Some(i);
        while let Some(i) = next {
            tries += 1;
            let done = trail.len();
            if self.swap(i, self.reg(i) ^ both, &mut trail) {
                gain += self.turn(&trail[done..], both, &mut pulled);
                if gain > best.0 {
                    best = (gain, trail.len());
                }
            }
            if trail.len().max(tries) > FARTHEST.min(best.1 + PATIENCE) || self.left == 0 {
                break;
            }
            self.left = self.left.saturating_sub(2 * pulled.len());
            let (mut strongest, mut kept): (Option<(usize, f32)>, usize) = (None, 0);
            pulled.retain(|&(w, j, from)| {
                let stays = !self.turned[j as usize] && self.reg(j) == from;
                if stays {
                    if strongest.is_none_or(|s| w.total_cmp(&s.1).is_gt()) {
                        strongest = Some((kept, w));
                    }
                    kept += 1;
                }
                stays
            });
            next = strongest.map(|s| pulled.remove(s.0)).filter(|x| self.movable(x.1)).map(|x| x.1);
        }
        for t in &trail {
            self.turned[t.frag as usize] = false;
        }
        for t in trail.drain(best.1..) {
            self.out.reg[t.frag as usize] = t.from;
        }
        self.changed.extend(trail.iter().map(|t| t.frag));
        trail.clear();
        pulled.clear();
        (self.trail, self.pulled) = (trail, pulled);
        best.1 > 0
    }

    fn settle(&mut self) {
        for room in std::mem::take(&mut self.rooms) {
            let at = room.start as usize;
            self.out.occ[at..at + room.busy.len()].copy_from_slice(&room.busy);
            for i in room.first..room.last {
                let x = *self.frag(i);
                if self.movable(i) {
                    let bit = 1 << self.reg(i);
                    self.out.occ[x.start as usize..x.end as usize].iter_mut().for_each(|o| *o |= bit);
                }
            }
        }
    }
}
