use crate::machine::Word;
use crate::color::{Coloring, FixedUse, Groups, Piece, SPLIT, UNSET};
use crate::mir::*;
use crate::spill::{Frag, MEM, Plan};
use dream_cpu::Cpu;

const SHARE: f32 = 1e-3;
const TO_SAVE: f32 = 2.0;
const PATIENCE: usize = 1000;
const ROUNDS: usize = 2;
const EFFORT: usize = 256;
const STEPS: usize = 128;
const LOWEST: i32 = 2 * (127 - 20);
const CLOSED: u32 = u32::MAX;
const LINKS: usize = 96;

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

struct Room<W> {
    first: u32,
    last: u32,
    start: u32,
    busy: Vec<W>,
}

struct Turner<'a, M: Machine> {
    f: &'a MFunc<M>,
    p: &'a Plan,
    out: &'a mut Coloring<M>,
    links: &'a Groups<(u32, f32)>,
    fixed: &'a [FixedUse],
    fixed_of: Groups<u32>,
    halves_lost: &'a [(u32, M::Word)],
    rooms: Vec<Room<M::Word>>,
    room_of: Vec<u32>,
    turned: Vec<bool>,
    changed: Vec<u32>,
    left: usize,
    trail: Vec<Turn>,
    pull: Vec<f32>,
    pulled: Pulled,
    hope: f32,
    vain: Vec<M::Word>,
    closed: Vec<M::Word>,
    seen: Vec<u32>,
    looks: u32,
    to_save: M::Word,
    wanted: Vec<(f32, u8)>,
}

struct Pulled {
    waits: [u64; 2],
    last: [u32; STEPS],
    all: Vec<(u32, u32)>,
}

fn step(w: f32) -> u32 {
    ((w.to_bits() >> 22) as i32 - LOWEST).clamp(0, STEPS as i32 - 1) as u32
}

impl Pulled {
    fn push(&mut self, step: u32, frag: u32) {
        let (waits, bit) = (&mut self.waits[step as usize / 64], 1 << (step % 64));
        let before = if *waits & bit != 0 { self.last[step as usize] } else { CLOSED };
        *waits |= bit;
        self.last[step as usize] = self.all.len() as u32;
        self.all.push((frag, before));
    }

    fn pop(&mut self) -> Option<(u32, u32)> {
        let word = (self.waits[1] != 0) as usize;
        let step = 64 * word as u32 + self.waits[word].checked_ilog2()?;
        let (frag, before) = self.all[self.last[step as usize] as usize];
        self.last[step as usize] = before;
        if before == CLOSED {
            self.waits[word] ^= 1 << (step % 64);
        }
        Some((step, frag))
    }
}

struct Turn {
    frag: u32,
    from: u8,
}

pub fn fewer<M: Machine>(f: &MFunc<M>, p: &Plan, out: &mut Coloring<M>, links: &Groups<(u32, f32)>, fixed: &[FixedUse], halves_lost: &[(u32, M::Word)], cpu: &Cpu) {
    let n = p.frags.len();
    let mut again = vec![true; n];
    let fixed_of = Groups::new(n, fixed.iter().enumerate().filter(|(_, x)| x.frag != MEM).map(|(k, x)| (x.frag, k as u32)));
    let mut wishing = wishes(p, &out.reg, links, (fixed, &fixed_of), &again);
    let chains = if M::COPIES_WAIT { chains(f, p, cpu) } else { vec![] };
    if wishing.is_empty() && chains.is_empty() {
        return;
    }
    let to_save = M::Word::of(f.kept().minus(out.used));
    let mut t = Turner { f, p, out, links, fixed, fixed_of, halves_lost, rooms: vec![], room_of: vec![CLOSED; f.blocks.len()], turned: vec![false; n], changed: vec![], left: EFFORT * n, trail: vec![], pull: vec![0.0; n], pulled: Pulled { waits: [0; 2], last: [0; STEPS], all: vec![] }, hope: 0.0, vain: vec![M::Word::NONE; n], closed: vec![M::Word::NONE; n], seen: vec![0; n], looks: 0, to_save, wanted: vec![] };
    for _ in 0..ROUNDS {
        wishing.iter().for_each(|(_, i)| t.improve(*i));
        again.fill(false);
        t.vain.fill(M::Word::NONE);
        for i in std::mem::take(&mut t.changed) {
            again[i as usize] = true;
            links.at(i).iter().for_each(|(j, _)| again[*j as usize] = true);
        }
        wishing = wishes(p, &t.out.reg, links, (fixed, &t.fixed_of), &again);
    }
    t.left = LINKS * chains.len() * EFFORT;
    chains.into_iter().for_each(|(i, x, d)| t.go_on(i, x, d));
    t.settle();
}

fn chains<M: Machine>(f: &MFunc<M>, p: &Plan, cpu: &Cpu) -> Vec<(u32, u32, u32)> {
    let mut all = vec![];
    let mut after: Vec<u32> = vec![];
    for d in f.blocks.iter().filter(|d| d.depth > 0) {
        let changes = |i: &u32| {
            let ops = f.opnds(&f.insts[*i as usize]);
            ops.first().is_some_and(|o| o.con == Con::Tied && o.arg == 1 && f.class(o.v) == Class::Vec)
        };
        if d.insts.clone().filter(changes).nth(1).is_none() {
            continue;
        }
        after.resize(p.frags.len(), 0);
        let from = all.len();
        for i in d.insts.clone().rev() {
            let ins = &f.insts[i as usize];
            let (defs, uses) = p.op_frag[ins.range()].split_at(ins.ndefs as usize);
            let own = M::latency(ins, cpu) + defs.iter().filter(|x| **x != MEM).map(|x| after[*x as usize]).max().unwrap_or(0);
            if changes(&i) && defs[0] != MEM && uses[0] != MEM && own >= after[uses[0] as usize] && after[uses[0] as usize] > 0 {
                all.push((i, uses[0], defs[0]));
            }
            uses.iter().filter(|x| **x != MEM).for_each(|x| after[*x as usize] = after[*x as usize].max(own));
        }
        all[from..].reverse();
    }
    all
}

fn meet(p: &Plan, i: u32, j: u32) -> bool {
    let (x, y) = (&p.frags[i as usize], &p.frags[j as usize]);
    x.start < y.end && y.start < x.end
}

fn wishes(p: &Plan, reg: &[u8], links: &Groups<(u32, f32)>, (fixed, fixed_of): (&[FixedUse], &Groups<u32>), among: &[bool]) -> Vec<(u32, u32)> {
    let apart = |i: u32| -> f32 {
        let r = reg[i as usize];
        let of_links: f32 = links.at(i).iter().filter(|(j, _)| reg[*j as usize] != r && reg[*j as usize] < UNSET && !meet(p, i, *j)).map(|x| x.1).sum();
        of_links + fixed_of.at(i).iter().map(|k| &fixed[*k as usize]).filter(|x| x.reg != r).map(|x| x.weight).sum::<f32>()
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
        let mut busy = vec![M::Word::NONE; 2 * insts.len()];
        for i in insts.clone() {
            busy[(2 * i + 1 - start) as usize] = M::Word::of(self.f.clobbers(&self.f.insts[i as usize]).minus(M::HALF_SAVED));
        }
        let from = self.fixed.partition_point(|x| x.point < start);
        for x in self.fixed[from..].iter().take_while(|x| x.point < 2 * insts.end) {
            (x.point..x.point + x.points as u32).for_each(|q| busy[(q - start) as usize] |= M::Word::one(x.reg));
        }
        for i in (first..last).filter(|i| !self.movable(*i)) {
            let x = self.frag(i);
            for q in x.start..x.end {
                busy[(q - start) as usize] |= M::Word::one(self.out.at(i, q).0);
            }
        }
        self.left = self.left.saturating_sub(busy.len() + (last - first) as usize);
        self.room_of[b.0 as usize] = self.rooms.len() as u32;
        self.rooms.push(Room { first, last, start, busy });
        self.close(self.rooms.len() - 1);
        self.rooms.len() - 1
    }

    fn close(&mut self, room: usize) {
        let room = &self.rooms[room];
        let quiet = self.out.quiet.as_ref().is_some_and(|q| room.first < room.last && q[self.frag(room.first).block.0 as usize]);
        let kept = if quiet { M::Word::of(self.f.kept()) } else { M::Word::NONE };
        let avail = M::Word::of(self.p.avail);
        for i in room.first..room.last {
            if !self.movable(i) {
                self.closed[i as usize] = M::Word::ALL;
                continue;
            }
            let x = self.frag(i);
            let mut closed = !(avail & M::Word::of(self.f.registers(x.v)));
            if quiet {
                closed |= kept & !M::Word::of(self.f.arrives(x.v));
            }
            let own = self.fixed_of.at(i);
            let busy = &room.busy[(x.start - room.start) as usize..(x.end - room.start) as usize];
            if own.is_empty() {
                closed |= busy.iter().fold(M::Word::NONE, |all, b| all | *b);
            } else {
                for (q, b) in (x.start..x.end).zip(busy) {
                    let of_it = own.iter().map(|k| &self.fixed[*k as usize]).filter(|u| (u.point..u.point + u.points as u32).contains(&q));
                    closed |= *b & !of_it.fold(M::Word::NONE, |all, u| all | M::Word::one(u.reg));
                }
            }
            if self.f.is_wide(x.v) && self.f.class(x.v) != Class::Gpr {
                let from = self.halves_lost.partition_point(|h| h.0 < x.start + 1);
                closed |= self.halves_lost[from..].iter().take_while(|h| h.0 < x.end).fold(M::Word::NONE, |all, h| all | h.1);
            }
            self.closed[i as usize] = closed;
        }
    }

    fn fits(&self, i: u32, to: u8) -> bool {
        !self.closed[i as usize].has(to)
    }

    fn swap(&mut self, i: u32, to: u8, trail: &mut Vec<Turn>) -> bool {
        let room = self.open(self.frag(i).block);
        let from = self.reg(i);
        self.looks += 1;
        self.seen[i as usize] = self.looks;
        let (room, begun) = (&self.rooms[room], trail.len());
        trail.push(Turn { frag: i, from });
        let mut k = begun;
        while let Some(&Turn { frag: i, from: own }) = trail.get(k) {
            k += 1;
            let other = if own == from { to } else { from };
            if self.turned[i as usize] || !self.fits(i, other) {
                trail.truncate(begun);
                return false;
            }
            let x = *self.frag(i);
            self.left = self.left.saturating_sub((room.last - room.first) as usize);
            let (p, seen, looks) = (self.p, &mut self.seen, self.looks);
            all_at(&self.out.reg[room.first as usize..room.last as usize], other, |k| {
                let j = room.first + k as u32;
                let y = &p.frags[j as usize];
                if y.start < x.end && x.start < y.end && seen[j as usize] != looks {
                    seen[j as usize] = looks;
                    trail.push(Turn { frag: j, from: other });
                }
            });
        }
        true
    }

    fn turn(&mut self, turns: &[Turn], other: u8) -> f32 {
        let mut gain = 0.0;
        for t in turns {
            let (from, to) = (t.from, t.from ^ other);
            self.left = self.left.saturating_sub(self.links.at(t.frag).len());
            for &(j, w) in self.links.at(t.frag).iter().filter(|x| x.0 != t.frag) {
                let r = self.reg(j);
                if r == from {
                    gain -= w;
                    if !self.turned[j as usize] {
                        let pull = &mut self.pull[j as usize];
                        let before = *pull;
                        *pull += w;
                        self.hope += w;
                        if before == 0.0 || step(before) != step(*pull) {
                            self.pulled.push(step(*pull), j);
                        }
                    }
                } else if r == to {
                    gain += w;
                }
            }
            for x in self.fixed_of.at(t.frag).iter().map(|k| &self.fixed[*k as usize]) {
                gain += if x.reg == to { x.weight } else if x.reg == from { -x.weight } else { 0.0 };
            }
            if self.to_save.has(to) && !self.f.arrives_in(self.frag(t.frag).v, Reg(to)) {
                gain -= TO_SAVE;
            }
            self.out.reg[t.frag as usize] = to;
            self.turned[t.frag as usize] = true;
            self.hope -= std::mem::take(&mut self.pull[t.frag as usize]);
        }
        gain
    }

    fn improve(&mut self, i: u32) {
        if self.left == 0 || !self.movable(i) {
            return;
        }
        self.left = self.left.saturating_sub(self.links.at(i).len());
        let mut wanted = std::mem::take(&mut self.wanted);
        wanted.clear();
        for &(j, w) in self.links.at(i) {
            let r = self.reg(j);
            if r < UNSET && r != self.reg(i) && !meet(self.p, i, j) {
                match wanted.iter_mut().find(|x| x.1 == r) {
                    Some(x) => x.0 += w,
                    None => wanted.push((w, r)),
                }
            }
        }
        for x in self.fixed_of.at(i).iter().map(|k| &self.fixed[*k as usize]).filter(|x| x.reg != self.out.reg[i as usize]) {
            match wanted.iter_mut().find(|y| y.1 == x.reg) {
                Some(y) => y.0 += x.weight,
                None => wanted.push((x.weight, x.reg)),
            }
        }
        wanted.sort_by(|a, b| b.0.total_cmp(&a.0).then(a.1.cmp(&b.1)));
        for &(w, to) in &wanted {
            let vain = self.vain[i as usize].has(self.reg(i) ^ to);
            if self.left == 0 || !vain && self.follow(i, to, w) {
                break;
            }
        }
        self.wanted = wanted;
    }

    fn follow(&mut self, i: u32, to: u8, wanted: f32) -> bool {
        let mut trail = std::mem::take(&mut self.trail);
        let (mut gain, mut best, mut tries) = (0.0f32, (wanted * SHARE, 0), 0);
        let both = self.reg(i) ^ to;
        let mut next = Some(i);
        while let Some(i) = next {
            tries += 1;
            let done = trail.len();
            if self.swap(i, self.reg(i) ^ both, &mut trail) {
                gain += self.turn(&trail[done..], both);
                if gain > best.0 {
                    best = (gain, trail.len());
                }
            }
            if trail.len().max(tries) > best.1 + PATIENCE || self.left == 0 {
                break;
            }
            if gain + self.hope <= best.0 {
                break;
            }
            next = None;
            while next.is_none() && let Some((s, j)) = self.pulled.pop() {
                let pull = &mut self.pull[j as usize];
                if *pull > 0.0 && step(*pull) == s {
                    self.hope -= std::mem::take(pull);
                    next = Some(j).filter(|j| self.movable(*j));
                }
            }
        }
        self.pulled.all.drain(..).for_each(|x| self.pull[x.0 as usize] = 0.0);
        self.pulled.waits = [0; 2];
        self.hope = 0.0;
        for t in &trail {
            self.turned[t.frag as usize] = false;
        }
        if best.1 == 0 {
            trail.iter().for_each(|t| self.vain[t.frag as usize] |= M::Word::one(both));
        }
        for t in trail.drain(best.1..) {
            self.out.reg[t.frag as usize] = t.from;
        }
        self.changed.extend(trail.iter().map(|t| t.frag));
        trail.clear();
        self.trail = trail;
        best.1 > 0
    }

    fn go_on(&mut self, i: u32, x: u32, d: u32) {
        let (at, whole) = (2 * i + 1, *self.frag(x));
        let (a, b) = (self.reg(x), self.reg(d));
        if self.left == 0 || !self.movable(x) || !self.movable(d) || a == b || whole.start >= at - 1 || whole.end <= at || !(at - 1..=at).contains(&self.frag(d).start) || !self.fixed_of.at(x).is_empty() {
            return;
        }
        let known = self.open(whole.block);
        let room = &self.rooms[known];
        let leaves = |j: u32| self.p.exit[whole.block.0 as usize].iter().any(|e| e.1 == j);
        let free = |q: u32| (room.busy[(q - room.start) as usize] & (M::Word::one(a) | M::Word::one(b))).is_none();
        let mut moved = vec![(x, a, at, whole.end), (d, b, at, self.frag(d).end)];
        let mut k = 0;
        while let Some(&(j, own, start, end)) = moved.get(k) {
            k += 1;
            let other = a ^ b ^ own;
            if leaves(j) || k > LINKS || j != x && (!self.movable(j) || j != d && self.frag(j).start < at || !self.fits(j, other)) {
                return;
            }
            self.left = self.left.saturating_sub((room.last - room.first) as usize);
            all_at(&self.out.reg[room.first as usize..room.last as usize], other, |k| {
                let j = room.first + k as u32;
                let y = self.frag(j);
                if y.start < end && start < y.end && moved.iter().all(|m| m.0 != j) {
                    moved.push((j, other, y.start, y.end));
                }
            });
        }
        let taken = (room.first..room.last).any(|j| j != d && self.reg(j) == b && self.movable(j) && (self.frag(j).start..self.frag(j).end).contains(&(at - 1)));
        let lost = self.halves_lost.iter().any(|h| (at..whole.end).contains(&h.0) && h.1.has(b));
        if taken || lost || !(at - 1..whole.end).all(free) {
            return;
        }
        for (j, own, ..) in &moved[1..] {
            self.out.reg[*j as usize] = a ^ b ^ own;
        }
        self.out.reg[x as usize] = SPLIT;
        let place = self.out.pieces.partition_point(|p| p.frag < x);
        self.out.pieces.splice(place..place, [Piece { frag: x, start: whole.start, end: at, reg: Reg(a) }, Piece { frag: x, start: at, end: whole.end, reg: Reg(b) }]);
        let room = &mut self.rooms[known];
        for q in whole.start..whole.end {
            room.busy[(q - room.start) as usize] |= M::Word::one(if q < at { a } else { b });
        }
        room.busy[(at - 1 - room.start) as usize] |= M::Word::one(b);
        self.close(known);
    }

    fn settle(&mut self) {
        for room in std::mem::take(&mut self.rooms) {
            let at = room.start as usize;
            self.out.occ[at..at + room.busy.len()].copy_from_slice(&room.busy);
            for i in room.first..room.last {
                let x = *self.frag(i);
                if self.movable(i) {
                    let bit = M::Word::one(self.reg(i));
                    self.out.occ[x.start as usize..x.end as usize].iter_mut().for_each(|o| *o |= bit);
                }
            }
        }
    }
}
