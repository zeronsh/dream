use crate::flow::Flow;
use crate::machine::Bits;
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step, Tie, tie};
use dream_base::FxHashSet;

const NOBODY: u32 = u32::MAX;
const REMAT: u32 = 1 << 31;
const REGISTERS: u32 = Bits::BITS;
const NOWHERE: u32 = u32::MAX;
const TWICE: u32 = u32::MAX - 1;

type Need = (u32, u32);

struct Needs<'a, M: Machine> {
    f: &'a MFunc<M>,
    a: &'a Allocation,
    remat_bytes: Vec<u8>,
    wanted: Vec<u32>,
    some: Vec<Bits>,
    others: Vec<Need>,
    places: Vec<u32>,
    entry: Vec<(u32, u32)>,
    needs: Vec<Need>,
    written: Vec<Bits>,
    words: usize,
    first_home: u32,
    given: Vec<(u32, u32)>,
    defined: Vec<u32>,
    brought: Vec<u32>,
    turns: Vec<Turn>,
    turn_of: Vec<u32>,
}

struct Turn {
    first: u32,
    last: u32,
    changed: Vec<Bits>,
}

pub fn check<M: Machine>(f: &MFunc<M>, fl: &Flow, a: &Allocation, avail: RegSet) -> Result<(), String> {
    if fl.preds(MBlock(0)).iter().any(|_| true) {
        return Err("the entry block has predecessors".into());
    }
    let mut remat_bytes = vec![0; f.remats.len()];
    f.vregs.iter().filter(|d| d.is_remat()).for_each(|d| remat_bytes[d.remat as usize] = d.bytes);
    let first_home = REGISTERS + a.slots.len() as u32;
    let count = first_home as usize + f.in_homes.len();
    let words = count.div_ceil(REGISTERS as usize);
    let nb = f.blocks.len();
    let mut c = Needs { f, a, remat_bytes, wanted: vec![NOBODY; count], some: vec![0; words], others: vec![], places: vec![0; f.vregs.len()], entry: vec![(0, 0); nb], needs: Vec::with_capacity(8 * nb), written: vec![0; words * nb], words, first_home, given: vec![(NOWHERE, 0); f.vregs.len()], defined: vec![NOWHERE; f.vregs.len()], brought: vec![NOWHERE; f.vregs.len()], turns: vec![], turn_of: vec![NOWHERE; nb] };
    let mut again: Vec<(u32, u32)> = vec![];
    for b in (0..nb as u32).rev() {
        let block = MBlock(b);
        let d = &f.blocks[block];
        if b > 0 && fl.preds(block).is_empty() {
            return Err(format!("{block} is never entered"));
        }
        let falls = d.succs.range().find(|k| f.succs.raw[*k].block.0 == b + 1 && c.is_plain(*k as u32));
        if falls.is_none() {
            c.clear();
        }
        for k in d.succs.range() {
            let to = f.succs.raw[k].block.0;
            if to <= b {
                again.push((b, k as u32));
                continue;
            }
            if c.is_plain(k as u32) {
                if falls != Some(k) {
                    for need in c.at_entry(to) {
                        let (at, name) = c.needs[need];
                        c.want(at, name);
                    }
                }
                continue;
            }
            c.give(k as u32);
            for need in c.at_entry(to) {
                if let Some((at, name)) = c.before_edge(k as u32, c.needs[need])? {
                    c.want(at, name);
                }
            }
        }
        c.block(block, Some(avail))?;
        f.regs[d.params].iter().for_each(|p| c.brought[p.0 as usize] = b);
        let first = c.needs.len();
        c.note();
        c.entry[b as usize] = (first as u32, c.needs.len() as u32);
    }
    c.clear();
    let mut waiting: Vec<Vec<Need>> = vec![vec![]; nb];
    let mut known: FxHashSet<(u32, Need)> = FxHashSet::default();
    let mut work: Vec<u32> = vec![];
    again.iter().for_each(|(b, k)| c.turn(fl, f.succs.raw[*k as usize].block.0, *b));
    for (b, k) in again {
        c.give(k);
        let to = f.succs.raw[k as usize].block.0;
        for need in c.at_entry(to) {
            let need = c.needs[need];
            if let Some(n) = c.before_edge(k, need)?
                && !(n == need && c.goes_round(to, b, n))
                && !c.passes_already(b, n)
            {
                add(&mut waiting, &mut work, b, n);
            }
        }
    }
    while let Some(b) = work.pop() {
        let mut more = std::mem::take(&mut waiting[b as usize]);
        let block = MBlock(b);
        let moved: Vec<Need> = more.extract_if(.., |n| c.is_touched(b, *n)).filter(|n| known.insert((b, *n))).collect();
        if !moved.is_empty() {
            moved.into_iter().for_each(|(at, name)| c.want(at, name));
            c.block(block, None)?;
            let first = c.needs.len();
            c.note();
            c.clear();
            more.extend(c.needs.drain(first..));
        }
        more.retain(|n| !c.has(b, *n));
        more.sort_unstable();
        more.dedup();
        if more.is_empty() {
            continue;
        }
        for &(p, k) in fl.preds(block) {
            c.give(k);
            for need in &more {
                if let Some(n) = c.before_edge(k, *need)?
                    && !(n == *need && c.goes_round(b, p.0, n))
                    && !c.passes_already(p.0, n)
                {
                    add(&mut waiting, &mut work, p.0, n);
                }
            }
        }
        let first = c.needs.len();
        c.needs.extend_from_within(c.at_entry(b));
        c.needs.extend(more);
        c.needs[first..].sort_unstable();
        c.entry[b as usize] = (first as u32, c.needs.len() as u32);
    }
    for &(at, name) in &c.needs[c.at_entry(0)] {
        if !f.in_homes.iter().any(|h| c.at(Loc::In(h.1)) == Some(at) && c.name(h.0) == name) {
            return Err(format!("{} is read in {:?}, and nothing puts it there", c.shown(name), c.place(at)));
        }
    }
    Ok(())
}

fn add(waiting: &mut [Vec<Need>], work: &mut Vec<u32>, b: u32, n: Need) {
    if waiting[b as usize].is_empty() {
        work.push(b);
    }
    waiting[b as usize].push(n);
}

impl<M: Machine> Needs<'_, M> {
    fn name(&self, v: VReg) -> u32 {
        let d = &self.f.vregs[v];
        if d.is_remat() { REMAT | d.remat } else { v.0 }
    }
    fn shown(&self, name: u32) -> String {
        if name & REMAT != 0 { format!("constant {}", name & !REMAT) } else { VReg(name).to_string() }
    }
    fn bytes(&self, name: u32) -> u8 {
        if name & REMAT != 0 { self.remat_bytes[(name & !REMAT) as usize] } else { self.f.vregs[VReg(name)].bytes }
    }
    fn at(&self, l: Loc) -> Option<u32> {
        match l {
            Loc::Reg(r) => Some(r.0 as u32),
            Loc::Spill(k) => Some(REGISTERS + k),
            Loc::In(o) => self.f.in_homes.iter().position(|h| h.1 == o).map(|k| self.first_home + k as u32),
            Loc::None | Loc::Remat(_) => None,
        }
    }
    fn place(&self, at: u32) -> Loc {
        match at.checked_sub(REGISTERS) {
            None => Loc::Reg(Reg(at as u8)),
            Some(k) if at < self.first_home => Loc::Spill(k),
            Some(_) => Loc::In(self.f.in_homes[(at - self.first_home) as usize].1),
        }
    }

    fn want(&mut self, at: u32, name: u32) {
        let held = &mut self.wanted[at as usize];
        if *held == name || *held != NOBODY && self.others.contains(&(at, name)) {
            return;
        }
        if *held == NOBODY {
            *held = name;
            self.some[at as usize / REGISTERS as usize] |= 1 << (at % REGISTERS);
        } else {
            self.others.push((at, name));
        }
        if name & REMAT == 0 {
            self.places[name as usize] += 1;
        }
    }
    fn is_wanted(&self, at: u32) -> bool {
        self.wanted[at as usize] != NOBODY
    }
    fn take(&mut self, at: u32) -> u32 {
        let name = std::mem::replace(&mut self.wanted[at as usize], NOBODY);
        self.some[at as usize / REGISTERS as usize] &= !(1 << (at % REGISTERS));
        if name & REMAT == 0 {
            self.places[name as usize] -= 1;
        }
        name
    }
    fn take_others(&mut self, at: u32) -> Vec<u32> {
        if self.others.is_empty() {
            return vec![];
        }
        let names: Vec<u32> = self.others.extract_if(.., |o| o.0 == at).map(|o| o.1).collect();
        names.iter().filter(|n| **n & REMAT == 0).for_each(|n| self.places[*n as usize] -= 1);
        names
    }
    fn note(&mut self) {
        let first = self.needs.len();
        self.needs.extend_from_slice(&self.others);
        for w in 0..self.words {
            let mut left = self.some[w];
            while left != 0 {
                let at = w as u32 * REGISTERS + left.trailing_zeros();
                left &= left - 1;
                self.needs.push((at, self.wanted[at as usize]));
            }
        }
        if !self.others.is_empty() {
            self.needs[first..].sort_unstable();
        }
    }
    fn clear(&mut self) {
        for w in 0..self.words {
            let mut left = std::mem::take(&mut self.some[w]);
            while left != 0 {
                let at = w as u32 * REGISTERS + left.trailing_zeros();
                left &= left - 1;
                let name = std::mem::replace(&mut self.wanted[at as usize], NOBODY);
                if name & REMAT == 0 {
                    self.places[name as usize] = 0;
                }
            }
        }
        self.others.drain(..).filter(|n| n.1 & REMAT == 0).for_each(|n| self.places[n.1 as usize] = 0);
    }

    fn is_plain(&self, k: u32) -> bool {
        self.a.edge(k).is_empty() && self.f.blocks[self.f.succs.raw[k as usize].block].params.is_empty()
    }
    fn at_entry(&self, b: u32) -> std::ops::Range<usize> {
        let (from, to) = self.entry[b as usize];
        from as usize..to as usize
    }
    fn has(&self, b: u32, n: Need) -> bool {
        self.needs[self.at_entry(b)].binary_search(&n).is_ok()
    }
    fn passes_already(&self, b: u32, n: Need) -> bool {
        self.has(b, n) && !self.is_touched(b, n)
    }
    fn is_touched(&self, b: u32, (at, name): Need) -> bool {
        self.written[b as usize * self.words + at as usize / REGISTERS as usize] >> (at % REGISTERS) & 1 != 0 || name & REMAT == 0 && matches!(self.defined[name as usize], d if d == b || d == TWICE)
    }

    fn turn(&mut self, fl: &Flow, first: u32, from: u32) {
        let known = self.turn_of[first as usize];
        if known != NOWHERE && self.turns[known as usize].last >= from {
            return;
        }
        let mut last = from;
        let mut b = first + 1;
        while b <= last {
            for (p, _) in fl.preds(MBlock(b)) {
                if p.0 < first {
                    return;
                }
                last = last.max(p.0);
            }
            b += 1;
        }
        let mut changed = vec![0; self.words];
        for b in first..=last {
            let from = b as usize * self.words;
            changed.iter_mut().zip(&self.written[from..from + self.words]).for_each(|(c, w)| *c |= w);
            for k in self.f.blocks[MBlock(b)].succs.range() {
                let to = self.f.succs.raw[k].block.0;
                if to <= first || to > last {
                    continue;
                }
                for m in self.a.edge(k as u32) {
                    for at in [self.at(m.dst), if m.swap { self.at(m.src) } else { None }].into_iter().flatten() {
                        changed[at as usize / REGISTERS as usize] |= 1 << (at % REGISTERS);
                    }
                }
            }
        }
        self.turn_of[first as usize] = self.turns.len() as u32;
        self.turns.push(Turn { first, last, changed });
    }
    fn goes_round(&self, first: u32, from: u32, (at, name): Need) -> bool {
        let Some(t) = self.turns.get(self.turn_of[first as usize] as usize) else { return false };
        let is_made = |b: u32| b == TWICE || (t.first..=t.last).contains(&b);
        (first..=t.last).contains(&from) && t.changed[at as usize / REGISTERS as usize] >> (at % REGISTERS) & 1 == 0 && (name & REMAT != 0 || !is_made(self.defined[name as usize]) && !is_made(self.brought[name as usize]))
    }

    fn give(&mut self, k: u32) {
        let to = self.f.succs.raw[k as usize];
        for (p, a) in self.f.regs[self.f.blocks[to.block].params].iter().zip(&self.f.regs[to.args]) {
            self.given[p.0 as usize] = (k, self.name(*a));
        }
    }
    fn before_edge(&self, k: u32, (mut at, mut name): Need) -> Result<Option<Need>, String> {
        if name & REMAT == 0
            && let (edge, argument) = self.given[name as usize]
            && edge == k
        {
            name = argument;
        }
        for m in self.a.edge(k).iter().rev() {
            if self.at(m.dst) == Some(at) {
                match self.source(m, name)? {
                    Some(from) => at = from,
                    None => return Ok(None),
                }
            } else if m.swap && self.at(m.src) == Some(at) {
                at = self.at(m.dst).ok_or("two places are exchanged, and one is none")?;
            }
        }
        Ok(Some((at, name)))
    }
    fn source(&self, m: &Step, name: u32) -> Result<Option<u32>, String> {
        match m.src {
            Loc::Remat(k) if name == REMAT | k => Ok(None),
            src => self.at(src).map(Some).ok_or_else(|| format!("{:?} should hold {}, but gets {src:?}", m.dst, self.shown(name))),
        }
    }

    fn write(&mut self, b: MBlock, at: u32) {
        self.written[b.0 as usize * self.words + at as usize / REGISTERS as usize] |= 1 << (at % REGISTERS);
    }
    fn wrong(&self, at: u32, what: &str) -> String {
        format!("{:?} should hold {}, but {what}", self.place(at), self.shown(self.wanted[at as usize]))
    }

    fn undo(&mut self, b: MBlock, m: &Step) -> Result<(), String> {
        let Some(dst) = self.at(m.dst) else { return Err(format!("{:?} is written", m.dst)) };
        self.write(b, dst);
        if m.swap {
            let src = self.at(m.src).ok_or("two places are exchanged, and one is none")?;
            self.write(b, src);
            let [to_src, to_dst] = [dst, src].map(|at| if self.is_wanted(at) { (self.take(at), self.take_others(at)) } else { (NOBODY, vec![]) });
            for (at, (first, others)) in [(src, to_src), (dst, to_dst)] {
                std::iter::once(first).chain(others).filter(|n| *n != NOBODY).for_each(|n| self.want(at, n));
            }
        } else if self.is_wanted(dst) {
            let (first, others) = (self.take(dst), self.take_others(dst));
            for name in std::iter::once(first).chain(others) {
                if let Some(src) = self.source(m, name)? {
                    self.want(src, name);
                }
            }
        }
        Ok(())
    }

    fn block(&mut self, b: MBlock, verify: Option<RegSet>) -> Result<(), String> {
        let (f, a) = (self.f, self.a);
        let d = &f.blocks[b];
        let mut at = a.before.partition_point(|x| x.0 < d.insts.end);
        for i in d.insts.clone().rev() {
            let ins = &f.insts[i as usize];
            self.instruction(b, ins, verify).map_err(|e| format!("{b} instruction {i} {:?}: {e}", ins.op))?;
            while at > 0 && a.before[at - 1].0 == i {
                at -= 1;
                for m in a.steps[a.before[at].1 as usize..a.before[at].2 as usize].iter().rev() {
                    self.undo(b, m).map_err(|e| format!("{b} before instruction {i}: {e}"))?;
                }
            }
        }
        Ok(())
    }

    fn instruction(&mut self, b: MBlock, ins: &MInst<M>, verify: Option<RegSet>) -> Result<(), String> {
        let f = self.f;
        let ops = f.opnds(ins);
        let locs = &self.a.loc[ins.range()];
        let nd = ins.ndefs as usize;
        let all = f.clobbers(ins);
        if let Some(avail) = verify {
            self.fits(ins, ops, locs, avail, all)?;
        }
        for (o, l) in ops[..nd].iter().zip(locs) {
            let Some(at) = self.at(*l) else { return Err(format!("{} is made in {l:?}", o.v)) };
            self.write(b, at);
            if verify.is_some() {
                let place = &mut self.defined[o.v.0 as usize];
                *place = if *place == NOWHERE || *place == b.0 { b.0 } else { TWICE };
            }
            if self.is_wanted(at) {
                if self.wanted[at as usize] != o.v.0 || self.others.iter().any(|n| n.0 == at) {
                    return Err(self.wrong(at, &format!("gets {}", o.v)));
                }
                self.take(at);
            }
            if self.places[o.v.0 as usize] != 0 {
                return Err(format!("another place than {l:?} should hold {}, which is made here", o.v));
            }
        }
        self.written[b.0 as usize * self.words] |= all.0;
        for r in RegSet(self.some[0] & all.0).iter() {
            let halves = f.loses(ins).1;
            let at = r.0 as u32;
            let is_kept = halves.has(r) && self.bytes(self.wanted[at as usize]) <= 8 && self.others.iter().all(|n| n.0 != at || self.bytes(n.1) <= 8);
            if !is_kept {
                return Err(self.wrong(at, "the instruction changes it"));
            }
        }
        if nd > 0
            && ops[0].con == Con::Tied
            && let Tie::Exchange(k) = tie(ins, ops, locs)
            && let Some(at) = self.at(locs[nd + k])
        {
            self.write(b, at);
            if self.is_wanted(at) {
                return Err(self.wrong(at, "is exchanged with the result"));
            }
        }
        if verify.is_none() {
            return Ok(());
        }
        for (o, l) in ops[nd..].iter().zip(&locs[nd..]) {
            match *l {
                Loc::Remat(k) if f.vregs[o.v].remat == k => {}
                l if !l.is_reg() && o.has(Opnd::ZERO) && f.is_zero(o.v) => {}
                l => {
                    let Some(at) = self.at(l) else { return Err(format!("{} is read in {l:?}", o.v)) };
                    self.want(at, self.name(o.v));
                }
            }
        }
        Ok(())
    }

    fn fits(&self, ins: &MInst<M>, ops: &[Opnd], locs: &[Loc], avail: RegSet, clobbers: RegSet) -> Result<(), String> {
        let nd = ins.ndefs as usize;
        let f = self.f;
        let mut memory = ins.has(MInst::<M>::HAS_MEM) as u32;
        for (k, (o, l)) in ops.iter().zip(locs).enumerate() {
            if let Loc::Reg(r) = *l {
                if r == M::STACK || !f.registers(o.v).has(r) {
                    return Err(format!("operand {k} of the wrong class in {l:?}"));
                }
                if o.con == Con::Fixed && o.preg() != r {
                    return Err(format!("operand {k} must be in {:?}, is in {r:?}", o.preg()));
                }
                if o.con != Con::Fixed && !avail.has(r) {
                    return Err(format!("operand {k} uses the reserved register {r:?}"));
                }
            } else if k >= nd && o.has(Opnd::ZERO) && f.is_zero(o.v) {
                continue;
            } else if k < nd || !o.has(Opnd::MEM_OK) {
                return Err(format!("operand {k} must be in a register, is in {l:?}"));
            } else {
                memory += 1;
            }
        }
        if memory > 1 {
            return Err("two memory operands".into());
        }
        let tied = nd > 0 && ops[0].con == Con::Tied;
        for (k, o) in ops[..nd].iter().enumerate() {
            if (0..k).any(|j| locs[j] == locs[k]) {
                return Err(format!("results share {:?}", locs[k]));
            }
            for (u, l) in ops[nd..].iter().zip(&locs[nd..]) {
                if *l == locs[k] && (u.has(Opnd::LATE) || o.has(Opnd::EARLY)) {
                    return Err(format!("result and operand {} share {l:?}", u.v));
                }
            }
            if !M::EXCHANGES_VECTORS && tied && ins.nuses > 1 && f.class(o.v) == Class::Vec && matches!(tie(ins, ops, locs), Tie::Exchange(_)) {
                return Err("vector tie needs an exchange".into());
            }
        }
        if clobbers.is_empty() {
            return Ok(());
        }
        for (u, l) in ops[nd..].iter().zip(&locs[nd..]) {
            if u.has(Opnd::LATE)
                && let Loc::Reg(r) = *l
                && clobbers.has(r)
                && !(f.loses(ins).1.has(r) && !f.is_wide(u.v))
            {
                return Err(format!("operand {} is clobbered while in use", u.v));
            }
        }
        let allowed = match ins.op {
            op if op.is_call() => M::CHAINED,
            op if op == M::Op::SWITCH_STACK => M::CALLEE_SAVED,
            _ => RegSet::default(),
        };
        if !f.loses(ins).0.inter(M::CALLEE_SAVED).minus(allowed).is_empty() {
            return Err("it changes registers that belong to the caller".into());
        }
        Ok(())
    }
}

