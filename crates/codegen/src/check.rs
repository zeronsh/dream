use crate::flow::Flow;
use crate::frame::writes;
use crate::layout::{FrameState, Layout, each_next};
use crate::live::Live;
use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step, Tie, tie};
use dream_base::FxHashMap;
use std::cell::RefCell;
use std::collections::BTreeMap;

type Names = u32;
type State = BTreeMap<Loc, Names>;
const NONE: Names = 0;
const REMAT: u32 = 1 << 31;
const CUT: u32 = 1 << 30;
const CUT_TO: u32 = 27;
const UNCUT: u32 = REMAT | (1 << CUT_TO) - 1;

struct Sets {
    all: Vec<Vec<u32>>,
    ids: FxHashMap<Vec<u32>, Names>,
}
impl Sets {
    fn of(&mut self, mut names: Vec<u32>) -> Names {
        names.sort_unstable();
        names.dedup();
        if let Some(id) = self.ids.get(&names) {
            return *id;
        }
        let id = self.all.len() as Names;
        self.all.push(names.clone());
        self.ids.insert(names, id);
        id
    }
    fn has(&self, set: Names, name: u32) -> bool {
        self.all[set as usize].binary_search(&name).is_ok()
    }
    fn only(&mut self, set: Names, keep: impl Fn(u32) -> bool) -> Names {
        let kept = self.all[set as usize].iter().copied().filter(|n| keep(*n)).collect();
        self.of(kept)
    }
    fn common(&mut self, a: Names, b: Names) -> Names {
        if a == b {
            return a;
        }
        let (few, many) = if self.all[a as usize].len() <= self.all[b as usize].len() { (a, b) } else { (b, a) };
        let kept = self.all[few as usize].iter().copied().filter(|n| self.has(many, *n)).collect();
        self.of(kept)
    }
}

struct Checker<'a, M: Machine> {
    f: &'a MFunc<M>,
    a: &'a Allocation,
    remat_bytes: Vec<u8>,
    sets: RefCell<Sets>,
}

pub fn check<M: Machine>(f: &MFunc<M>, fl: &Flow, live: &Live, a: &Allocation, avail: RegSet) -> Result<(), String> {
    let mut remat_bytes = vec![0; f.remats.len()];
    f.vregs.iter().filter(|d| d.is_remat()).for_each(|d| remat_bytes[d.remat as usize] = d.bytes);
    let mut sets = Sets { all: vec![], ids: FxHashMap::default() };
    sets.of(vec![]);
    let c = Checker { f, a, remat_bytes, sets: RefCell::new(sets) };
    let nb = f.blocks.len();
    let mut entry: Vec<Option<State>> = vec![None; nb];
    let mut homes: BTreeMap<Loc, Vec<u32>> = BTreeMap::new();
    for &(v, o) in &f.in_homes {
        homes.entry(Loc::In(o)).or_default().push(c.name(v));
    }
    entry[0] = Some(homes.into_iter().map(|(l, names)| (l, c.sets.borrow_mut().of(names))).collect());
    let mut is_new = vec![false; nb];
    is_new[0] = true;
    let mut lives_on = vec![(u32::MAX, u32::MAX); f.vregs.len()];
    let mut visit = 0;
    while is_new.contains(&true) {
        for (b, d) in f.blocks.iter_enumerated() {
            if !std::mem::take(&mut is_new[b.0 as usize]) {
                continue;
            }
            let Some(mut s) = entry[b.0 as usize].clone() else { continue };
            c.block(b, &mut s, None)?;
            for k in d.succs.range() {
                let succ = f.succs.raw[k];
                let mut t = s.clone();
                c.steps(&mut t, a.edge(k as u32));
                let params = &f.regs[f.blocks[succ.block].params];
                let mut given: Vec<(u32, u32)> = f.regs[succ.args].iter().zip(params).map(|(a, p)| (c.name(*a), p.0)).collect();
                given.sort_unstable();
                let given_by = |n: u32| given[given.partition_point(|g| g.0 < n)..].iter().take_while(move |g| g.0 == n).map(|g| g.1);
                visit += 1;
                live.at(succ.block).iter().for_each(|l| lives_on[l.v.0 as usize].0 = visit);
                params.iter().for_each(|p| lives_on[p.0 as usize].1 = visit);
                let stays = |n: &u32| n & CUT == 0 && (n & REMAT != 0 || matches!(lives_on[*n as usize], (read, given) if read == visit && given != visit));
                let width_of = |n: &u32| c.width(*n);
                let sets = &mut *c.sets.borrow_mut();
                let mut moved: FxHashMap<Names, Names> = FxHashMap::default();
                t.retain(|_, names| {
                    *names = *moved.entry(*names).or_insert_with_key(|old| {
                        let before = &sets.all[*old as usize];
                        let after = before.iter().copied().filter(stays).chain(before.iter().flat_map(|n| given_by(n & UNCUT).zip(std::iter::repeat(width_of(n))).filter(|(p, width)| f.vregs[VReg(*p)].bytes <= *width).map(|(p, _)| p))).collect();
                        sets.of(after)
                    });
                    *names != NONE
                });
                match &mut entry[succ.block.0 as usize] {
                    Some(e) => {
                        let mut met: FxHashMap<(Names, Names), Names> = FxHashMap::default();
                        let mut is_less = false;
                        e.retain(|l, n| {
                            let other = t.get(l).copied().unwrap_or(NONE);
                            let both = *met.entry((*n, other)).or_insert_with(|| sets.common(*n, other));
                            is_less |= both != *n;
                            *n = both;
                            both != NONE
                        });
                        is_new[succ.block.0 as usize] |= is_less;
                    }
                    e => {
                        *e = Some(t);
                        is_new[succ.block.0 as usize] = true;
                    }
                }
            }
        }
    }
    for b in f.blocks.ids() {
        let mut s = entry[b.0 as usize].clone().ok_or_else(|| format!("{b} is never entered"))?;
        c.block(b, &mut s, Some(avail))?;
    }
    if fl.preds(MBlock(0)).iter().any(|_| true) {
        return Err("the entry block has predecessors".into());
    }
    Ok(())
}

impl<M: Machine> Checker<'_, M> {
    fn name(&self, v: VReg) -> u32 {
        let d = &self.f.vregs[v];
        if d.is_remat() { REMAT | d.remat } else { v.0 }
    }
    fn bytes(&self, name: u32) -> u8 {
        if name & REMAT != 0 { self.remat_bytes[(name & !REMAT) as usize] } else { self.f.vregs[VReg(name)].bytes }
    }
    fn width(&self, name: u32) -> u8 {
        if name & CUT != 0 { 1 << (name >> CUT_TO & 7) } else { self.bytes(name) }
    }
    fn cut(&self, names: Names, bytes: u8) -> Names {
        let sets = &mut *self.sets.borrow_mut();
        let now = sets.all[names as usize].iter().map(|n| if self.width(*n) <= bytes { *n } else { n & UNCUT | CUT | bytes.ilog2() << CUT_TO }).collect();
        sets.of(now)
    }
    fn holds(&self, s: &State, l: Loc, v: VReg) -> bool {
        match l {
            Loc::Remat(k) => self.f.vregs[v].remat == k,
            l => s.get(&l).is_some_and(|n| self.sets.borrow().has(*n, self.name(v))),
        }
    }
    fn read(&self, s: &State, l: Loc) -> Names {
        match l {
            Loc::Remat(k) => self.sets.borrow_mut().of(vec![REMAT | k]),
            l => s.get(&l).copied().unwrap_or(NONE),
        }
    }
    fn steps(&self, s: &mut State, steps: &[Step]) {
        for m in steps {
            let is_whole = m.class == Class::Gpr || m.class == Class::Mask && !M::VECTORS_APART;
            let carried = |names: Names| if is_whole { names } else { self.cut(names, m.bytes) };
            let v = carried(self.read(s, m.src));
            if m.swap {
                let d = carried(self.read(s, m.dst));
                s.insert(m.src, d);
            }
            s.insert(m.dst, v);
        }
    }

    fn block(&self, b: MBlock, s: &mut State, verify: Option<RegSet>) -> Result<(), String> {
        let (f, a) = (self.f, self.a);
        let d = &f.blocks[b];
        let mut at = a.before.partition_point(|x| x.0 < d.insts.start);
        let mut is_known = vec![false; f.vregs.len()];
        let mut there: Vec<Names> = s.values().copied().collect();
        there.sort_unstable();
        there.dedup();
        for set in there {
            self.sets.borrow().all[set as usize].iter().filter(|n| **n & REMAT == 0).for_each(|n| is_known[(n & UNCUT) as usize] = true);
        }
        for i in d.insts.clone() {
            while at < a.before.len() && a.before[at].0 == i {
                self.steps(s, &a.steps[a.before[at].1 as usize..a.before[at].2 as usize]);
                at += 1;
            }
            let ins = &f.insts[i as usize];
            let ops = f.opnds(ins);
            let locs = &a.loc[ins.range()];
            let nd = ins.ndefs as usize;
            let clobbers = f.clobbers(ins);
            let halves = f.loses(ins).1;
            if let Some(avail) = verify {
                self.verify(i, ins, ops, locs, s, clobbers, avail).map_err(|e| format!("{b} instruction {i} {:?}: {e}", ins.op))?;
            }
            if nd > 0 && ops[0].con == Con::Tied {
                match tie(ins, ops, locs) {
                    Tie::Exchange(k) => drop(s.remove(&locs[nd + k])),
                    Tie::Same(_) | Tie::Move(_) => {}
                }
            }
            for r in clobbers.iter() {
                match s.get_mut(&Loc::Reg(r)) {
                    Some(names) if halves.has(r) => *names = self.sets.borrow_mut().only(*names, |n| self.width(n) <= 8),
                    _ => drop(s.remove(&Loc::Reg(r))),
                }
            }
            for (o, l) in ops[..nd].iter().zip(locs) {
                if std::mem::replace(&mut is_known[o.v.0 as usize], true) {
                    let sets = &mut *self.sets.borrow_mut();
                    for n in s.values_mut().filter(|n| sets.all[**n as usize].iter().any(|x| x & UNCUT == o.v.0)).collect::<Vec<_>>() {
                        *n = sets.only(*n, |x| x & UNCUT != o.v.0);
                    }
                }
                s.insert(*l, self.sets.borrow_mut().of(vec![o.v.0]));
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn verify(&self, i: u32, ins: &MInst<M>, ops: &[Opnd], locs: &[Loc], s: &State, clobbers: RegSet, avail: RegSet) -> Result<(), String> {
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
            if k >= nd && !self.holds(s, *l, o.v) {
                let held = self.read(s, *l);
                return Err(format!("operand {k} should hold {} but {l:?} holds {:?}", o.v, self.sets.borrow().all[held as usize]));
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
            return Err(format!("instruction {i} clobbers callee-saved registers"));
        }
        Ok(())
    }
}

#[derive(Clone, PartialEq)]
struct Kept {
    regs: RegSet,
    spills: Vec<bool>,
    since_the_push: RegSet,
}

struct Frames<'a, M: Machine> {
    f: &'a MFunc<M>,
    a: &'a Allocation,
    kept: RegSet,
}

pub fn stands_throughout(lay: &Layout) -> Option<bool> {
    let (first, others) = lay.nodes.split_first()?;
    let all = |frame: FrameState| others.iter().all(|n| n.frame == frame);
    match first.frame {
        FrameState::None if all(FrameState::None) => Some(false),
        FrameState::Starts if all(FrameState::Built) => Some(true),
        _ => None,
    }
}

pub fn frames<M: Machine>(f: &MFunc<M>, a: &Allocation, lay: &Layout, saved: &[Reg]) -> Result<(), String> {
    let c = Frames { f, a, kept: f.kept() };
    let mut entry: Vec<Option<Kept>> = vec![None; lay.nodes.len()];
    entry[0] = Some(Kept { regs: RegSet::default(), spills: vec![false; a.slots.len()], since_the_push: RegSet::default() });
    let mut work = vec![0u32];
    while let Some(n) = work.pop() {
        let mut s = entry[n as usize].clone().unwrap();
        c.node(n, &mut s, lay, None)?;
        each_next(&lay.nodes[n as usize], f, &lay.target, |t| {
            let known = &mut entry[t as usize];
            let met = match known {
                None => s.clone(),
                Some(o) => Kept { regs: o.regs.inter(s.regs), spills: o.spills.iter().zip(&s.spills).map(|(a, b)| *a && *b).collect(), since_the_push: o.since_the_push.union(s.since_the_push) },
            };
            if known.as_ref() != Some(&met) {
                *known = Some(met);
                work.push(t);
            }
        });
    }
    for (n, s) in entry.iter().enumerate() {
        let Some(mut s) = s.clone() else { continue };
        c.node(n as u32, &mut s, lay, Some(saved)).map_err(|e| format!("node {n}: {e}"))?;
        let mut wrong = None;
        let stands = |f: FrameState| matches!(f, FrameState::Starts | FrameState::Built);
        each_next(&lay.nodes[n], f, &lay.target, |t| {
            let (here, there) = (lay.nodes[n].frame, lay.nodes[t as usize].frame);
            if stands(here) != matches!(there, FrameState::Built | FrameState::Ends) {
                wrong = Some(format!("node {n} with the frame {here:?} goes to node {t} with {there:?}"));
            }
        });
        if let Some(e) = wrong {
            return Err(e);
        }
    }
    Ok(())
}

impl<M: Machine> Frames<'_, M> {
    fn read(&self, s: &Kept, l: Loc) -> Result<(), String> {
        match l {
            Loc::Reg(r) if self.kept.has(r) && !s.regs.has(r) => Err(format!("{r:?} is read, but holds what the caller had in it")),
            Loc::Spill(k) if !s.spills[k as usize] => Err(format!("stack place {k} is read, but its frame is gone")),
            _ => Ok(()),
        }
    }
    fn write(&self, s: &mut Kept, l: Loc, framed: bool, saved: Option<&[Reg]>) -> Result<(), String> {
        match l {
            Loc::Reg(r) if self.kept.has(r) => {
                if let Some(saved) = saved && !(framed && saved.contains(&r)) {
                    return Err(format!("{r:?} is written and was not saved"));
                }
                s.regs.add(r);
                s.since_the_push.add(r);
            }
            Loc::Spill(k) => {
                if saved.is_some() && !framed {
                    return Err(format!("stack place {k} is written without a frame"));
                }
                s.spills[k as usize] = true;
            }
            _ => {}
        }
        Ok(())
    }
    fn steps(&self, s: &mut Kept, steps: &[Step], framed: bool, saved: Option<&[Reg]>) -> Result<(), String> {
        for m in steps {
            if saved.is_some() {
                self.read(s, m.src)?;
                if m.swap {
                    self.read(s, m.dst)?;
                }
            }
            self.write(s, m.dst, framed, saved)?;
            if m.swap {
                self.write(s, m.src, framed, saved)?;
            }
        }
        Ok(())
    }
    fn node(&self, n: u32, s: &mut Kept, lay: &Layout, saved: Option<&[Reg]>) -> Result<(), String> {
        let (f, a, node) = (self.f, self.a, &lay.nodes[n as usize]);
        match node.frame {
            FrameState::Starts => {
                s.since_the_push = RegSet::default();
                s.spills.fill(false);
            }
            FrameState::Ends => {
                s.regs = s.regs.minus(s.since_the_push);
                s.since_the_push = RegSet::default();
                s.spills.fill(false);
            }
            FrameState::None | FrameState::Built => {}
        }
        let framed = matches!(node.frame, FrameState::Starts | FrameState::Built);
        if let Some(e) = node.enter {
            self.steps(s, a.edge(e), framed, saved)?;
        }
        if let Some(b) = node.block {
            let d = &f.blocks[b];
            let mut at = a.before.partition_point(|x| x.0 < d.insts.start);
            for i in d.insts.clone() {
                while at < a.before.len() && a.before[at].0 == i {
                    self.steps(s, &a.steps[a.before[at].1 as usize..a.before[at].2 as usize], framed, saved)?;
                    at += 1;
                }
                let ins = &f.insts[i as usize];
                let (defs, uses) = a.loc[ins.range()].split_at(ins.ndefs as usize);
                if saved.is_some() {
                    uses.iter().try_for_each(|l| self.read(s, *l)).map_err(|e| format!("{b} instruction {i} {:?}: {e}", ins.op))?;
                }
                if ins.op == M::Op::ARGS {
                    for l in defs {
                        match *l {
                            Loc::Reg(r) if self.kept.has(r) => s.regs.add(r),
                            l => self.write(s, l, framed, saved)?,
                        }
                    }
                    continue;
                }
                for r in writes(f, a, ins).inter(self.kept).iter() {
                    self.write(s, Loc::Reg(r), framed, saved).map_err(|e| format!("{b} instruction {i} {:?}: {e}", ins.op))?;
                }
                defs.iter().try_for_each(|l| self.write(s, *l, framed, saved))?;
            }
        }
        if let Some(e) = node.leave {
            self.steps(s, a.edge(e), framed, saved)?;
        }
        Ok(())
    }
}
