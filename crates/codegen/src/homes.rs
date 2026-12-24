use crate::color::Groups;
use crate::flow::Flow;
use crate::live::Live;
use crate::mir::*;
use dream_base::{BitSet, FxHashMap};

const MOSTLY: f32 = 0.9;
const MOST_BITS: usize = 1 << 27;

#[derive(Clone, Copy, PartialEq)]
enum Lives {
    Unknown,
    InRegisters,
    AtHome,
}

#[derive(Default)]
pub struct Homes {
    parent: FxHashMap<VReg, VReg>,
    present: FxHashMap<VReg, BitSet>,
    passed: Vec<(VReg, VReg, f32)>,
    read: Vec<f32>,
    known: Vec<Lives>,
    entered: Option<Groups<u32>>,
}

fn passed<M: Machine>(f: &MFunc<M>) -> Vec<(VReg, VReg, f32)> {
    let mut passed = vec![];
    for d in f.blocks.iter() {
        for s in &f.succs[d.succs] {
            let params = &f.regs[f.blocks[s.block].params];
            passed.extend(f.regs[s.args].iter().zip(params).map(|(a, p)| (*a, *p, d.freq * s.prob)));
        }
    }
    passed
}

fn alike<M: Machine>(f: &MFunc<M>, a: VReg, b: VReg) -> bool {
    let (x, y) = (&f.vregs[a], &f.vregs[b]);
    x.class == y.class && x.bytes == y.bytes && !x.is_remat() && !y.is_remat()
}

impl Homes {
    pub fn of(&self, v: VReg) -> VReg {
        let mut v = v;
        while let Some(p) = self.parent.get(&v) {
            v = *p;
        }
        v
    }

    fn learn(&mut self, live: &Live, v: VReg) {
        if self.present.contains_key(&v) || self.parent.contains_key(&v) {
            return;
        }
        let blocks = live.start.len() - 1;
        let mut present = BitSet::new(blocks);
        present.insert(live.def_block[v.0 as usize].0 as usize);
        let entered = self.entered.get_or_insert_with(|| {
            let each = (0..blocks as u32).flat_map(|b| live.at(MBlock(b)).iter().map(move |l| (l.v.0, b)));
            Groups::new(live.def_block.len(), each)
        });
        for b in entered.at(v.0) {
            present.insert(*b as usize);
        }
        self.present.insert(v, present);
    }
    fn learn_all(&mut self, live: &Live, all: &[VReg], count: usize) {
        let blocks = live.start.len() - 1;
        let mut row = vec![u32::MAX; count];
        let mut rows: Vec<(VReg, BitSet)> = vec![];
        for &v in all {
            if row[v.0 as usize] == u32::MAX && !self.present.contains_key(&v) && !self.parent.contains_key(&v) {
                row[v.0 as usize] = rows.len() as u32;
                let mut present = BitSet::new(blocks);
                present.insert(live.def_block[v.0 as usize].0 as usize);
                rows.push((v, present));
            }
        }
        for b in 0..blocks {
            for l in live.at(MBlock(b as u32)) {
                if let Some(r) = rows.get_mut(row[l.v.0 as usize] as usize) {
                    r.1.insert(b);
                }
            }
        }
        self.present.extend(rows);
    }

    fn join(&mut self, live: &Live, a: VReg, b: VReg) -> bool {
        self.learn(live, a);
        self.learn(live, b);
        let (a, b) = (self.of(a), self.of(b));
        if a == b {
            return true;
        }
        if self.present[&a].meets(&self.present[&b]) {
            return false;
        }
        let gone = self.present.remove(&b).expect("a home knows where it is used");
        self.present.get_mut(&a).expect("a home knows where it is used").union_with(&gone);
        self.parent.insert(b, a);
        true
    }

    pub fn stays_home<M: Machine>(&mut self, f: &MFunc<M>, fl: &Flow, live: &Live, v: VReg, at: MBlock, born_in_memory: &[bool]) -> bool {
        if self.known.is_empty() {
            self.known = vec![Lives::Unknown; f.vregs.len()];
            self.read = vec![0.0; f.vregs.len()];
            for d in f.blocks.iter() {
                for i in d.insts.clone() {
                    let ins = &f.insts[i as usize];
                    f.opnds(ins)[ins.ndefs as usize..].iter().for_each(|o| self.read[o.v.0 as usize] += d.freq);
                }
            }
            self.passed = passed(f);
            self.passed.sort_by_key(|p| p.0);
        }
        match self.known[v.0 as usize] {
            Lives::InRegisters => return false,
            Lives::AtHome => return true,
            Lives::Unknown => {}
        }
        self.known[v.0 as usize] = Lives::InRegisters;
        let from = self.passed.partition_point(|p| p.0 < v);
        let to = self.passed.partition_point(|p| p.0 <= v);
        let (mut home, mut all) = (0.0, self.read[v.0 as usize]);
        for k in from..to {
            let (_, p, freq) = self.passed[k];
            all += freq;
            let b = live.def_block[p.0 as usize];
            let there = p != v && alike(f, v, p) && if b <= at { born_in_memory[p.0 as usize] } else { !fl.is_header(b) && self.stays_home(f, fl, live, p, at, born_in_memory) };
            if there && self.join(live, p, v) {
                home += freq;
            }
        }
        let stays = home > 0.0 && home >= all * MOSTLY;
        if stays {
            self.known[v.0 as usize] = Lives::AtHome;
        }
        stays
    }

    pub fn share<M: Machine>(&mut self, f: &MFunc<M>, live: &Live, born_in_memory: &[bool], housed: impl Fn(VReg) -> bool) {
        if !born_in_memory.contains(&true) {
            return;
        }
        let mut pairs = vec![];
        for d in f.blocks.iter() {
            for s in &f.succs[d.succs] {
                let params = &f.regs[f.blocks[s.block].params];
                for (&a, &p) in f.regs[s.args].iter().zip(params) {
                    if a != p && born_in_memory[p.0 as usize] && housed(a) && housed(p) && alike(f, a, p) && !(self.of(a) == self.of(p) && self.parent.contains_key(&a)) {
                        pairs.push((a, p, d.freq * s.prob));
                    }
                }
            }
        }
        if pairs.is_empty() || pairs.len() * f.blocks.len() > MOST_BITS {
            return;
        }
        pairs.sort_by(|x, y| y.2.total_cmp(&x.2).then((x.0, x.1).cmp(&(y.0, y.1))));
        let all: Vec<VReg> = pairs.iter().flat_map(|p| [p.0, p.1]).collect();
        self.learn_all(live, &all, f.vregs.len());
        for (a, p, _) in pairs {
            self.join(live, p, a);
        }
    }
}

