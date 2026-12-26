use crate::flow::{Flow, LoopSpan, NO_LOOP};
use crate::live::{LOOP_EXIT, Live};
use crate::machine::Machine;
use crate::mir::*;
use crate::resolve::FOLDED;
use crate::spill::{MEM, Plan, Pressure, SELDOM, is_too_much};
use dream_base::FxHashMap;

const CHEAP: f32 = 0.5;
pub const CLEARLY: f32 = 0.98;

pub type Limited = [Option<Vec<VReg>>; CLASSES];

#[derive(Default)]
pub struct Residents {
    of: FxHashMap<u32, Limited>,
}

struct Wanted {
    v: VReg,
    dist: u32,
    variable: bool,
    each_turn: f32,
}

impl Residents {
    pub fn at(&self, l: u32) -> Option<&Limited> {
        self.of.get(&l)
    }
    pub fn keep_where(&mut self, fl: &Flow, before: &[f32], after: &[f32], enough: f32) -> bool {
        let all = self.of.len();
        self.of.retain(|l, _| {
            let l = &fl.loops[*l as usize];
            let sum = |of: &[f32]| of[l.start as usize..=l.end as usize].iter().sum::<f32>();
            sum(after) < sum(before) * enough
        });
        self.of.len() == all
    }
    pub fn is_empty(&self) -> bool {
        self.of.is_empty()
    }

    pub fn choose<M: Machine>(f: &MFunc<M>, fl: &Flow, live: &Live, pressure: &Pressure, plan: &Plan) -> Residents {
        let mut chosen = Residents::default();
        let mut fetched = vec![[0.0f32; CLASSES]; fl.loops.len()];
        for r in plan.reloads.iter().map(|r| &plan.frags[*r as usize]) {
            let l = fl.loop_of[r.block];
            if let Some(sum) = fetched.get_mut(l as usize) {
                sum[f.class(r.v) as usize] += f.blocks[r.block].freq;
            }
        }
        for (b, d) in f.blocks.iter_enumerated() {
            let Some(sum) = fetched.get_mut(fl.loop_of[b] as usize) else { continue };
            for i in d.insts.clone() {
                let ins = &f.insts[i as usize];
                let uses = ins.range().zip(f.opnds(ins)).skip(ins.ndefs as usize);
                uses.filter(|(k, _)| plan.op_frag[*k] == MEM).for_each(|(_, o)| sum[f.class(o.v) as usize] += FOLDED * d.freq);
            }
        }
        let mut outer = vec![false; fl.loops.len()];
        for l in fl.loops.iter().filter(|l| l.parent != NO_LOOP) {
            outer[l.parent as usize] = true;
        }
        for (i, l) in fl.loops.iter().enumerate().filter(|(i, _)| !outer[*i]) {
            let turns = f.blocks[MBlock(l.start)].freq;
            if fetched[i].iter().all(|sum| *sum < turns * SELDOM) || pressure.calls_in(f, l) {
                continue;
            }
            let mut wanted = wanted(f, fl, live, l);
            if wanted.is_empty() || is_too_much(l, wanted.len(), fl) {
                continue;
            }
            count(f, fl, l, &mut wanted);
            let mut limited = Limited::default();
            for c in f.classes().filter(|c| fetched[i][*c] >= turns * SELDOM) {
                let k = plan.room[c] as usize;
                let room = k.saturating_sub(made_inside(f, live, pressure, l, &wanted, c));
                let mut of_class: Vec<&Wanted> = wanted.iter().filter(|w| f.class(w.v) as usize == c).collect();
                if room == 0 || of_class.len() <= room {
                    continue;
                }
                of_class.sort_by(|a, b| b.each_turn.total_cmp(&a.each_turn).then((a.dist, a.v).cmp(&(b.dist, b.v))));
                let mut kept: Vec<VReg> = of_class[..room].iter().map(|w| w.v).collect();
                kept.sort_unstable();
                limited[c] = Some(kept);
            }
            if limited.iter().any(Option::is_some) {
                chosen.of.insert(i as u32, limited);
            }
        }
        chosen
    }
}

pub fn fetched<M: Machine>(f: &MFunc<M>, fl: &Flow, plan: &Plan) -> Vec<f32> {
    let mut of = plan.fetches_by_block(f, fl);
    for (d, sum) in f.blocks.iter().zip(&mut of) {
        let places = d.insts.clone().flat_map(|i| f.insts[i as usize].range());
        *sum += FOLDED * d.freq * places.filter(|k| plan.op_frag[*k] == MEM).count() as f32;
    }
    of
}

fn wanted<M: Machine>(f: &MFunc<M>, fl: &Flow, live: &Live, l: &LoopSpan) -> Vec<Wanted> {
    let header = MBlock(l.start);
    debug_assert!(fl.is_header(header));
    let variables = f.regs[f.blocks[header].params].iter().map(|v| Wanted { v: *v, dist: 0, variable: true, each_turn: 0.0 });
    let others = live.at(header).iter().filter(|e| e.dist < LOOP_EXIT).map(|e| Wanted { v: e.v, dist: e.dist, variable: false, each_turn: 0.0 });
    variables.chain(others).collect()
}

fn made_inside<M: Machine>(f: &MFunc<M>, live: &Live, pressure: &Pressure, l: &LoopSpan, wanted: &[Wanted], c: usize) -> usize {
    let turns = f.blocks[MBlock(l.start)].freq;
    let mut from_outside: Vec<VReg> = wanted.iter().map(|w| w.v).filter(|v| f.class(*v) as usize == c && !f.vregs[*v].is_remat()).collect();
    from_outside.extend(live.at(MBlock(l.start)).iter().filter(|e| e.dist >= LOOP_EXIT && f.class(e.v) as usize == c && !f.vregs[e.v].is_remat()).map(|e| e.v));
    from_outside.sort_unstable();
    let often = (l.start..=l.end).map(MBlock).filter(|b| f.blocks[*b].freq >= turns * SELDOM);
    let made = often.map(|b| {
        let here = match b.0 == l.start {
            true => from_outside.len(),
            false => live.at(b).iter().filter(|e| from_outside.binary_search(&e.v).is_ok()).count(),
        };
        (pressure.block[b.0 as usize][c] as usize).saturating_sub(here)
    });
    made.max().unwrap_or(0)
}

fn count<M: Machine>(f: &MFunc<M>, fl: &Flow, l: &LoopSpan, wanted: &mut [Wanted]) {
    let header = MBlock(l.start);
    let n = wanted.len();
    let inside = |b: MBlock| (l.start..=l.end).contains(&b.0);
    let mut of: FxHashMap<VReg, usize> = wanted.iter().enumerate().map(|(k, w)| (w.v, k)).collect();
    for b in (l.start + 1..=l.end).map(MBlock) {
        for (i, &p) in f.regs[f.blocks[b].params].iter().enumerate() {
            let came = fl.preds(b).iter().find_map(|(_, s)| of.get(&f.regs[f.succs.raw[*s as usize].args][i]).copied());
            if let Some(k) = came.filter(|k| wanted[*k].variable) {
                of.insert(p, k);
            }
        }
    }
    let blocks = (l.end - l.start + 1) as usize;
    let mut used = vec![0.0f32; blocks * n];
    let mut changed = vec![0.0f32; n];
    for i in (0..blocks).rev() {
        let b = MBlock(l.start + i as u32);
        let (rest, later) = used.split_at_mut((i + 1) * n);
        let row = &mut rest[i * n..];
        for s in f.succs[f.blocks[b].succs].iter().filter(|s| inside(s.block)) {
            for (a, p) in f.regs[s.args].iter().zip(&f.regs[f.blocks[s.block].params]) {
                let (from, to) = (of.get(a), of.get(p));
                if from != to {
                    from.into_iter().for_each(|k| row[*k] = (row[*k] + s.prob).min(1.0));
                    to.into_iter().for_each(|k| changed[*k] += f.blocks[b].freq * s.prob);
                }
            }
            if s.block > b {
                let at = (s.block.0 - b.0 - 1) as usize * n;
                row.iter_mut().zip(&later[at..]).for_each(|(x, y)| *x = (*x + s.prob * y).min(1.0));
            }
        }
        for i in f.blocks[b].insts.clone() {
            let ins = &f.insts[i as usize];
            f.opnds(ins)[ins.ndefs as usize..].iter().filter_map(|o| of.get(&o.v)).for_each(|k| row[*k] = 1.0);
        }
    }
    for (k, w) in wanted.iter_mut().enumerate() {
        let cheap = f.vregs[w.v].is_remat() && f.class(w.v) == Class::Gpr;
        w.each_turn = used[k] * if cheap { CHEAP } else { 1.0 } + changed[k] / f.blocks[header].freq;
    }
}
