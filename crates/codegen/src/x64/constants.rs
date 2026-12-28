use super::{MInst, Op, X64};
use crate::mir::{ConstLoad, MFunc, Remat};
use crate::resolve::Loc;
use crate::rodata::Rodata;
use crate::x64::wide::has_masks;
use dream_base::FxHashMap;
use dream_cpu::Cpu;
use dream_x64::asm::{Vop, vop};
use dream_x64::obj::{Code, RelocTarget};
use std::cell::RefCell;

const MOST_SHARED: usize = 1024;

#[derive(Default)]
pub struct Notes {
    least: RefCell<Vec<usize>>,
    pub each: Option<usize>,
}

impl Notes {
    pub fn begin(&mut self, r: &Rodata) {
        *self.least.borrow_mut() = vec![0; r.places.len()];
    }
    pub fn needs_whole(&self, r: &Rodata, off: u32) {
        self.needs(r, off, r.at(r.place(off)).len());
    }
    pub fn needs(&self, r: &Rodata, off: u32, bytes: usize) {
        let least = &mut self.least.borrow_mut()[r.place(off)];
        *least = bytes.max(*least);
    }
}

fn period(data: &[u8]) -> usize {
    [4, 8, 16, 32].into_iter().find(|w| *w < data.len() && data.chunks(*w).all(|c| *c == data[..*w])).unwrap_or(data.len())
}

fn period_at(r: &Rodata, off: u32) -> usize {
    period(r.at(r.place(off)))
}

pub fn load_for_all(r: &Rodata, off: u32, bytes: u8) -> Option<Vop> {
    if r.at(r.place(off)).len() != bytes as usize {
        return None;
    }
    match period_at(r, off) {
        4 => Some(vop::VBROADCASTSS),
        8 if bytes == 16 => Some(vop::VMOVDDUP),
        8 => Some(vop::VBROADCASTSD),
        16 if bytes > 16 => Some(vop::VBROADCASTF128),
        _ => None,
    }
}

pub fn read_for_each_lane(f: &MFunc<X64>, cpu: &Cpu, i: &MInst, locs: &[Loc]) -> Option<(Vop, usize)> {
    if !has_masks(cpu) || i.has(MInst::HAS_MEM) || i.size < 16 || !matches!(i.op, Op::V2 | Op::V3 | Op::VTernary | Op::Fma) {
        return None;
    }
    let off = locs.iter().find_map(|l| match l {
        Loc::Remat(k) => match f.remats[*k as usize] {
            Remat::Rodata { off, load: ConstLoad::Full } => Some(off),
            _ => None,
        },
        _ => None,
    })?;
    if f.rodata.at(f.rodata.place(off)).len() != i.size as usize {
        return None;
    }
    let (needed, o) = (period_at(&f.rodata, off), i.vop);
    let lane = match i.op {
        Op::Fma if i.sub & 4 != 0 => return None,
        Op::Fma => 4 + (i.sub & 8) as usize / 2,
        _ => o.lane_for_each()? as usize,
    };
    let of_words = match o {
        vop::VPAND => vop::VPANDQ,
        vop::VPANDN => vop::VPANDNQ,
        vop::VPOR => vop::VPORQ,
        vop::VPXOR => vop::VPXORQ,
        _ => o,
    };
    match needed {
        _ if needed <= lane => Some((o, lane)),
        8 if i.op != Op::Fma && of_words != o && i.mmask == crate::mir::NO_OPND => Some((of_words, 8)),
        _ => None,
    }
}

pub fn settle(c: &mut Code, r: &Rodata, notes: &Notes) {
    let old = r.bytes.len();
    if old == 0 {
        return;
    }
    let least = notes.least.borrow();
    let mut used = vec![false; r.places.len()];
    for x in c.relocs.iter() {
        if let RelocTarget::Rodata(t) = x.target
            && (t as usize) < old
        {
            used[r.place(t)] = true;
        }
    }
    let kept = |k: usize| {
        let data = r.at(k);
        &data[..if data.len() < 16 { data.len() } else { period(data).max(least[k]) }]
    };
    let mut order: Vec<usize> = (0..r.places.len()).filter(|k| used[*k]).collect();
    order.sort_by_key(|k| std::cmp::Reverse(kept(*k).len()));
    let mut pool: Vec<u8> = vec![];
    let mut align = 1;
    let mut inside: FxHashMap<&[u8], u32> = FxHashMap::default();
    let mut moved = vec![0; r.places.len()];
    for k in order {
        let data = kept(k);
        moved[k] = match inside.get(data) {
            Some(&at) => at,
            None => {
                let own = data.len().next_power_of_two().min(64);
                pool.resize(pool.len().next_multiple_of(own), 0);
                align = align.max(own);
                let at = pool.len() as u32;
                pool.extend_from_slice(data);
                if at as usize <= MOST_SHARED {
                    for n in [4, 8, 16, 32] {
                        data.chunks_exact(n).enumerate().for_each(|(j, part)| _ = inside.entry(part).or_insert(at + (j * n) as u32));
                    }
                }
                inside.entry(data).or_insert(at);
                at
            }
        };
    }
    let rest = &c.rodata[old..];
    let first = old.next_multiple_of(8).min(c.rodata.len()) - old;
    if !rest.is_empty() {
        pool.resize(pool.len().next_multiple_of(8), 0);
        align = align.max(8);
    }
    let (from, to) = ((old + first) as u32, pool.len() as u32);
    pool.extend_from_slice(&rest[first..]);
    for x in c.relocs.iter_mut() {
        if let RelocTarget::Rodata(t) = &mut x.target {
            *t = if (*t as usize) < old {
                let k = r.place(*t);
                moved[k] + *t - r.places[k].0
            } else {
                *t - from + to
            };
        }
    }
    c.rodata_relocs.iter_mut().for_each(|x| x.offset = x.offset - from + to);
    c.rodata = pool.into();
    c.rodata_align = align as u32;
}
