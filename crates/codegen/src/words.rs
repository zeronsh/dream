use crate::mir::*;

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Code(pub u32);

pub const fn layout<const N: usize>(shifts: [u32; N]) -> i32 {
    let mut all = 0;
    let mut i = 0;
    while i < N {
        all |= shifts[i] << (5 * i);
        i += 1;
    }
    all as i32
}

pub fn registers(w: u32, layout: i32, fields: impl Iterator<Item = u32>) -> u32 {
    let mut at = layout as u32;
    fields.fold(w, |w, r| {
        let w = w | r << (at & 31);
        at >>= 5;
        w
    })
}

const PLACES: usize = 64;

pub fn share<M: Machine<Vop = Code>>(f: &mut MFunc<M>) {
    let mut seen = [(u32::MAX, 0u32); PLACES];
    let mut same: Vec<(VReg, VReg)> = vec![];
    let mut gone: Vec<u32> = vec![];
    for b in 0..f.blocks.len() {
        for k in f.blocks[MBlock(b as u32)].insts.clone() {
            let i = &f.insts[k as usize];
            if i.op == M::Op::COPY && i.flags == 0 {
                let r = i.ops as usize;
                let from = known(&same, f.ops[r + 1].v);
                let (d, s) = (f.ops[r], f.ops[r + 1]);
                let plain = d.con == Con::Reg && s.con == Con::Reg && !f.vregs[d.v].is_remat() && !f.vregs[from].is_remat();
                if plain && f.class(d.v) == f.class(from) && f.vregs[from].bytes >= f.vregs[d.v].bytes {
                    same.push((d.v, from));
                    gone.push(k);
                }
                continue;
            }
            if !i.op.is_plain() || i.ndefs != 1 || i.flags != 0 {
                continue;
            }
            for o in &mut f.ops[i.ops as usize + 1..i.ops as usize + i.n()] {
                o.v = known(&same, o.v);
            }
            let ops = f.opnds(i);
            if ops[0].con != Con::Reg || f.vregs[ops[0].v].is_remat() {
                continue;
            }
            let mut h = i.vop.0 ^ (i.disp as u32) << 7;
            ops[1..].iter().for_each(|o| h = (h ^ o.v.0).wrapping_mul(0x9e37_79b1));
            let place = &mut seen[h as usize >> (32 - PLACES.ilog2())];
            if place.0 == b as u32 {
                let j = &f.insts[place.1 as usize];
                let before = f.opnds(j);
                let equal = j.vop == i.vop && j.disp == i.disp && j.imm == i.imm && j.sub == i.sub && before.len() == ops.len() && before[1..].iter().zip(&ops[1..]).all(|(x, y)| x.v == y.v);
                if equal && f.vregs[before[0].v].bytes == f.vregs[ops[0].v].bytes {
                    same.push((ops[0].v, before[0].v));
                    gone.push(k);
                    continue;
                }
            }
            *place = (b as u32, k);
        }
    }
    if gone.is_empty() {
        return;
    }
    let mut now: Vec<VReg> = f.vregs.ids().collect();
    for (v, to) in same {
        now[v.0 as usize] = now[to.0 as usize];
    }
    let renamed = |v: VReg| if v.is_some() { now[v.0 as usize] } else { v };
    f.ops.iter_mut().for_each(|o| o.v = renamed(o.v));
    f.regs.raw.iter_mut().for_each(|v| *v = renamed(*v));
    let mut gone = gone.into_iter().peekable();
    let mut to = 0;
    for d in f.blocks.iter_mut() {
        let start = to;
        for k in d.insts.clone() {
            if gone.next_if_eq(&k).is_none() {
                f.insts[to as usize] = f.insts[k as usize];
                to += 1;
            }
        }
        d.insts = start..to;
    }
    f.insts.truncate(to as usize);
}

fn known(same: &[(VReg, VReg)], v: VReg) -> VReg {
    same.iter().rev().take(PLACES).find(|s| s.0 == v).map_or(v, |s| s.1)
}
