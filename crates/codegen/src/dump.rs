use crate::mir::*;
use crate::resolve::{Allocation, Loc, Step};
use std::fmt::Write;

fn loc<M: Machine>(l: Loc) -> String {
    match l {
        Loc::None => "-".into(),
        Loc::Reg(r) => M::name(r),
        Loc::Spill(k) => format!("spill{k}"),
        Loc::In(o) => format!("in+{o}"),
        Loc::Remat(k) => format!("remat{k}"),
    }
}
fn steps<M: Machine>(out: &mut String, s: &[Step]) {
    for m in s {
        let sign = if m.swap { "<->" } else { "<-" };
        writeln!(out, "      {} {sign} {}", loc::<M>(m.dst), loc::<M>(m.src)).unwrap();
    }
}

pub fn dump<M: Machine>(f: &MFunc<M>, a: Option<&Allocation>) -> String {
    let mut o = String::new();
    for (k, r) in f.remats.iter().enumerate() {
        writeln!(o, "remat{k} = {r:?}").unwrap();
    }
    for (b, d) in f.blocks.iter_enumerated() {
        writeln!(o, "{b}{:?} freq {:.3} depth {}", &f.regs[d.params], d.freq, d.depth).unwrap();
        for i in d.insts.clone() {
            if let Some(a) = a
                && let Some(x) = a.before.iter().find(|x| x.0 == i)
            {
                steps::<M>(&mut o, &a.steps[x.1 as usize..x.2 as usize]);
            }
            let ins = &f.insts[i as usize];
            write!(o, "  {i:4} {:?}.{}", ins.op, ins.size).unwrap();
            if ins.vop != M::Vop::default() {
                write!(o, " {}", M::shown(ins.vop)).unwrap();
            }
            if ins.sub != 0 {
                write!(o, " sub={}", ins.sub).unwrap();
            }
            for (k, j) in ins.range().enumerate() {
                let p = &f.ops[j];
                let role = if k < ins.ndefs as usize {
                    "def "
                } else if k == ins.mbase as usize {
                    "base "
                } else if k == ins.mindex as usize {
                    "index "
                } else {
                    ""
                };
                write!(o, ", {role}{}", p.v).unwrap();
                match p.con {
                    Con::Reg => {}
                    Con::Fixed => write!(o, "={}", M::name(p.preg())).unwrap(),
                    Con::Tied => write!(o, "~{:b}", p.arg).unwrap(),
                }
                if let Some(r) = f.vregs.raw.get(p.v.0 as usize).filter(|d| d.is_remat()) {
                    write!(o, "(remat{})", r.remat).unwrap();
                }
                if let Some(a) = a {
                    write!(o, ":{}", loc::<M>(a.loc[j])).unwrap();
                }
            }
            if ins.has(MInst::<M>::HAS_MEM) {
                write!(o, " [{:?}{} *{} {:+}]{}", ins.msym, ins.mtarget, ins.mscale, ins.disp, if ins.has(MInst::<M>::EACH) { " to each" } else { "" }).unwrap();
            }
            if ins.has(MInst::<M>::HAS_IMM) || ins.imm != 0 {
                write!(o, " imm={}", ins.imm).unwrap();
            }
            o.push('\n');
        }
        for k in d.succs.range() {
            let s = &f.succs.raw[k];
            writeln!(o, "    -> {}{:?} {:.3}", s.block, &f.regs[s.args], s.prob).unwrap();
            if let Some(a) = a {
                steps::<M>(&mut o, a.edge(k as u32));
            }
        }
    }
    o
}
