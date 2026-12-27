use crate::shader::{Access, Input};
use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::{Block, CastOp, Def, Function, Inst, InstId, Type, Value};

const AT_ONCE: i64 = 16;

struct Read {
    block: Block,
    inst: InstId,
    within: i64,
}

pub fn home(f: &Function, mut p: Value, off: i64) -> Option<(u32, Vec<(Value, u32)>, i64)> {
    let mut at = off;
    let mut terms = vec![];
    loop {
        match f.def_inst(p) {
            Some(Inst::Addr { base, index, scale, disp }) => {
                at += disp as i64;
                if index.is_some() {
                    let own = if let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(index) && f.ty(x) == Type::I32 { x } else { index };
                    terms.push((own, scale as u32));
                }
                p = base;
            }
            Some(_) => return None,
            None => {
                terms.sort_unstable_by_key(|t| (t.0.0, t.1));
                return if let Def::Param(Function::ENTRY, k) = f.values[p].def { Some((k, terms, at)) } else { None };
            }
        }
    }
}

pub fn elements_at_once(f: &mut Function, inputs: &[Input]) {
    let cfg = Cfg::compute(f);
    let mut all: FxHashMap<(u32, Vec<(Value, u32)>, i64), Vec<Read>> = FxHashMap::default();
    for &b in cfg.rpo.iter().filter(|b| !f.blocks[**b].cold) {
        for &inst in &f.blocks[b].insts {
            let Inst::Load(ty, p, off, _) = f.insts[inst].op else { continue };
            let Some((k, terms, at)) = home(f, p, off as i64) else { continue };
            let Some(Input::Buffer { access: Access::Reads, size, .. }) = inputs.get(k as usize) else { continue };
            let size = *size as i64;
            if ty.bytes() != 4 || at % 4 != 0 || size < 8 || terms.is_empty() || terms.iter().any(|t| t.1 as i64 % size != 0) {
                continue;
            }
            let part = at.div_euclid(size) * size + at.rem_euclid(size) / AT_ONCE * AT_ONCE;
            all.entry((k, terms, part)).or_default().push(Read { block: b, inst, within: at });
        }
    }
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    let mut all: Vec<Vec<Read>> = all.into_values().collect();
    all.sort_unstable_by_key(|reads| reads[0].inst.0);
    for reads in &all {
        let first = &reads[0];
        let Inst::Load(_, from, off, _) = f.insts[first.inst].op else { unreachable!() };
        for r in &reads[1..] {
            if r.block == first.block || !cfg.dominates(first.block, r.block) {
                continue;
            }
            let Inst::Load(ty, _, _, mem) = f.insts[r.inst].op else { unreachable!() };
            let Some(Inst::Addr { base, index, scale, disp }) = f.def_inst(from) else { continue };
            let place = f.make_inst(Inst::Addr { base, index, scale, disp: disp + off + (r.within - first.within) as i32 }, &[f.ty(from)], f.spans[r.inst]);
            let made = f.make_inst(Inst::Load(ty, f.insts[place].first, 0, mem), &[ty], f.spans[r.inst]);
            let own = &mut f.blocks[first.block].insts;
            let at = own.iter().position(|i| *i == first.inst).unwrap() + 1;
            own.splice(at..at, [place, made]);
            f.blocks[r.block].insts.retain(|i| *i != r.inst);
            now.insert(f.insts[r.inst].first, f.insts[made].first);
        }
    }
    if now.is_empty() {
        return;
    }
    let to = |v: Value| now.get(&v).copied().unwrap_or(v);
    for &b in &cfg.rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, to);
        }
        f.map_term_operands(b, to);
    }
}
