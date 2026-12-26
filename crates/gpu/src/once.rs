use dream_base::FxHashMap;
use dream_ir::cfg::Cfg;
use dream_ir::{Block, Callee, Def, FuncId, Function, Inst, InstId, Value};

pub fn ask_for_a_size_once(f: &mut Function, is_size: &[bool]) {
    let cfg = Cfg::compute(f);
    let mut asked: FxHashMap<(FuncId, Vec<Value>), Vec<(Block, InstId)>> = FxHashMap::default();
    for &b in &cfg.rpo {
        for &i in &f.blocks[b].insts {
            let Inst::Call(Callee::Func(g), args) = f.insts[i].op else { continue };
            let args = f.vals[args].to_vec();
            if !is_size[g.0 as usize] || !args.iter().all(|v| matches!(f.values[*v].def, Def::Param(Function::ENTRY, _))) {
                continue;
            }
            asked.entry((g, args)).or_default().push((b, i));
        }
    }
    let mut now: FxHashMap<Value, Value> = FxHashMap::default();
    let mut asked: Vec<Vec<(Block, InstId)>> = asked.into_values().collect();
    asked.sort_unstable_by_key(|all| all[0].1.0);
    for all in asked.iter().filter(|all| all.len() > 1) {
        let (first, kept) = all[0];
        let home = all.iter().fold(first, |at, (b, _)| cfg.common_dominator(at, *b));
        for (b, i) in all {
            if *i != kept || home != first {
                f.blocks[*b].insts.retain(|x| x != i);
            }
            if *i != kept {
                now.extend(f.insts[*i].results().zip(f.insts[kept].results()));
            }
        }
        if home != first {
            f.blocks[home].insts.push(kept);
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
