use dream_base::Span;
use dream_ir::cfg::LoopId;
use dream_ir::{BinOp, CastOp, Cc, Def, Function, Inst, Term, Value};
use dream_opt::loops::canon;
use dream_opt::loops::edit::Emit;
use dream_opt::loops::known::Known;
use dream_opt::loops::scev::{Nest, edge_args};
use dream_opt::loops::small::in_two_versions;

const MOST_TURNS: i64 = 64;
const MOST_LOOKS: u32 = 4;
const MOST_REPEATED: usize = 100;

fn most_of(f: &Function, n: &Nest, v: Value, depth: u32) -> Option<i64> {
    let all = |all: &[Value]| all.iter().map(|x| most_of(f, n, *x, depth.checked_sub(1)?)).try_fold(0, |most, x| Some(x?.max(most)));
    match f.values[v].def {
        Def::Param(Function::ENTRY, _) => None,
        Def::Param(b, k) => {
            let ways: Vec<Value> = n.cfg.preds[b].iter().filter_map(|p| edge_args(f, *p, b).get(k as usize).copied()).collect();
            all(&ways)
        }
        _ => match f.def_inst(v)? {
            Inst::Iconst(_, k) => (0..=MOST_TURNS).contains(&k).then_some(k),
            Inst::Cast(CastOp::Zext, _, x) => all(&[x]),
            Inst::Bin(BinOp::UMin, a, b) => [a, b].into_iter().filter_map(|x| f.as_iconst(x)).min(),
            Inst::Select(_, a, b) => all(&[a, b]),
            _ => None,
        },
    }
}

fn rest_of(f: &Function, v: Value, whole: i64, depth: u32) -> bool {
    let is_less = |v: Value, by: i64| f.as_iconst(v).is_some_and(|k| (0..=whole - by).contains(&k));
    match f.def_inst(v) {
        Some(Inst::Bin(BinOp::And, _, k)) => is_less(k, 1),
        Some(Inst::Bin(BinOp::URem, _, k)) => is_less(k, 0) && f.as_iconst(k) != Some(0),
        Some(Inst::Select(_, a, b)) if depth > 0 => rest_of(f, a, whole, depth - 1) && rest_of(f, b, whole, depth - 1),
        _ => is_less(v, 1),
    }
}

fn whole_or_rest(f: &Function, v: Value) -> Option<(i64, Value)> {
    let v = if let Some(Inst::Cast(CastOp::Zext, _, x)) = f.def_inst(v) { x } else { v };
    let Some(Inst::Select(c, whole, rest)) = f.def_inst(v) else { return None };
    let whole = f.as_iconst(whole).filter(|k| (2..=MOST_TURNS).contains(k))?;
    rest_of(f, rest, whole, MOST_LOOKS).then_some((whole, c))
}

fn most_turns(f: &Function, n: &Nest, l: LoopId) -> Option<(Value, i64, Option<Value>)> {
    let shape = n.shape[l].as_ref()?;
    let blocks = &n.loops.loops[l].blocks;
    let size: usize = blocks.iter().map(|b| f.blocks[*b].insts.len()).sum();
    if !shape.innermost || size > MOST_REPEATED || f.blocks[shape.pre].cold || f.blocks[shape.header].cold {
        return None;
    }
    shape.exits.iter().find_map(|(from, _)| {
        let Term::Br { cond, .. } = f.blocks[*from].term else { return None };
        let Some(Inst::Cmp(_, x, y)) = f.def_inst(cond) else { return None };
        [x, y].into_iter().filter(|v| !n.defined_in(l, *v)).find_map(|v| {
            if let Some((whole, asked)) = whole_or_rest(f, v) {
                return Some((v, whole, Some(asked)));
            }
            let most = most_of(f, n, v, MOST_LOOKS).filter(|_| f.as_iconst(v).is_none())?;
            (2..=MOST_TURNS).contains(&most).then_some((v, most, None))
        })
    })
}

pub fn parts_at_once(f: &mut Function) {
    let mut k = Known::default();
    if k.cfg(f).1.loops.is_empty() {
        return;
    }
    canon::run(f, &mut k);
    let n = k.take(f);
    let found: Vec<(LoopId, Value, i64, Option<Value>)> = n.loops.loops.ids().filter_map(|l| most_turns(f, &n, l).map(|(v, most, asked)| (l, v, most, asked))).collect();
    for (l, v, most, asked) in found {
        let pre = n.shape[l].as_ref().unwrap().pre;
        let ty = f.ty(v);
        let mut e = Emit::new(f, Span::NONE);
        let all = e.ins(Inst::Iconst(ty, most));
        let fits = asked.unwrap_or_else(|| e.ins(Inst::Cmp(Cc::Eq, v, all)));
        e.append_to(pre);
        in_two_versions(f, &n, l, fits);
        for &b in &n.loops.loops[l].blocks {
            for i in f.blocks[b].insts.clone() {
                f.map_operands(i, |x| if x == v { all } else { x });
            }
            f.map_term_operands(b, |x| if x == v { all } else { x });
        }
    }
}
