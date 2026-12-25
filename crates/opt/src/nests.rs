use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::claims::Claims;
use dream_ir::*;

pub const JOIN_NESTS: Pass = Pass { name: "join-nests", run };

const MAX_DEPTH: u32 = 6;
const NARROW: u64 = 64;

fn run(body: &mut Body) -> Change {
    let mut changed = false;
    loop {
        let loops = body.loops();
        if loops.loops.len() < 2 {
            break;
        }
        let cfg = body.cfg();
        let claims = Claims::such(&body.f, |b, _| loops.of[b].is_some() && loops.loops[loops.of[b]].header == b);
        let Some((outer, inner)) = loops.loops.ids().find_map(|l| Some((loops.loops[l].header, continued(&body.f, &claims, &cfg, &loops, l)?))) else { break };
        claims.forget(&mut body.f);
        join(&mut body.f, &cfg, outer, inner);
        body.invalidate(Change::Cfg);
        changed = true;
    }
    Change::cfg(changed)
}

fn continued(f: &Function, claims: &Claims, cfg: &Cfg, loops: &Loops, l: LoopId) -> Option<Block> {
    let h = loops.loops[l].header;
    let Term::Jump(t) = f.blocks[h].term else { return None };
    if claims.size(f, &[h]) > 0 || t.block == h {
        return None;
    }
    let inner = loops.loops.ids().find(|i| loops.loops[*i].parent == l && loops.loops[*i].header == t.block)?;
    let entered_once = cfg.preds[t.block].iter().all(|p| *p == h || loops.contains(inner, *p));
    let plain = |b: Block| cfg.preds[b].iter().all(|p| !matches!(f.blocks[*p].term, Term::Invoke { .. }));
    let from_header = |v: &Value| matches!(f.values[*v].def, Def::Param(b, _) if b == h);
    let args = &f.vals[t.args];
    let resumes = args.iter().any(from_header) && args.iter().all(from_header);
    (entered_once && plain(h) && plain(t.block) && resumes && ends_soon(f, loops, inner)).then_some(t.block)
}

fn ends_soon(f: &Function, loops: &Loops, l: LoopId) -> bool {
    loops.loops[l].blocks.iter().any(|b| match f.blocks[*b].term {
        Term::Br { cond, then, els, .. } => {
            let (stays, leaves) = (loops.contains(l, then.block), loops.contains(l, els.block));
            stays != leaves && (counts_down(f, loops.loops[l].header, cond) || reads(f, loops, l, cond, 0) && !rare(f, cond, !stays, 0))
        }
        _ => false,
    })
}

fn counts_down(f: &Function, header: Block, cond: Value) -> bool {
    match f.def_inst(cond) {
        Some(Inst::Cmp(Cc::Eq | Cc::Ne, x, z)) => f.as_iconst(z) == Some(0) && matches!(f.values[x].def, Def::Param(b, _) if b == header),
        _ => false,
    }
}

fn reads(f: &Function, loops: &Loops, l: LoopId, v: Value, depth: u32) -> bool {
    let Def::Inst(_, _) = f.values[v].def else { return false };
    let Some(op) = f.def_inst(v) else { return false };
    if let Inst::Load(..) = op {
        return true;
    }
    if depth >= MAX_DEPTH || !op.is_pure() {
        return false;
    }
    let mut found = false;
    f.operands(&op, |x| found |= reads(f, loops, l, x, depth + 1));
    found
}

fn rare(f: &Function, cond: Value, when: bool, depth: u32) -> bool {
    match f.def_inst(cond) {
        Some(Inst::Un(UnOp::Not, x)) => rare(f, x, !when, depth),
        Some(Inst::Bin(op @ (BinOp::Or | BinOp::And), a, b)) if depth < MAX_DEPTH => {
            let (x, y) = (rare(f, a, when, depth + 1), rare(f, b, when, depth + 1));
            if (op == BinOp::Or) == when { x && y } else { x || y }
        }
        Some(Inst::Cmp(cc, a, b)) => match if when { cc } else { cc.negate() } {
            Cc::Eq => !narrow(f, a) && !narrow(f, b),
            Cc::Slt => f.ty(a) == Type::I8 && f.as_iconst(b) == Some(0),
            Cc::Ugt | Cc::Uge => f.ty(a) == Type::I8 && f.as_iconst(b).is_some_and(|c| c as u8 >= 127),
            _ => false,
        },
        _ => false,
    }
}

fn narrow(f: &Function, v: Value) -> bool {
    let small = |c: Value| f.as_iconst(c).is_some_and(|c| (c as u64) < NARROW);
    match f.def_inst(v) {
        Some(Inst::Bin(BinOp::And | BinOp::URem | BinOp::SRem, _, c)) => small(c),
        Some(Inst::Cast(_, _, x)) => narrow(f, x),
        _ => f.ty(v) == Type::B1,
    }
}

fn join(f: &mut Function, cfg: &Cfg, outer: Block, inner: Block) {
    let Term::Jump(entry) = f.blocks[outer].term else { unreachable!() };
    let starts: Vec<Value> = f.vals[entry.args].to_vec();
    let carried = f.blocks[outer].params.clone();
    let mut used: FxHashSet<Value> = FxHashSet::default();
    for b in cfg.rpo.iter().filter(|b| **b != outer) {
        for i in &f.blocks[*b].insts {
            f.operands(&f.insts[*i].op, |v| {
                used.insert(v);
            });
        }
        f.term_operands(&f.blocks[*b].term, |v| {
            used.insert(v);
        });
    }
    let kept: Vec<usize> = (0..carried.len()).filter(|k| used.contains(&carried[*k])).collect();
    let mut repl: FxHashMap<Value, Value> = FxHashMap::default();
    for k in &kept {
        let ty = f.ty(carried[*k]);
        repl.insert(carried[*k], f.add_param(inner, ty));
    }
    let find = |v: Value| repl.get(&v).copied().unwrap_or(v);
    for b in cfg.rpo.iter().filter(|b| **b != outer) {
        for k in 0..f.blocks[*b].insts.len() {
            let i = f.blocks[*b].insts[k];
            f.map_operands(i, find);
        }
        f.map_term_operands(*b, find);
    }
    let own: Vec<Value> = kept.iter().map(|k| repl[&carried[*k]]).collect();
    let position: Vec<usize> = starts.iter().map(|s| carried.iter().position(|c| c == s).unwrap()).collect();
    for b in cfg.rpo.iter().filter(|b| **b != outer) {
        let mut vals = std::mem::take(&mut f.vals);
        f.map_targets(*b, |t| {
            let args: Vec<Value> = if t.block == inner {
                vals[t.args].iter().chain(&own).copied().collect()
            } else if t.block == outer {
                position.iter().chain(&kept).map(|k| vals[t.args][*k]).collect()
            } else {
                return t;
            };
            Target { block: inner, args: vals.extend(args) }
        });
        f.vals = vals;
    }
    f.blocks[outer].term = Term::Unreachable;
}
