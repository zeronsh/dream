use crate::legal::{TROUBLE, declared};
use crate::own::{DROPS, GOES_ON, is_own};
use crate::text::Tongue;
use dream_base::{FxHashMap, FxHashSet, List};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Callee, Cc, Def, FuncId, Function, Inst, InstId, Module, Target, Term, Type, UnOp, Value};
use dream_opt::edit::rename_all;

pub const DROP: &str = "gpu.drop";
pub const BAD: &str = "gpu.bad";

struct Asked {
    of: FxHashSet<usize>,
    fails: bool,
    sums: bool,
}

struct Seen {
    asks: FxHashMap<FuncId, FxHashSet<usize>>,
    may_fail: FxHashSet<FuncId>,
}

fn given(f: &Function, from: Block, to: Block, k: u32) -> Vec<Value> {
    let mut all = vec![];
    f.successors(from, |t| {
        if t.block == to {
            all.push(f.vals[t.args][k as usize]);
        }
    });
    all
}

fn comes_from(m: &Module, f: &Function, seen: &Seen, from: &[Value]) -> Asked {
    let mut all = Asked { of: FxHashSet::default(), fails: false, sums: false };
    let (mut known, mut open) = (FxHashSet::default(), from.to_vec());
    while let Some(v) = open.pop() {
        if !known.insert(v) {
            continue;
        }
        match f.values[v].def {
            Def::Param(Function::ENTRY, k) => {
                all.of.insert(k as usize);
            }
            Def::Param(b, k) => {
                for p in f.blocks.ids() {
                    open.extend(given(f, p, b, k));
                }
            }
            Def::Inst(i, _) => {
                let op = &f.insts[i].op;
                all.fails |= matches!(op, Inst::SlotAddr(..)) || is_own(m, op).is_some_and(|g| seen.may_fail.contains(&g));
                all.sums |= matches!(op, Inst::Ck(..)) || matches!(op, Inst::Bin(b, x, _) if f.ty(*x).is_int() && !matches!(b, BinOp::UMin | BinOp::UMax | BinOp::SMin | BinOp::SMax));
                f.operands(op, |x| open.push(x));
            }
        }
    }
    all
}

fn leaves(f: &Function, c: Value, when: bool, note: &mut Vec<(Cc, Value, Value)>) {
    let is = |v: Value| f.as_iconst(v).map(|k| k & 1 != 0);
    match f.def_inst(c) {
        Some(Inst::Cmp(cc, a, b)) => note.push((if when { cc.negate() } else { cc }, a, b)),
        Some(Inst::Bin(BinOp::Or, a, b)) if when => [a, b].into_iter().for_each(|x| leaves(f, x, when, note)),
        Some(Inst::Bin(BinOp::And, a, b)) if !when => [a, b].into_iter().for_each(|x| leaves(f, x, when, note)),
        Some(Inst::Select(x, a, b)) if is(a) == Some(when) => [(x, true), (b, when)].into_iter().for_each(|(x, when)| leaves(f, x, when, note)),
        Some(Inst::Select(x, a, b)) if is(b) == Some(when) => [(x, false), (a, when)].into_iter().for_each(|(x, when)| leaves(f, x, when, note)),
        Some(Inst::Bin(BinOp::Xor, x, k)) if is(k) == Some(true) => leaves(f, x, !when, note),
        Some(Inst::Un(UnOp::Not, x)) => leaves(f, x, !when, note),
        _ => {}
    }
}

fn counts(f: &Function, cfg: &Cfg, inside: &dyn Fn(Block) -> bool, h: Block, latches: &[Block]) -> Option<Vec<Value>> {
    let stepped = |v: Value| match f.def_inst(v) {
        Some(Inst::Bin(BinOp::Add, x, k)) if f.as_iconst(k) == Some(1) => Some(x),
        _ => None,
    };
    let counter = |v: Value| {
        let of_head = |v: Value| matches!(f.values[v].def, Def::Param(b, _) if b == h).then_some(v);
        let v = of_head(v).or_else(|| stepped(v).and_then(of_head))?;
        let Def::Param(_, k) = f.values[v].def else { return None };
        latches.iter().all(|l| given(f, *l, h, k).into_iter().all(|x| stepped(x) == Some(v))).then_some(k)
    };
    for b in f.blocks.ids().filter(|b| inside(*b) && latches.iter().all(|l| cfg.dominates(*b, *l))) {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        let when = match (inside(then.block), inside(els.block)) {
            (true, false) => false,
            (false, true) => true,
            _ => continue,
        };
        let mut all = vec![];
        leaves(f, cond, when, &mut all);
        for (cc, a, b) in all {
            for (cc, x, limit) in [(cc, a, b), (cc.swap(), b, a)] {
                let is_outside = match f.values[limit].def {
                    Def::Param(p, _) => !inside(p),
                    Def::Inst(i, _) => f.insts[i].op.is_const() || f.blocks.ids().filter(|b| inside(*b)).all(|b| !f.blocks[b].insts.contains(&i)),
                };
                if let Some(k) = counter(x)
                    && matches!(cc, Cc::Ult | Cc::Slt)
                    && is_outside
                {
                    let mut told = vec![limit];
                    for p in cfg.preds[h].iter().filter(|p| !inside(**p)) {
                        told.extend(given(f, *p, h, k));
                    }
                    return Some(told);
                }
            }
        }
    }
    None
}

fn asks_for(m: &Module, f: &Function, seen: &Seen) -> Option<Asked> {
    let cfg = Cfg::compute(f);
    if cfg.has_loops_with_several_entries() {
        return None;
    }
    let loops = Loops::compute(f, &cfg);
    let mut told = vec![];
    for (l, one) in loops.loops.iter_enumerated() {
        let latches: Vec<Block> = cfg.preds[one.header].iter().copied().filter(|p| cfg.dominates(one.header, *p)).collect();
        told.extend(counts(f, &cfg, &|b| loops.contains(l, b), one.header, &latches)?);
    }
    for i in f.blocks.iter().flat_map(|b| &b.insts) {
        let op = &f.insts[*i].op;
        if let (Some(g), Inst::Call(_, args)) = (is_own(m, op), op) {
            let of = seen.asks.get(&g)?;
            told.extend(f.vals[*args].iter().enumerate().filter(|(k, _)| of.contains(k)).map(|(_, v)| *v));
        }
    }
    Some(comes_from(m, f, seen, &told))
}

fn reads_by_index(m: &Module, f: &Function) -> bool {
    f.blocks.iter().flat_map(|b| &b.insts).any(|i| match f.insts[*i].op {
        Inst::Addr { index, .. } => index != Value::NONE && f.as_iconst(index).is_none(),
        Inst::Call(Callee::Func(g), _) => ["gpu.fetch", "gpu.depth"].contains(&&m.decls[g].name[..]),
        _ => false,
    })
}

fn checked(f: &Function, g: FuncId) -> Option<Vec<InstId>> {
    let mut all = vec![];
    for b in f.blocks.iter() {
        for (at, i) in b.insts.iter().enumerate().filter(|(_, i)| matches!(f.insts[**i].op, Inst::Call(Callee::Func(x), _) if x == g)) {
            let node = f.insts[*i];
            let told = Value(node.first.0 + node.count as u32 - 1);
            let mut check = None;
            for c in &b.insts[at + 1..] {
                match f.insts[*c].op {
                    Inst::Check(fine, _) if matches!(f.def_inst(fine), Some(Inst::Cmp(Cc::Eq, x, k)) if x == told && f.as_iconst(k) == Some(0)) => {
                        check = Some(*c);
                        break;
                    }
                    Inst::Store(..) => return None,
                    _ => {}
                }
            }
            all.push(check?);
        }
    }
    Some(all)
}

fn without_last(f: &mut Function, g: FuncId) {
    let mut now: Vec<Value> = f.values.ids().collect();
    let blocks: Vec<Block> = f.blocks.ids().collect();
    for b in blocks.iter().copied() {
        let mut insts = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            let (node, span) = (f.insts[i], f.spans[i]);
            if !matches!(node.op, Inst::Call(Callee::Func(x), _) if x == g) {
                insts.push(i);
                continue;
            }
            let rets: Vec<Type> = node.results().map(|v| f.ty(v)).collect();
            let call = f.make_inst(node.op, &rets[..rets.len() - 1], span);
            let fine = f.make_inst(Inst::Iconst(Type::I32, 0), &[Type::I32], span);
            insts.extend([call, fine]);
            let first = f.insts[call].first.0;
            for (k, v) in node.results().enumerate() {
                now[v.0 as usize] = if k + 1 < rets.len() { Value(first + k as u32) } else { f.insts[fine].first };
            }
        }
        f.blocks[b].insts = insts;
    }
    now.extend((now.len()..f.values.len()).map(|k| Value(k as u32)));
    rename_all(f, blocks, &now);
}

pub fn drop_where_it_fails(m: &mut Module, id: FuncId, own: &[(FuncId, usize)], to: Tongue) {
    let mut seen = Seen { asks: FxHashMap::default(), may_fail: own.iter().filter(|x| x.1 > 0).map(|x| x.0).collect() };
    if seen.may_fail.is_empty() {
        return;
    }
    m.bodies.iter_mut().flatten().for_each(|f| f.compact());
    let (mut bodies, mut goes_on) = (vec![], vec![]);
    for g in own.iter().map(|x| x.0).chain([id]) {
        let f = m.bodies[g].as_ref().unwrap();
        let asked = asks_for(m, f, &seen);
        let all: FxHashSet<usize> = (0..f.sig.params.len()).collect();
        let fits = asked.as_ref().is_some_and(|a| !a.fails) && !(to == Tongue::Metal && reads_by_index(m, f));
        let clean = asked.as_ref().is_some_and(|a| !a.sums);
        seen.asks.insert(g, asked.map_or(all, |a| a.of));
        bodies.push((g, fits));
        if fits && clean {
            goes_on.push(g);
        }
    }
    if to == Tongue::Metal && bodies.iter().any(|(g, _)| reads_by_index(m, m.bodies[*g].as_ref().unwrap())) {
        return;
    }
    let mut dropping = vec![];
    for g in own.iter().map(|x| x.0).filter(|g| seen.may_fail.contains(g)) {
        let mut checks = vec![];
        let fits = bodies.iter().all(|(h, fits)| {
            let found = checked(m.bodies[*h].as_ref().unwrap(), g);
            let is_right = found.as_ref().is_some_and(|c| c.is_empty() || *fits);
            checks.push((*h, found.unwrap_or_default()));
            is_right
        });
        if fits && m.decls[g].sig.rets.len() > 1 {
            dropping.push((g, checks));
        }
    }
    for (g, checks) in dropping {
        for (h, gone) in checks {
            let f = m.bodies[h].as_mut().unwrap();
            f.blocks.iter_mut().for_each(|b| b.insts.retain(|i| !gone.contains(i)));
            without_last(f, g);
        }
        let f = m.bodies[g].as_mut().unwrap();
        for b in f.blocks.ids().collect::<Vec<_>>() {
            if let Term::Ret(l) = f.blocks[b].term {
                let given = f.vals[l].to_vec();
                let given: List<Value> = f.vals.extend(given[..given.len() - 1].iter().copied());
                f.blocks[b].term = Term::Ret(given);
            }
        }
        f.sig.rets.pop();
        let sig = f.sig.clone();
        let d = &mut m.decls[g];
        d.sig = sig;
        d.name += if goes_on.contains(&g) { GOES_ON } else { DROPS };
        d.attrs.pure_ = false;
    }
}

pub fn drop_in_trouble(m: &mut Module) {
    let drop = declared(m, DROP, &[], &[], false);
    let f = m.bodies[FuncId(0)].as_mut().unwrap();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for at in 0..f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[at];
            if matches!(f.insts[i].op, Inst::Call(Callee::Func(g), _) if m.decls[g].name == TROUBLE) {
                f.insts[i].op = Inst::Call(Callee::Func(drop), List::EMPTY);
            }
        }
    }
}

fn fails_at_once(m: &Module, f: &Function, t: Target) -> bool {
    let b = &f.blocks[t.block];
    let drops = |i: &InstId| matches!(f.insts[*i].op, Inst::Call(Callee::Func(g), _) if m.decls[g].name == DROP);
    t.args.is_empty() && matches!(b.term, Term::Ret(_)) && b.insts.iter().any(drops) && b.insts.iter().all(|i| f.insts[*i].op.is_pure() || drops(i))
}

pub fn go_on_after_trouble(m: &mut Module) {
    let bad = declared(m, BAD, &[Type::B1], &[], false);
    let mut f = m.bodies[FuncId(0)].take().unwrap();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let Term::Br { cond, then, els, .. } = f.blocks[b].term else { continue };
        let (is, next) = match (fails_at_once(m, &f, then), fails_at_once(m, &f, els)) {
            (true, false) => (cond, els),
            (false, true) => {
                let one = made(&mut f, b, Inst::Iconst(Type::B1, 1));
                (made(&mut f, b, Inst::Bin(BinOp::Xor, cond, one)), then)
            }
            _ => continue,
        };
        let args = f.vals.extend([is]);
        let i = f.make_inst(Inst::Call(Callee::Func(bad), args), &[], f.blocks[b].term_span);
        f.blocks[b].insts.push(i);
        f.blocks[b].term = Term::Jump(next);
    }
    m.bodies[FuncId(0)] = Some(f);
}

fn made(f: &mut Function, b: Block, op: Inst) -> Value {
    let i = f.make_inst(op, &[Type::B1], f.blocks[b].term_span);
    f.blocks[b].insts.push(i);
    f.insts[i].first
}
