use dream_base::{FxHashMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Callee, CastOp, Cc, Def, FuncDecl, FuncId, Function, Hint, Inst, InstId, Mem, Module, Param, Sig, Target, Term, Type, UnOp, Value};
use dream_opt::loops::edit::Emit;

pub const HELD: &str = "gpu.held";
pub const ROOT_UNDER_ONE: &str = "gpu.root_under_one";
pub const SHARES: [&str; 4] = ["gpu.first_share", "gpu.second_share", "gpu.third_share", "gpu.fourth_share"];
const ENOUGH_SHARES: usize = 3;

const MOST_WORK: u32 = 8;
const MOST_CHOSEN: usize = 4;

fn is_given(f: &Function, op: &Inst) -> bool {
    let Inst::Load(ty, mut p, off, m) = *op else { return false };
    let mut end = off as i64 + ty.bytes() as i64;
    while let Some(Inst::Addr { base, index, disp, .. }) = f.def_inst(p) {
        if index.is_some() || disp < 0 {
            return false;
        }
        end += disp as i64;
        p = base;
    }
    let is_alone = f.sig.params.iter().filter(|p| p.deref > 0).count() == 1;
    is_alone && !m.has(Mem::VOLATILE) && off >= 0 && matches!(f.values[p].def, Def::Param(Function::ENTRY, k) if f.sig.params[k as usize].deref as i64 >= end)
}

fn is_the_less_or_the_greater(m: &Module, op: &Inst) -> bool {
    matches!(op, Inst::Call(Callee::Func(g), _) if matches!(&m.decls[*g].name[..], "gpu.min" | "gpu.max"))
}

fn work(m: &Module, f: &Function, b: Block) -> Option<u32> {
    let mut all = 0;
    for &i in &f.blocks[b].insts {
        let op = &f.insts[i].op;
        if is_given(f, op) {
            continue;
        }
        if is_the_less_or_the_greater(m, op) {
            all += u32::from(held_from_nothing_to_one(m, f, f.insts[i].first).is_none());
            continue;
        }
        if !op.is_pure() || op.may_ub() || f.insts[i].count != 1 {
            return None;
        }
        all += match op {
            _ if op.is_const() => 0,
            Inst::Cast(CastOp::Bitcast, ..) | Inst::Addr { .. } => 0,
            Inst::Bin(BinOp::FDiv, ..) => 4,
            Inst::Un(UnOp::FSqrt, _) | Inst::Fma(..) => 4,
            _ => 1,
        };
    }
    Some(all)
}

fn arm(m: &Module, f: &Function, cfg: &Cfg, b: Block, t: Target) -> Option<(Target, u32)> {
    let is_alone = matches!(cfg.preds[t.block], [_]) && t.args.is_empty() && f.blocks[t.block].params.is_empty() && t.block != b;
    match f.blocks[t.block].term {
        Term::Jump(on) if is_alone => Some((on, work(m, f, t.block)?)),
        _ => None,
    }
}

pub fn choose_without_branches(m: &Module, f: &mut Function) {
    let cfg = Cfg::compute(f);
    let mut gone = vec![false; f.blocks.len()];
    for &b in cfg.rpo.iter().rev() {
        while !gone[b.0 as usize]
            && let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term
        {
            let free = |t: Target| arm(m, f, &cfg, b, t).filter(|_| !gone[t.block.0 as usize]);
            let (yes, no) = (free(then), free(els));
            let (a, c, all, arms) = match (yes, no) {
                _ if then.block == els.block => (then, els, 0, vec![]),
                (Some((a, x)), Some((c, y))) if a.block == c.block => (a, c, x + y, vec![then.block, els.block]),
                (Some((a, x)), _) if a.block == els.block => (a, els, x, vec![then.block]),
                (_, Some((c, y))) if c.block == then.block => (then, c, y, vec![els.block]),
                _ => break,
            };
            let differs: Vec<usize> = (0..a.args.len()).filter(|k| f.vals[a.args][*k] != f.vals[c.args][*k]).collect();
            let fits = |k: &usize| matches!(f.ty(f.vals[a.args][*k]), Type::F32 | Type::I32 | Type::B1);
            if a.block == b || cfg.order[a.block] <= cfg.order[b] || all > MOST_WORK || differs.len() > MOST_CHOSEN || !differs.iter().all(fits) {
                break;
            }
            for t in arms {
                let own = std::mem::take(&mut f.blocks[t].insts);
                f.blocks[b].insts.extend(own);
                f.blocks[t].term = Term::Unreachable;
                gone[t.0 as usize] = true;
            }
            let mut args = f.vals[a.args].to_vec();
            for k in differs {
                let (p, q) = (f.vals[a.args][k], f.vals[c.args][k]);
                let i = f.make_inst(Inst::Select(cond, p, q), &[f.ty(p)], f.blocks[b].term_span);
                f.blocks[b].insts.push(i);
                args[k] = f.insts[i].first;
            }
            let args = f.vals.extend(args);
            f.blocks[b].term = Term::Jump(Target { block: a.block, args });
        }
    }
}

fn is_one_number(f: &Function, cond: Value, is: bool) -> Option<(Value, i64)> {
    let Some(Inst::Cmp(cc, x, y)) = f.def_inst(cond) else { return None };
    f.as_iconst(y).filter(|_| cc == if is { Cc::Eq } else { Cc::Ne }).map(|k| (x, k))
}

pub fn choose_between_two_that_exclude_each_other(m: &Module, f: &mut Function) {
    let cfg = Cfg::compute(f);
    for &b in cfg.rpo.iter().rev() {
        let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[b].term else { continue };
        for (given, other, is) in [(then, els, true), (els, then, false)] {
            let e = other.block;
            if e == b || given.block == e || !other.args.is_empty() || !f.blocks[e].params.is_empty() || cfg.preds[e].len() != 1 || f.blocks[e].cold || work(m, f, e).is_none_or(|w| w > MOST_WORK) {
                continue;
            }
            let Term::Br { cond: next, then: x, els: y, hint } = f.blocks[e].term else { continue };
            let Some((way, is_way)) = [(x, true), (y, false)].into_iter().find(|(w, _)| w.block != given.block) else { continue };
            let same = if is_way { y } else { x };
            let apart = is_one_number(f, cond, is).zip(is_one_number(f, next, is_way)).is_some_and(|(p, q)| p.0 == q.0 && p.1 != q.1);
            if !apart || same.block != given.block {
                continue;
            }
            let differs: Vec<usize> = (0..given.args.len()).filter(|k| f.vals[given.args][*k] != f.vals[same.args][*k]).collect();
            let fits = |k: &usize| matches!(f.ty(f.vals[given.args][*k]), Type::F32 | Type::I32 | Type::B1);
            if differs.len() > MOST_CHOSEN || !differs.iter().all(fits) || f.blocks[given.block].cold || f.blocks[way.block].cold {
                continue;
            }
            let own = std::mem::take(&mut f.blocks[e].insts);
            f.blocks[b].insts.extend(own);
            f.blocks[e].term = Term::Unreachable;
            let mut args = f.vals[given.args].to_vec();
            for k in differs {
                let (p, q) = (args[k], f.vals[same.args][k]);
                let (p, q) = if is { (p, q) } else { (q, p) };
                let i = f.make_inst(Inst::Select(cond, p, q), &[f.ty(p)], f.blocks[b].term_span);
                f.blocks[b].insts.push(i);
                args[k] = f.insts[i].first;
            }
            let joined = Target { block: given.block, args: f.vals.extend(args) };
            f.blocks[b].term = if is_way { Term::Br { cond: next, then: way, els: joined, hint } } else { Term::Br { cond: next, then: joined, els: way, hint } };
            break;
        }
    }
}

fn less_or_greater(m: &Module, f: &Function, v: Value) -> Option<(bool, Value, Value)> {
    match f.def_inst(v)? {
        Inst::Call(Callee::Func(g), args) => match (&m.decls[g].name[..], &f.vals[args]) {
            ("gpu.min", [a, b]) => Some((true, *a, *b)),
            ("gpu.max", [a, b]) => Some((false, *a, *b)),
            _ => None,
        },
        _ => None,
    }
}

fn is_number(f: &Function, v: Value, k: f32) -> bool {
    f.ty(v) == Type::F32 && matches!(f.def_inst(v), Some(Inst::Fconst(_, b)) if f32::from_bits(b as u32) == k)
}

fn held_from_nothing_to_one(m: &Module, f: &Function, v: Value) -> Option<(Value, Value)> {
    let beside = |v: Value, is_least: bool, k: f32| {
        let (_, a, b) = less_or_greater(m, f, v).filter(|x| x.0 == is_least)?;
        if is_number(f, b, k) { Some(a) } else { is_number(f, a, k).then_some(b) }
    };
    let inner = beside(v, true, 1.0)?;
    Some((inner, beside(inner, false, 0.0)?))
}

fn declared(m: &mut Module, name: &str, of: Type) -> FuncId {
    if let Some(k) = m.decls.iter().position(|d| d.name == name) {
        return FuncId(k as u32);
    }
    m.bodies.push(None);
    m.decls.push(FuncDecl { name: name.into(), sig: Sig { params: vec![Param::new(of)], rets: vec![Type::F32], ..Sig::default() }, attrs: Default::default(), span: Span::NONE, given: vec![] })
}

fn share_of_a_word(f: &Function, op: Inst) -> Option<(Value, usize)> {
    let Inst::Bin(BinOp::FDiv, byte, all) = op else { return None };
    let Inst::Cast(CastOp::UiToFp, _, byte) = f.def_inst(byte).filter(|_| is_number(f, all, 255.0))? else { return None };
    let shifted = |v: Value| match f.def_inst(v) {
        Some(Inst::Bin(BinOp::LShr, x, by)) => f.as_iconst(by).filter(|by| by % 8 == 0 && (0..32).contains(by)).map(|by| (x, by as usize / 8)),
        _ => None,
    };
    let of = match f.def_inst(byte)? {
        Inst::Bin(BinOp::And, x, low) if f.as_iconst(low) == Some(255) => shifted(x).unwrap_or((x, 0)),
        _ => shifted(byte).filter(|x| x.1 == 3)?,
    };
    (f.ty(of.0) == Type::I32).then_some(of)
}

pub fn take_colors_apart_at_once(module: &mut Module) {
    let Some(mut f) = module.bodies[FuncId(0)].take() else { return };
    let mut shares: FxHashMap<Value, Vec<(InstId, usize)>> = FxHashMap::default();
    for b in f.blocks.iter() {
        for &i in &b.insts {
            if let Some((word, k)) = share_of_a_word(&f, f.insts[i].op) {
                shares.entry(word).or_default().push((i, k));
            }
        }
    }
    let mut all: Vec<_> = shares.into_iter().filter(|(_, s)| (0..4).filter(|k| s.iter().any(|x| x.1 == *k)).count() >= ENOUGH_SHARES).collect();
    all.sort_by_key(|x| x.0);
    for (word, parts) in all {
        for (i, k) in parts {
            let g = declared(module, SHARES[k], Type::I32);
            let args = f.vals.extend([word]);
            f.insts[i].op = Inst::Call(Callee::Func(g), args);
        }
    }
    module.bodies[FuncId(0)] = Some(f);
}

pub fn say_in_one(module: &mut Module) {
    let Some(mut f) = module.bodies[FuncId(0)].take() else { return };
    let mut count = vec![0u32; f.values.len()];
    for b in f.blocks.iter() {
        b.insts.iter().for_each(|i| f.operands(&f.insts[*i].op, |v| count[v.0 as usize] += 1));
        f.term_operands(&b.term, |v| count[v.0 as usize] += 1);
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            if f.insts[i].count != 1 {
                continue;
            }
            let v = f.insts[i].first;
            let of = match f.insts[i].op {
                Inst::Bin(BinOp::FDiv, one, under) if is_number(&f, one, 1.0) && count[under.0 as usize] == 1 => match f.def_inst(under) {
                    Some(Inst::Un(UnOp::FSqrt, x)) => Some((ROOT_UNDER_ONE, x)),
                    _ => None,
                },
                _ => held_from_nothing_to_one(module, &f, v).filter(|(inner, _)| count[inner.0 as usize] == 1).map(|(_, x)| (HELD, x)),
            };
            let Some((name, x)) = of else { continue };
            let g = declared(module, name, Type::F32);
            let args = f.vals.extend([x]);
            f.insts[i].op = Inst::Call(Callee::Func(g), args);
        }
    }
    module.bodies[FuncId(0)] = Some(f);
}

pub fn begin_with_what_both_ways_do(m: &Module, f: &mut Function) {
    let cfg = Cfg::compute(f);
    let mut same: FxHashMap<Value, Value> = FxHashMap::default();
    for &b in &cfg.rpo {
        let Term::Br { then, els, .. } = f.blocks[b].term else { continue };
        let is_own = |t: Target| t.block != b && cfg.preds[t.block].len() == 1 && !f.blocks[t.block].cold;
        if then.block == els.block || !is_own(then) || !is_own(els) {
            continue;
        }
        let may = |f: &Function, i: InstId| {
            let node = &f.insts[i];
            node.count == 1 && !f.ty(node.first).is_ptr() && (node.op.is_pure() && !node.op.may_ub() || is_the_less_or_the_greater(m, &node.op))
        };
        let all: Vec<InstId> = f.blocks[then.block].insts.iter().chain(&f.blocks[els.block].insts).copied().collect();
        for i in &all {
            f.map_operands(*i, |v| same.get(&v).copied().unwrap_or(v));
        }
        let key = |f: &Function, i: InstId| match f.insts[i].op {
            Inst::Call(to, args) => (Inst::Call(to, Default::default()), f.vals[args].to_vec()),
            op => (op, vec![]),
        };
        let mut here: FxHashMap<(Inst, Vec<Value>), InstId> = FxHashMap::default();
        for i in f.blocks[then.block].insts.iter().filter(|i| may(f, **i)) {
            here.entry(key(f, *i)).or_insert(*i);
        }
        let mut found: Vec<InstId> = vec![];
        let mut rises: Vec<Value> = vec![];
        for i in f.blocks[els.block].insts.clone() {
            if !may(f, i) {
                continue;
            }
            f.map_operands(i, |v| same.get(&v).copied().unwrap_or(v));
            let Some(twin) = here.get(&key(f, i)).copied() else { continue };
            let mut stands = true;
            f.operands(&f.insts[twin].op, |v| stands &= rises.contains(&v) || !matches!(f.values[v].def, Def::Inst(x, _) if f.blocks[then.block].insts.contains(&x)));
            if !stands {
                continue;
            }
            let (own, other) = (f.insts[twin].first, f.insts[i].first);
            if !found.contains(&twin) {
                found.push(twin);
                rises.push(own);
            }
            same.insert(other, own);
            f.blocks[els.block].insts.retain(|x| *x != i);
        }
        f.blocks[then.block].insts.retain(|x| !found.contains(x));
        f.blocks[b].insts.extend(found);
    }
    if same.is_empty() {
        return;
    }
    for &b in &cfg.rpo {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| same.get(&v).copied().unwrap_or(v));
        }
        f.map_term_operands(b, |v| same.get(&v).copied().unwrap_or(v));
    }
}

pub fn go_where_it_leads(f: &mut Function) {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let on = |f: &Function, t: Target| -> Option<Target> {
        let b = &f.blocks[t.block];
        let Term::Jump(next) = b.term else { return None };
        let is_passed = b.insts.is_empty() && b.params.is_empty() && !b.cold && cfg.preds[t.block].len() > 1;
        (is_passed && !next.args.is_empty() && !cfg.dominates(next.block, t.block) && loops.of[t.block] == loops.of[next.block]).then_some(next)
    };
    for &b in &cfg.rpo {
        let Term::Br { cond, then, els, hint } = f.blocks[b].term else { continue };
        let is_here = |t: Target| loops.of[t.block] == loops.of[b];
        let (x, y) = (on(f, then).filter(|_| is_here(then)), on(f, els).filter(|_| is_here(els)));
        if x.is_none() && y.is_none() {
            continue;
        }
        let mut own = |t: Target| Target { args: f.vals.extend(f.vals[t.args].to_vec()), ..t };
        let (then, els) = (x.map_or(then, &mut own), y.map_or(els, &mut own));
        f.blocks[b].term = Term::Br { cond, then, els, hint };
        if then.block != els.block {
            continue;
        }
        let pairs: Vec<(Value, Value)> = f.vals[then.args].iter().copied().zip(f.vals[els.args].iter().copied()).collect();
        if !pairs.iter().all(|(x, _)| matches!(f.ty(*x), Type::F32 | Type::I32 | Type::B1)) {
            continue;
        }
        let mut e = Emit::new(f, Span::NONE);
        let args: Vec<Value> = pairs.into_iter().map(|(x, y)| {
            let ty = e.f.ty(x);
            match (e.f.as_iconst(x), e.f.as_iconst(y)) {
                _ if x == y => x,
                (Some(1), Some(0)) if ty == Type::I32 => e.cast(CastOp::Zext, ty, cond),
                _ => e.select(cond, x, y),
            }
        }).collect();
        let to = e.target(then.block, &args);
        e.append_to(b);
        f.blocks[b].term = Term::Jump(to);
    }
}

#[cfg(test)]
mod tests {
    use dream_ir::{Block, FuncId, parse::parse_module, verify};

    #[test]
    fn a_way_that_others_still_take_keeps_what_it_carries() {
        let mut m = parse_module("func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 0 align 4
  v2 = load.i32 v0 + 4 align 4
  v3 = iconst.i32 1
  v4 = iconst.i32 7
  v5 = iconst.i64 0
  v6 = add v1, v2
  v7 = cmp.ult v1, v2
  br v7, b1, b4
b1:
  store v4, v0 + 68 align 4
  v8 = and v2, v3
  v9 = cmp.eq v8, v3
  br v9, b2, b4
b2:
  store v2, v0 + 72 align 4
  v10 = cmp.eq v1, v3
  br v10, b3, b4
b3:
  store v1, v0 + 76 align 4
  jump b5(v4, v1)
b4:
  jump b5(v6, v2)
b5(v11: i32, v12: i32):
  store v11, v0 + 64 align 4
  store v12, v0 + 80 align 4
  ret v5
}
").unwrap();
        let mut f = m.bodies[FuncId(0)].take().unwrap();
        let before = f.blocks[Block(2)].term;
        super::go_where_it_leads(&mut f);
        assert_ne!(before, f.blocks[Block(2)].term);
        verify::function(&m, &f).unwrap();
    }
}

#[cfg(test)]
mod two {
    use dream_ir::{FuncId, Term, parse::parse_module, verify};

    #[test]
    fn only_two_that_exclude_each_other_are_chosen_between() {
        let cases = [
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.eq v3, v6", "b3, b9(v4)", true),
            ("cmp.ne v3, v5", "b2, b9(v5)", "cmp.eq v3, v6", "b3, b9(v4)", true),
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.ne v3, v6", "b9(v4), b3", true),
            ("cmp.ne v3, v5", "b2, b9(v5)", "cmp.ne v3, v6", "b9(v4), b3", true),
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.eq v3, v5", "b3, b9(v4)", false),
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.eq v0, v6", "b3, b9(v4)", false),
            ("cmp.ne v3, v5", "b9(v5), b2", "cmp.eq v3, v6", "b3, b9(v4)", false),
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.eq v3, v6", "b9(v4), b3", false),
            ("cmp.ule v3, v5", "b9(v5), b2", "cmp.eq v3, v6", "b3, b9(v4)", false),
            ("cmp.eq v3, v5", "b9(v5), b2", "cmp.uge v3, v6", "b3, b9(v4)", false),
        ];
        for (first, ways, second, more, is_joined) in cases {
            let m = parse_module(&format!(
                "func @main(v0: i32, v1: ptr) {{
b0:
  v3 = load.i32 v1 + 0 align 4
  v4 = iconst.i32 0
  v5 = iconst.i32 3
  v6 = iconst.i32 2
  v7 = {first}
  br v7, {ways}
b2:
  v8 = {second}
  br v8, {more}
b3:
  v10 = load.i32 v1 + 4 align 4
  jump b9(v10)
b9(v12: i32):
  store v12, v1 + 8 align 4
  ret
}}
"
            ))
            .unwrap();
            let mut now = m.clone();
            let f = now.bodies[FuncId(0)].as_mut().unwrap();
            super::choose_between_two_that_exclude_each_other(&m, f);
            f.compact();
            verify::function(&m, f).unwrap();
            assert_eq!(f.blocks.iter().filter(|b| matches!(b.term, Term::Br { .. })).count() == 1, is_joined, "{first} {ways} {second} {more}");
        }
    }
}
