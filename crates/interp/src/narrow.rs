use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

const WORD: i64 = 1 << 32;
const BACK: i64 = 4;
const WORKER: &str = "worker";
const CODE_OF_NEW_STACK: i32 = 8;

fn cut(ty: &mut Type) {
    if *ty == Type::PTR {
        *ty = Type::PTR32;
    }
}
fn cut_sig(sig: &mut Sig) {
    let cut_param = |p: &mut Param| cut(&mut p.ty);
    sig.params.iter_mut().for_each(cut_param);
    sig.rets.iter_mut().chain(sig.errs.iter_mut().flatten()).for_each(cut);
}

fn before(f: &mut Function, i: InstId, insts: &mut Vec<InstId>, op: Inst, ty: Option<Type>) -> Value {
    let made = f.make_inst(op, ty.as_slice(), f.spans[i]);
    insts.push(made);
    f.insts[made].first
}

fn checked_whole(f: &mut Function, i: InstId, insts: &mut Vec<InstId>, op: BinOp, x: Value, y: Value) -> Value {
    let whole = before(f, i, insts, Inst::Bin(op, x, y), Some(Type::I64));
    let end = before(f, i, insts, Inst::Iconst(Type::I64, WORD), Some(Type::I64));
    let fits = before(f, i, insts, Inst::Cmp(Cc::Ult, whole, end), Some(Type::B1));
    before(f, i, insts, Inst::Check(fits, TrapCode::Overflow), None);
    whole
}

fn each_inst(f: &mut Function, mut change: impl FnMut(&mut Function, InstId, &mut Vec<InstId>)) {
    for b in f.blocks.ids() {
        let mut insts = vec![];
        for i in std::mem::take(&mut f.blocks[b].insts) {
            change(f, i, &mut insts);
            insts.push(i);
        }
        f.blocks[b].insts = insts;
    }
}

fn sums_in_whole_words(f: &mut Function) {
    each_inst(f, |f, i, insts| {
        if let Inst::Ck(op @ (CkOp::UAdd | CkOp::USub | CkOp::UMul), x, y) = f.insts[i].op
            && f.ty(x) == Type::I32
        {
            let x = before(f, i, insts, Inst::Cast(CastOp::Zext, Type::I64, x), Some(Type::I64));
            let y = before(f, i, insts, Inst::Cast(CastOp::Zext, Type::I64, y), Some(Type::I64));
            let whole = checked_whole(f, i, insts, op.wrapping(), x, y);
            f.insts[i].op = Inst::Cast(CastOp::Exact, Type::I32, whole);
        }
    });
}

fn counts_in_words(f: &mut Function) {
    let mut words: FxHashMap<Value, Value> = FxHashMap::default();
    let small = |f: &Function, v: Value| f.as_iconst(v).is_some_and(|k| (0..WORD).contains(&k));
    each_inst(f, |f, i, insts| {
        let (op, x, y) = match f.insts[i].op {
            Inst::Ck(op @ (CkOp::UAdd | CkOp::USub | CkOp::UMul), x, y) if f.ty(x) == Type::I64 => (op.wrapping(), x, y),
            Inst::Bin(BinOp::Add, x, y) if f.ty(x) == Type::I64 && small(f, y) => (BinOp::Add, x, y),
            _ => return,
        };
        let whole = checked_whole(f, i, insts, op, x, y);
        let word = before(f, i, insts, Inst::Cast(CastOp::Exact, Type::I32, whole), Some(Type::I32));
        f.insts[i].op = Inst::Cast(CastOp::Zext, Type::I64, word);
        words.insert(f.insts[i].first, word);
    });
    let mut kept: FxHashSet<Value> = f.blocks[Function::ENTRY].params.iter().copied().collect();
    for b in f.blocks.ids() {
        let whole_edges = !matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. });
        f.successors(b, |t| {
            let params = &f.blocks[t.block].params;
            if whole_edges {
                return kept.extend(params);
            }
            let whole = params.iter().zip(&f.vals[t.args]).filter(|(p, v)| f.ty(**p) != Type::I64 || !words.contains_key(v) && !small(f, **v));
            kept.extend(whole.map(|(p, _)| *p));
        });
    }
    let mut widened: FxHashMap<Value, Value> = FxHashMap::default();
    for b in f.blocks.ids() {
        for p in f.blocks[b].params.clone() {
            if f.ty(p) == Type::I64 && !kept.contains(&p) {
                f.values[p].ty = Type::I32;
                let made = f.make_inst(Inst::Cast(CastOp::Zext, Type::I64, p), &[Type::I64], Default::default());
                f.blocks[b].insts.insert(0, made);
                widened.insert(p, f.insts[made].first);
            }
        }
    }
    let cuts: FxHashSet<Value> = widened.values().copied().collect();
    for b in f.blocks.ids() {
        for i in f.blocks[b].insts.clone() {
            if !cuts.contains(&f.insts[i].first) {
                f.map_operands(i, |v| widened.get(&v).copied().unwrap_or(v));
            }
        }
        f.map_term_operands(b, |v| widened.get(&v).copied().unwrap_or(v));
        let mut passed = vec![];
        f.successors(b, |t| passed.push((t.block, f.vals[t.args].to_vec())));
        let mut lists = vec![];
        for (to, mut args) in passed {
            for (k, v) in args.iter_mut().enumerate() {
                if !widened.contains_key(&f.blocks[to].params[k]) {
                    continue;
                }
                *v = match f.as_iconst(*v) {
                    Some(n) => {
                        let made = f.make_inst(Inst::Iconst(Type::I32, n as i32 as i64), &[Type::I32], Default::default());
                        f.blocks[b].insts.push(made);
                        f.insts[made].first
                    }
                    None => words[v],
                };
            }
            lists.push(f.vals.extend(args));
        }
        if !matches!(f.blocks[b].term, Term::Invoke { .. }) {
            let mut lists = lists.into_iter();
            f.map_targets(b, |t| Target { args: lists.next().unwrap(), ..t });
        }
    }
}

fn indexes_below_zero(f: &mut Function) {
    let way = f.insts.len() % 8;
    if way > 2 {
        return;
    }
    each_inst(f, |f, i, insts| {
        if let Inst::Addr { base, index, scale, disp } = f.insts[i].op
            && i.0 % 3 == 0
            && index.is_some()
            && let Ok(disp) = i32::try_from(disp as i64 + BACK * scale as i64)
        {
            let low = before(f, i, insts, Inst::Cast(CastOp::Trunc, Type::I32, index), Some(Type::I32));
            let back = before(f, i, insts, Inst::Iconst(Type::I32, -BACK), Some(Type::I32));
            let back = if way == 0 && i.0 % 2 == 0 { before(f, i, insts, Inst::BlackBox(back), Some(Type::I32)) } else { back };
            let less = before(f, i, insts, Inst::Bin(BinOp::Add, low, back), Some(Type::I32));
            let index = before(f, i, insts, Inst::Cast(CastOp::Zext, Type::I64, less), Some(Type::I64));
            f.insts[i].op = Inst::Addr { base, index, scale, disp };
        }
    });
}

fn once_around(f: &mut Function) {
    const PARTS: [i32; 3] = [i32::MAX, i32::MAX, 2];
    each_inst(f, |f, i, insts| {
        let Inst::Addr { base, index, scale, disp } = f.insts[i].op else { return };
        match i.0 % 5 {
            0 => {
                let back = i.0 % 2 == 0;
                let far = PARTS.into_iter().fold(base, |at, part| {
                    let disp = if back { -part } else { part };
                    before(f, i, insts, Inst::Addr { base: at, index: Value::NONE, scale: 1, disp }, Some(Type::PTR32))
                });
                f.insts[i].op = Inst::Addr { base: far, index, scale, disp };
            }
            1 if index.is_some() => {
                let by = before(f, i, insts, Inst::Iconst(Type::I64, WORD + 1), Some(Type::I64));
                let index = before(f, i, insts, Inst::Bin(BinOp::Mul, index, by), Some(Type::I64));
                f.insts[i].op = Inst::Addr { base, index, scale, disp };
            }
            _ => {}
        }
    });
}

fn stacks_in_short_words(m: &mut Module) {
    let on_stacks: Vec<FuncId> = m.decls.ids().filter(|f| m.decls[*f].name == WORKER).collect();
    for &w in &on_stacks {
        let Some(f) = m.bodies[w].as_mut() else { continue };
        let first = f.blocks[Function::ENTRY].params[0];
        for sig in [&mut m.decls[w].sig, &mut f.sig] {
            sig.params[0].ty = Type::I32;
            sig.rets = vec![Type::I32];
        }
        f.values[first].ty = Type::I32;
        let whole = f.make_inst(Inst::Cast(CastOp::Zext, Type::I64, first), &[Type::I64], dream_base::Span::NONE);
        let to = f.insts[whole].first;
        let turn = |v| if v == first { to } else { v };
        for b in f.blocks.ids() {
            for i in f.blocks[b].insts.clone() {
                f.map_operands(i, turn);
            }
            f.map_term_operands(b, turn);
        }
        f.blocks[Function::ENTRY].insts.insert(0, whole);
    }
    for f in m.bodies.iter_mut().flatten() {
        each_inst(f, |f, i, insts| match f.insts[i].op {
            Inst::SwitchStack { save, to, arg, .. } => {
                let half = before(f, i, insts, Inst::Cast(CastOp::Trunc, Type::I32, arg), Some(Type::I32));
                let arg = before(f, i, insts, Inst::Cast(CastOp::Zext, Type::I64, half), Some(Type::I64));
                f.insts[i].op = Inst::SwitchStack { save, to, arg, block: Value::NONE };
            }
            Inst::Store(code, image, ..) if matches!(f.def_inst(code), Some(Inst::FuncAddr(w)) if on_stacks.contains(&w)) => {
                f.insts[i].op = Inst::Store(code, image, CODE_OF_NEW_STACK, Mem::natural(Type::PTR32));
            }
            _ => {}
        });
    }
}

pub fn narrowed(mut m: Module) -> Module {
    m.narrow = true;
    stacks_in_short_words(&mut m);
    m.sigs.iter_mut().for_each(cut_sig);
    for d in m.decls.iter_mut() {
        d.attrs.narrow = true;
        cut_sig(&mut d.sig);
    }
    for f in m.bodies.iter_mut().flatten() {
        f.attrs.narrow = true;
        cut_sig(&mut f.sig);
        for i in f.insts.ids() {
            let from = match f.insts[i].op {
                Inst::Cast(CastOp::Bitcast, _, x) => Some(f.ty(x)),
                _ => None,
            };
            match &mut f.insts[i].op {
                Inst::Cast(op, to, _) => {
                    match (from, *to) {
                        (Some(Type::PTR | Type::PTR32), Type::I64) => *op = CastOp::PtrToInt,
                        (Some(Type::I64), Type::PTR) => *op = CastOp::IntToPtr,
                        _ => {}
                    }
                    cut(to);
                }
                Inst::Iconst(ty @ Type::PTR, k) => (*ty, *k) = (Type::PTR32, *k as i32 as i64),
                Inst::Load(ty, ..) | Inst::AtomicLoad(ty, ..) => cut(ty),
                _ => {}
            }
        }
        f.values.iter_mut().for_each(|v| cut(&mut v.ty));
        counts_in_words(f);
        sums_in_whole_words(f);
        indexes_below_zero(f);
        if f.insts.len() % 3 == 0 {
            once_around(f);
        }
    }
    m
}

#[cfg(test)]
mod tests {
    use crate::diff::{Campaign, well_defined};
    use dream_ir::{CastOp, Inst, Type};

    #[test]
    fn programs_with_short_pointers_are_well_defined_as_often() {
        for all in [Campaign::new, Campaign::kernels, Campaign::edges, Campaign::native] {
            let (wide, narrow) = (all(0, 200), all(0, 200).narrow());
            let (mut before, mut after, mut pointers, mut exact) = (0, 0, 0, 0);
            for seed in 0..200 {
                let c = narrow.case(seed);
                dream_ir::verify::module(&c.module).unwrap();
                pointers += c.module.bodies.iter().flatten().flat_map(|f| f.values.iter()).filter(|v| v.ty == Type::PTR32).count();
                exact += c.module.bodies.iter().flatten().flat_map(|f| f.insts.iter()).filter(|i| matches!(i.op, Inst::Cast(CastOp::Exact, ..))).count();
                before += well_defined(&wide.case(seed)).is_ok() as u32;
                after += well_defined(&c).is_ok() as u32;
            }
            assert!(pointers > 1000 && exact > 100 && after * 10 >= before * 9, "{pointers} pointers, {exact} exact words, {after} of {before} are well defined");
        }
    }
}
