use dream_ir::{BinOp, CastOp, Function, Inst, Target, Term, Type, Value};

fn seen_as_number(f: &Function, op: &Inst) -> Option<Value> {
    match *op {
        Inst::Cast(CastOp::Bitcast, Type::F32, v) if f.ty(v) == Type::I32 => Some(v),
        _ => None,
    }
}

pub fn carry_as_numbers(f: &mut Function) {
    let blocks: Vec<_> = f.blocks.ids().skip(1).collect();
    let mut is_number = vec![false; f.values.len()];
    for b in &blocks {
        f.blocks[*b].params.iter().filter(|p| f.ty(**p) == Type::I32).for_each(|p| is_number[p.0 as usize] = true);
    }
    let targets = |t: &Term| match *t {
        Term::Jump(t) => [Some(t), None],
        Term::Br { then, els, .. } => [Some(then), Some(els)],
        _ => [None, None],
    };
    let mut is_read = vec![false; f.values.len()];
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            let op = f.insts[*i].op;
            match seen_as_number(f, &op) {
                Some(v) => is_read[v.0 as usize] = true,
                None => f.operands(&op, |v| is_number[v.0 as usize] = false),
            }
        }
        let term = f.blocks[b].term;
        let mut passed = 0;
        targets(&term).into_iter().flatten().for_each(|t| passed += t.args.len());
        let mut all = 0;
        f.term_operands(&term, |_| all += 1);
        if let Term::Br { cond, .. } = term {
            is_number[cond.0 as usize] = false;
            all -= 1;
        }
        if all != passed {
            f.term_operands(&term, |v| is_number[v.0 as usize] = false);
        }
    }
    loop {
        let mut is_same = true;
        for b in f.blocks.ids() {
            for t in targets(&f.blocks[b].term).into_iter().flatten() {
                for (v, p) in f.vals[t.args].iter().zip(&f.blocks[t.block].params) {
                    let (v, p) = (v.0 as usize, p.0 as usize);
                    if is_number[v] && !is_number[p] {
                        is_number[v] = false;
                        is_same = false;
                    }
                    if is_number[v] && is_read[p] && !is_read[v] {
                        is_read[v] = true;
                        is_same = false;
                    }
                }
            }
        }
        if is_same {
            break;
        }
    }
    for b in &blocks {
        for p in f.blocks[*b].params.clone() {
            let k = p.0 as usize;
            is_number[k] &= is_read[k];
            if is_number[k] {
                f.values[p].ty = Type::F32;
            }
        }
    }
    if !is_number.contains(&true) {
        return;
    }
    let known = f.values.len();
    let is_number = |v: Value| (v.0 as usize) < known && is_number[v.0 as usize];
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let mut term = f.blocks[b].term;
        let give = |f: &mut Function, t: &mut Target| {
            let params = f.blocks[t.block].params.clone();
            let mut args = f.vals[t.args].to_vec();
            for (v, p) in args.iter_mut().zip(params) {
                if !is_number(p) || is_number(*v) {
                    continue;
                }
                let (op, ty) = match f.def_inst(*v) {
                    Some(Inst::Cast(CastOp::Bitcast, Type::I32, x)) if f.ty(x) == Type::F32 => {
                        *v = x;
                        continue;
                    }
                    Some(Inst::Iconst(_, k)) => (Inst::Fconst(Type::F32, k as u32 as u64), Type::F32),
                    _ => (Inst::Cast(CastOp::Bitcast, Type::F32, *v), Type::F32),
                };
                let i = f.make_inst(op, &[ty], dream_base::Span::NONE);
                f.blocks[b].insts.push(i);
                *v = f.insts[i].first;
            }
            t.args = f.vals.extend(args);
        };
        match &mut term {
            Term::Jump(t) => give(f, t),
            Term::Br { then, els, .. } => {
                give(f, then);
                give(f, els);
            }
            _ => {}
        }
        f.blocks[b].term = term;
    }
    let mut now: Vec<Value> = f.values.ids().collect();
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            if let Some(v) = seen_as_number_of(f, *i).filter(|v| is_number(*v)) {
                now[f.insts[*i].first.0 as usize] = v;
            }
        }
    }
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for i in f.blocks[b].insts.clone() {
            f.map_operands(i, |v| now[v.0 as usize]);
        }
        f.map_term_operands(b, |v| now[v.0 as usize]);
        let insts = std::mem::take(&mut f.blocks[b].insts);
        f.blocks[b].insts = insts.into_iter().filter(|i| f.insts[*i].count != 1 || now[f.insts[*i].first.0 as usize] == f.insts[*i].first).collect();
    }
}

pub fn take_no_more_than_there_is(f: &mut Function) {
    for b in f.blocks.ids().collect::<Vec<_>>() {
        let mut k = 0;
        while k < f.blocks[b].insts.len() {
            let i = f.blocks[b].insts[k];
            k += 1;
            let (most, taken) = match f.insts[i].op {
                Inst::Bin(BinOp::Sub, most, c) => (most, c),
                Inst::Bin(BinOp::Add, most, c) => (most, c),
                _ => continue,
            };
            let is_added = matches!(f.insts[i].op, Inst::Bin(BinOp::Add, ..));
            let Some(Inst::Bin(BinOp::UMax, x, y)) = f.def_inst(most) else { continue };
            let is_taken = |c: Value| match (f.as_iconst(c), f.as_iconst(taken)) {
                (Some(a), Some(b)) => if is_added { (a as u32).wrapping_add(b as u32) == 0 } else { a as u32 == b as u32 },
                _ => !is_added && c == taken,
            };
            let (from, c) = if is_taken(y) {
                (x, y)
            } else if is_taken(x) {
                (y, x)
            } else {
                continue;
            };
            let less = f.make_inst(Inst::Bin(BinOp::UMin, from, c), &[Type::I32], f.spans[i]);
            f.blocks[b].insts.insert(k - 1, less);
            k += 1;
            f.insts[i].op = Inst::Bin(BinOp::Sub, from, f.insts[less].first);
        }
    }
}

fn seen_as_number_of(f: &Function, i: dream_ir::InstId) -> Option<Value> {
    match f.insts[i].op {
        Inst::Cast(CastOp::Bitcast, Type::F32, v) => Some(v),
        _ => None,
    }
}
