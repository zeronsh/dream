use dream_base::BitSet;
use dream_ir::cfg::Cfg;
use dream_ir::*;

const FEWEST: usize = 3;
const MOST: usize = 32;
const BLOCK: usize = 16;

struct Set {
    of: Value,
    members: Vec<u64>,
    gone: Vec<Value>,
}

pub fn are_there(f: &Function, cfg: &Cfg) -> bool {
    let compares = |i: InstId| matches!(f.insts[i].op, Inst::Cmp(Cc::Eq | Cc::Ne, _, k) if member(f, k).is_some());
    cfg.rpo.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| compares(**i)).take(FEWEST).count() == FEWEST
}

pub fn join(f: &mut Function, cfg: &Cfg, uses: &[u32]) -> bool {
    let mut inner = BitSet::new(f.values.len());
    let mut roots = vec![];
    for &b in &cfg.rpo {
        for (at, &i) in f.blocks[b].insts.iter().enumerate() {
            let Some((o, x, y)) = joins(f, f.insts[i].first) else { continue };
            for v in [x, y] {
                if uses[v.0 as usize] == 1 && joins(f, v).is_some_and(|j| j.0 == o) {
                    inner.insert(v.0 as usize);
                }
            }
            roots.push((b, at));
        }
    }
    let mut changed = false;
    for (b, at) in roots.into_iter().rev() {
        let v = f.insts[f.blocks[b].insts[at]].first;
        changed |= !inner.contains(v.0 as usize) && join_tree(f, b, at, &inner, uses);
    }
    changed
}

fn joins(f: &Function, v: Value) -> Option<(BinOp, Value, Value)> {
    match f.def_inst(v.some()?) {
        Some(Inst::Bin(o @ (BinOp::And | BinOp::Or), a, b)) => Some((o, a, b)),
        _ => None,
    }
}

fn member(f: &Function, k: Value) -> Option<u64> {
    match f.def_inst(k)? {
        Inst::Iconst(ty, c) if ty.is_int() && ty != Type::B1 => Some(c as u64 & u64::MAX >> (64 - ty.scalar_bits())),
        Inst::Vconst(ty, c) if ty.scalar() == Type::I8 && ty.lanes() as usize >= BLOCK => {
            let bytes = &f.consts[c];
            bytes.iter().all(|x| *x == bytes[0] && *x < 0x80).then_some(bytes[0] as u64)
        }
        _ => None,
    }
}

fn join_tree(f: &mut Function, b: Block, at: usize, inner: &BitSet, uses: &[u32]) -> bool {
    let root = f.blocks[b].insts[at];
    let (o, x, y) = joins(f, f.insts[root].first).unwrap();
    let mut leaves = vec![];
    let mut work = vec![y, x];
    while let Some(v) = work.pop() {
        match joins(f, v) {
            Some((p, x, y)) if p == o && inner.contains(v.0 as usize) => work.extend([y, x]),
            _ => leaves.push(v),
        }
    }
    if !(FEWEST..=MOST).contains(&leaves.len()) {
        return false;
    }
    let wanted = if o == BinOp::Or { Cc::Eq } else { Cc::Ne };
    let mut sets: Vec<Set> = vec![];
    for &l in &leaves {
        let Some(Inst::Cmp(cc, of, k)) = f.def_inst(l) else { continue };
        let Some(k) = member(f, k).filter(|_| cc == wanted && uses[l.0 as usize] == 1) else { continue };
        let set = match sets.iter_mut().find(|s| s.of == of) {
            Some(s) => s,
            None => {
                sets.push(Set { of, members: vec![], gone: vec![] });
                sets.last_mut().unwrap()
            }
        };
        if f.ty(of).is_vector() && set.members.iter().any(|m| *m != k && m % BLOCK as u64 == k % BLOCK as u64) {
            continue;
        }
        set.members.push(k);
        set.gone.push(l);
    }
    let mut made = vec![];
    for s in sets {
        let test = match f.ty(s.of).is_vector() {
            true => looked_up(f, &s, wanted, root, &mut made),
            false => bit_of(f, &s, wanted, root, &mut made),
        };
        if let Some(test) = test {
            leaves.retain(|l| !s.gone.contains(l));
            leaves.push(test);
        }
    }
    if made.is_empty() {
        return false;
    }
    let last = leaves.pop().unwrap();
    let ty = f.ty(last);
    let before = leaves.pop();
    f.insts[root].op = match before {
        None => {
            made.pop();
            let Def::Inst(only, _) = f.values[last].def else { unreachable!() };
            f.insts[only].op
        }
        Some(before) => {
            let all = leaves.into_iter().fold(before, |all, l| add(f, root, &mut made, Inst::Bin(o, all, l), ty));
            Inst::Bin(o, all, last)
        }
    };
    f.blocks[b].insts.splice(at..at, made);
    true
}

fn add(f: &mut Function, root: InstId, made: &mut Vec<InstId>, op: Inst, ty: Type) -> Value {
    let i = f.make_inst(op, &[ty], f.spans[root]);
    made.push(i);
    f.insts[i].first
}

fn bit_of(f: &mut Function, s: &Set, wanted: Cc, root: InstId, made: &mut Vec<InstId>) -> Option<Value> {
    let (least, most) = (*s.members.iter().min()?, *s.members.iter().max()?);
    let from = if most < 64 { 0 } else { least };
    if most - from >= 64 {
        return None;
    }
    let bits = s.members.iter().fold(0u64, |bits, m| bits | 1 << (m - from));
    if (bits.count_ones() as usize) < FEWEST {
        return None;
    }
    let ty = f.ty(s.of);
    let mut put = |op: Inst, ty: Type| add(f, root, made, op, ty);
    let mut at = s.of;
    if from > 0 {
        let from = put(Inst::Iconst(ty, (from << (64 - ty.scalar_bits())) as i64 >> (64 - ty.scalar_bits())), ty);
        at = put(Inst::Bin(BinOp::Sub, at, from), ty);
    }
    let most = put(Inst::Iconst(ty, (most - from) as i64), ty);
    let (o, cc, bits) = if wanted == Cc::Eq { (BinOp::And, Cc::Ule, bits) } else { (BinOp::Or, Cc::Ugt, !bits) };
    let near = put(Inst::Cmp(cc, at, most), Type::B1);
    let bits = put(Inst::Iconst(Type::I64, bits as i64), Type::I64);
    if ty != Type::I64 {
        at = put(Inst::Cast(CastOp::Zext, Type::I64, at), Type::I64);
    }
    let bit = put(Inst::Bin(BinOp::LShr, bits, at), Type::I64);
    let bit = put(Inst::Cast(CastOp::Trunc, Type::B1, bit), Type::B1);
    Some(put(Inst::Bin(o, near, bit), Type::B1))
}

fn looked_up(f: &mut Function, s: &Set, wanted: Cc, root: InstId, made: &mut Vec<InstId>) -> Option<Value> {
    let mut table = [0u8; BLOCK];
    table[0] = 1;
    s.members.iter().for_each(|m| table[*m as usize % BLOCK] = *m as u8);
    let mut distinct = s.members.clone();
    distinct.sort_unstable();
    distinct.dedup();
    if distinct.len() < FEWEST {
        return None;
    }
    let (ty, mask) = (f.ty(s.of), f.ty(s.gone[0]));
    let c = f.consts.push(table.repeat(ty.lanes() as usize / BLOCK).into());
    let table = add(f, root, made, Inst::Vconst(ty, c), ty);
    let same = add(f, root, made, Inst::ShuffleBytes(table, s.of), ty);
    Some(add(f, root, made, Inst::Cmp(wanted, s.of, same), mask))
}
