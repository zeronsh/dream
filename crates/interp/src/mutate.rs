use crate::edges::extreme;
use crate::rng::Rng;
use dream_ir::*;

const TRIES: usize = 6;
const LIMITS: [i64; 9] = [0, 1, 2, 7, 8, 20, 64, 100, 1000];

pub fn mutate(m: &mut Module, r: &mut Rng, changes: usize) {
    if m.decls.iter().any(|d| d.attrs.grows != 0) {
        return;
    }
    for i in m.bodies.iter_mut().flatten().flat_map(|f| f.insts.iter_mut()) {
        if let Inst::Load(.., m) = &mut i.op {
            m.flags &= !Mem::DEREF;
        }
    }
    for _ in 0..changes {
        for _ in 0..TRIES {
            let mut next = m.clone();
            if change(&mut next, r) && verify::module(&next).is_ok() {
                *m = next;
                break;
            }
        }
    }
    keep_places_unseen(m);
}

fn keep_places_unseen(m: &mut Module) {
    let numbers = |f: &Function| f.insts.iter().any(|i| matches!(i.op, Inst::Cast(CastOp::PtrToInt | CastOp::Bitcast, _, v) if f.ty(v).is_ptr()));
    if !m.bodies.iter().flatten().any(numbers) {
        return;
    }
    for i in m.bodies.iter_mut().flatten().flat_map(|f| f.insts.iter_mut()) {
        if let Inst::Load(.., m) | Inst::Store(.., m) | Inst::MaskLoad(.., m) | Inst::MaskStore(.., m) = &mut i.op {
            m.flags &= !Mem::VOLATILE;
        }
    }
}

fn change(m: &mut Module, r: &mut Rng) -> bool {
    let ids: Vec<FuncId> = m.bodies.ids().filter(|f| m.bodies[*f].is_some() && m.decls[*f].attrs.laws.hold == 0).collect();
    let id = r.pick(&ids);
    if r.chance(8) {
        return promise(m, id, r);
    }
    let mut f = m.bodies[id].take().unwrap();
    let blocks: Vec<Block> = f.blocks.ids().collect();
    let b = r.pick(&blocks);
    let done = if f.blocks[b].insts.is_empty() || r.chance(12) { terminator(&mut f, b, r) } else { instruction(&mut f, b, r) };
    m.bodies[id] = Some(f);
    done
}

fn promise(m: &mut Module, id: FuncId, r: &mut Rng) -> bool {
    let sig = &mut m.decls[id].sig;
    let places: Vec<usize> = sig.params.iter().enumerate().filter(|p| p.1.ty.is_ptr()).map(|p| p.0).collect();
    if places.is_empty() || m.entry == Some(id) {
        return false;
    }
    let p = &mut sig.params[r.pick(&places)];
    let kind = r.below(5);
    if kind < 2 && m.bodies[id].as_ref().unwrap().insts.iter().any(|n| matches!(n.op, Inst::Cast(CastOp::IntToPtr, ..))) {
        return false;
    }
    match kind {
        0 => p.flags ^= Param::NOALIAS,
        1 => p.flags ^= Param::READONLY,
        2 => p.flags ^= Param::NONNULL,
        3 => p.align_log2 = r.below(6) as u8,
        _ => p.deref = r.pick(&[0, 8, 16, 64]),
    }
    let sig = sig.clone();
    m.bodies[id].as_mut().unwrap().sig = sig;
    true
}

fn terminator(f: &mut Function, b: Block, r: &mut Rng) -> bool {
    match &mut f.blocks[b].term {
        Term::Br { then, els, .. } if r.chance(30) => std::mem::swap(then, els),
        Term::Switch { cases, .. } if r.chance(40) && !f.cases[*cases].is_empty() => {
            let mut arms = f.cases[*cases].to_vec();
            let (k, j) = (r.below(arms.len()), r.below(arms.len()));
            let to = arms[j].1;
            arms[k].1 = to;
            *cases = f.cases.extend(arms);
        }
        Term::Jump(to) if !to.args.is_empty() && r.chance(50) => {
            let to = *to;
            return two_ways(f, b, to, r);
        }
        _ => {
            let mut values = vec![];
            f.term_operands(&f.blocks[b].term.clone(), |v| values.push(v));
            if values.is_empty() {
                return false;
            }
            let from = r.pick(&values);
            let Some(to) = another(f, b, f.blocks[b].insts.len(), from, r) else { return false };
            f.map_term_operands(b, |v| if v == from { to } else { v });
        }
    }
    true
}

fn two_ways(f: &mut Function, b: Block, to: Target, r: &mut Rng) -> bool {
    let end = f.blocks[b].insts.len();
    let mut args = f.vals[to.args].to_vec();
    let k = r.below(args.len());
    let Some(other) = another(f, b, end, args[k], r) else { return false };
    let from = args[k];
    args[k] = other;
    let near: Vec<Value> = f.blocks[b].params.iter().copied().chain(f.blocks[b].insts.iter().flat_map(|i| f.insts[*i].results())).collect();
    let truths: Vec<Value> = near.iter().copied().filter(|v| f.ty(*v) == Type::B1).collect();
    let cond = if !truths.is_empty() && r.chance(60) {
        r.pick(&truths)
    } else {
        let numbers: Vec<Value> = near.into_iter().chain([from, other]).filter(|v| f.ty(*v).is_int() && f.ty(*v) != Type::B1).collect();
        if numbers.is_empty() {
            return false;
        }
        let x = r.pick(&numbers);
        let same: Vec<Value> = numbers.into_iter().filter(|v| f.ty(*v) == f.ty(x)).collect();
        let i = f.make_inst(Inst::Cmp(r.pick(Cc::ALL), x, r.pick(&same)), &[Type::B1], Default::default());
        f.blocks[b].insts.push(i);
        f.insts[i].first
    };
    let args = f.vals.extend(args);
    let mut ways = [to, Target { block: to.block, args }];
    if r.chance(50) {
        ways.reverse();
    }
    f.blocks[b].term = Term::Br { cond, then: ways[0], els: ways[1], hint: Hint::None };
    true
}

fn another(f: &Function, b: Block, at: usize, v: Value, r: &mut Rng) -> Option<Value> {
    let near = f.blocks[b].params.iter().copied().chain(f.blocks[b].insts[..at].iter().flat_map(|i| f.insts[*i].results()));
    let far = f.blocks[Function::ENTRY].params.iter().copied().chain(f.blocks[Function::ENTRY].insts.iter().flat_map(|i| f.insts[*i].results()));
    let same: Vec<Value> = near.chain(far.filter(|_| b != Function::ENTRY)).filter(|x| *x != v && f.ty(*x) == f.ty(v)).collect();
    if same.is_empty() { None } else { Some(r.pick(&same)) }
}

fn instruction(f: &mut Function, b: Block, r: &mut Rng) -> bool {
    let at = r.below(f.blocks[b].insts.len());
    let i = f.blocks[b].insts[at];
    match r.below(10) {
        0 | 1 => {
            let to = r.below(f.blocks[b].insts.len());
            let i = f.blocks[b].insts.remove(at);
            f.blocks[b].insts.insert(to, i);
            to != at
        }
        2..=4 => {
            let mut values = vec![];
            f.operands(&f.insts[i].op, |v| values.push(v));
            if values.is_empty() {
                return edit(f, i, r);
            }
            let from = r.pick(&values);
            let Some(to) = another(f, b, at, from, r) else { return false };
            f.map_operands(i, |v| if v == from { to } else { v });
            true
        }
        _ => edit(f, i, r),
    }
}

fn edit(f: &mut Function, i: InstId, r: &mut Rng) -> bool {
    match &mut f.insts[i].op {
        Inst::Vconst(ty, c) => {
            let ty = *ty;
            let mut bytes = f.consts[*c].to_vec();
            let n = ty.scalar_bytes() as usize;
            let at = n * r.below(bytes.len() / n);
            let value = if r.chance(50) { extreme(r, ty.scalar()) } else { r.pick(&LIMITS) as u64 };
            bytes[at..at + n].copy_from_slice(&value.to_le_bytes()[..n]);
            *c = f.consts.push(bytes.into());
            return true;
        }
        Inst::Shuffle(a, _, c) => {
            let from = 2 * f.values[*a].ty.lanes() as usize;
            let mut picks = f.consts[*c].to_vec();
            let k = r.below(picks.len());
            picks[k] = r.below(from) as u8;
            *c = f.consts.push(picks.into());
            return true;
        }
        _ => {}
    }
    if r.chance(6) && f.insts[i].count == 0 {
        f.insts[i].op = Inst::Nop;
        return true;
    }
    match &mut f.insts[i].op {
        Inst::Iconst(ty, c) if ty.scalar_bits() > 1 => {
            let to = match r.below(5) {
                0 => c.wrapping_add(1),
                1 => c.wrapping_sub(1),
                2 => r.pick(&LIMITS),
                3 => c.wrapping_neg(),
                _ => extreme(r, *ty) as i64,
            };
            *c = crate::sem::sx(to as u64, ty.scalar_bits());
        }
        Inst::Cmp(cc, ..) => *cc = r.pick(Cc::ALL),
        Inst::Bin(op, ..) if !op.is_float() && !op.is_div() => *op = r.pick(&[BinOp::Add, BinOp::Sub, BinOp::Mul, BinOp::And, BinOp::Or, BinOp::Xor, BinOp::Shl, BinOp::LShr, BinOp::AShr, BinOp::UMin, BinOp::SMax]),
        Inst::Ck(op, ..) | Inst::Ovf(op, ..) => *op = r.pick(CkOp::ALL),
        Inst::Cast(op @ (CastOp::Zext | CastOp::Sext), ..) => *op = if *op == CastOp::Zext { CastOp::Sext } else { CastOp::Zext },
        Inst::Load(_, _, off, m) => return access(off, m, true, r),
        Inst::Store(_, _, off, m) => return access(off, m, false, r),
        Inst::Addr { disp, .. } => *disp = disp.wrapping_add(r.pick(&[1, -1, 4, -4, 8, -8, 16, 32])),
        Inst::Fconst(ty, bits) => *bits = if r.chance(50) { extreme(r, *ty) } else { *bits ^ 1 << r.below(ty.scalar_bits() as usize) },
        Inst::Bin(op, a, b) if !op.is_float() => match r.below(3) {
            0 => std::mem::swap(a, b),
            _ => *op = r.pick(&[BinOp::SDiv, BinOp::UDiv, BinOp::SRem, BinOp::URem]),
        },
        Inst::Bin(op, a, b) => match r.below(3) {
            0 => std::mem::swap(a, b),
            _ => *op = r.pick(&BinOp::ALL.iter().copied().filter(|o| o.is_float()).collect::<Vec<_>>()),
        },
        Inst::Un(op, _) if *op != UnOp::MoveMask => {
            let (first, last) = if *op >= UnOp::FNeg { (UnOp::FNeg, UnOp::FRound) } else { (UnOp::Neg, UnOp::Bitrev) };
            *op = r.pick(&UnOp::ALL.iter().copied().filter(|o| (first..=last).contains(o)).collect::<Vec<_>>());
        }
        Inst::Cast(op @ (CastOp::FpToSi | CastOp::FpToUi), ..) => *op = if *op == CastOp::FpToSi { CastOp::FpToUi } else { CastOp::FpToSi },
        Inst::Cast(op @ (CastOp::SiToFp | CastOp::UiToFp), ..) => *op = if *op == CastOp::SiToFp { CastOp::UiToFp } else { CastOp::SiToFp },
        Inst::Fcmp(cc, a, b) => match r.below(3) {
            0 => std::mem::swap(a, b),
            _ => *cc = r.pick(Fcc::ALL),
        },
        Inst::Select(_, a, b) => std::mem::swap(a, b),
        Inst::MulWide(signed, ..) => *signed = !*signed,
        Inst::Carry(subtracts, ..) => *subtracts = !*subtracts,
        Inst::Extract(v, k) | Inst::Insert(v, _, k) => *k = r.below(f.values[*v].ty.lanes() as usize) as u8,
        Inst::ShuffleBytes(a, b) => std::mem::swap(a, b),
        Inst::Reduce(op, v) => {
            let floats = f.values[*v].ty.scalar().is_float();
            *op = r.pick(&RedOp::ALL.iter().copied().filter(|o| (*o >= RedOp::FAdd) == floats).collect::<Vec<_>>());
        }
        Inst::MaskLoad(_, _, _, off, m) => return access(off, m, true, r),
        Inst::MaskStore(_, _, _, off, m) => return access(off, m, false, r),
        Inst::MemCopy(d, s, n, a) | Inst::MemMove(d, s, n, a) => {
            let (d, s, n, a) = (*d, *s, *n, *a);
            f.insts[i].op = match r.below(4) {
                0 => Inst::MemCopy(s, d, n, a),
                1 => Inst::MemCopy(d, s, n, a),
                2 => Inst::MemMove(d, s, n, a),
                _ => Inst::MemCopy(d, s, n, r.below(5) as u8),
            }
        }
        Inst::MemSet(.., a) => *a = r.below(5) as u8,
        Inst::MemCmp(a, b, _) => std::mem::swap(a, b),
        Inst::SlotAddr(_, off) | Inst::GlobalAddr(_, off) => *off += r.pick(&[1, -1, 4, -4, 8, -8, 16, 32]),
        Inst::AtomicRmw(op, ..) => *op = r.pick(RmwOp::OF_PROCESSORS),
        Inst::Valid(_, _, size) => *size = r.pick(&[1, 2, 4, 8, 16]),
        _ => return false,
    }
    true
}

fn access(off: &mut i32, m: &mut Mem, load: bool, r: &mut Rng) -> bool {
    match r.below(8) {
        0 | 1 => *off += r.pick(&[1, -1, 4, -4, 8, -8, 16, 32]),
        2 => m.align_log2 = 0,
        3 | 4 if load => m.flags ^= Mem::INVARIANT,
        5 if load => m.flags ^= Mem::AHEAD,
        6 if m.flags == 0 && !m.alias.is_some() => m.flags = r.pick(&[Mem::VOLATILE, Mem::APART, Mem::PLAIN, Mem::HEADER]),
        _ if m.alias.is_some() => m.alias = AliasId::NONE,
        _ => return false,
    }
    true
}
