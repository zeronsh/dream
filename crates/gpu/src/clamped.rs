use dream_base::{FxHashMap, Span};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::{BinOp, Block, Def, Function, Inst, InstId, Term, Type, Value};

struct Clamp {
    first: InstId,
    last: InstId,
    from: Value,
    less: u32,
    most: Value,
    times: Option<Value>,
    base: Value,
    pre: Block,
}

fn above(f: &Function, v: Value) -> Option<(Value, u32)> {
    let number = |v: Value| f.as_iconst(v).map(|k| k as u32).filter(|k| *k != 0);
    let is = |v: Value, op: BinOp| match f.def_inst(v) {
        Some(Inst::Bin(o, a, b)) if o == op => Some((a, b)),
        _ => None,
    };
    if let Some((from, less)) = is(v, BinOp::USubSat) {
        return number(less).map(|k| (from, k));
    }
    let (a, k) = if let Some((a, b)) = is(v, BinOp::Add) {
        if f.as_iconst(b).is_some() { (a, number(b)?.wrapping_neg()) } else { (b, number(a)?.wrapping_neg()) }
    } else {
        let (a, b) = is(v, BinOp::Sub)?;
        if let Some((x, y)) = is(b, BinOp::UMin)
            && let Some(k) = if x == a { number(y) } else if y == a { number(x) } else { None }
        {
            return Some((a, k));
        }
        (a, number(b)?)
    };
    let (x, y) = is(a, BinOp::UMax)?;
    if number(y) == Some(k) { Some((x, k)) } else if number(x) == Some(k) { Some((y, k)) } else { None }
}

fn clamps(f: &Function) -> Vec<Clamp> {
    let cfg = Cfg::compute(f);
    let loops = Loops::compute(f, &cfg);
    let mut users: FxHashMap<Value, Vec<InstId>> = FxHashMap::default();
    let mut elsewhere: FxHashMap<Value, usize> = FxHashMap::default();
    for b in f.blocks.ids() {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| users.entry(v).or_default().push(*i));
        }
        f.term_operands(&f.blocks[b].term, |v| *elsewhere.entry(v).or_default() += 1);
    }
    let only_user = |v: Value| match users.get(&v).map(|u| &u[..]) {
        Some([i]) if !elsewhere.contains_key(&v) => Some(*i),
        _ => None,
    };
    let mut out = vec![];
    for (id, l) in loops.loops.iter_enumerated() {
        let before: Vec<Block> = cfg.preds[l.header].iter().copied().filter(|p| !l.blocks.contains(p)).collect();
        let [pre] = before[..] else { continue };
        if !matches!(f.blocks[pre].term, Term::Jump(_)) {
            continue;
        }
        let stays = |v: Value| match f.values[v].def {
            Def::Inst(i, _) => !l.blocks.iter().any(|b| f.blocks[*b].insts.contains(&i)),
            _ => !l.blocks.iter().any(|b| f.blocks[*b].params.contains(&v)),
        };
        for &b in l.blocks.iter().filter(|b| loops.of[**b] == id) {
            for &i in &f.blocks[b].insts {
                let Inst::Bin(BinOp::UMin, x, y) = f.insts[i].op else { continue };
                if f.insts[i].count != 1 || f.ty(f.insts[i].first) != Type::I32 {
                    continue;
                }
                let Some((part, most)) = [(x, y), (y, x)].into_iter().find(|(a, most)| stays(*most) && above(f, *a).is_some()) else { continue };
                let Some((from, less)) = above(f, part) else { continue };
                let Some(mut last) = only_user(f.insts[i].first) else { continue };
                let mut held = f.insts[i].first;
                let mut times = None;
                if let Inst::Bin(BinOp::Mul, p, q) = f.insts[last].op
                    && let Some(k) = if p == held && stays(q) { Some(q) } else if q == held && stays(p) { Some(p) } else { None }
                {
                    held = f.insts[last].first;
                    times = Some(k);
                    let Some(next) = only_user(held) else { continue };
                    last = next;
                }
                let Inst::Bin(BinOp::Add, p, q) = f.insts[last].op else { continue };
                let base = if p == held { q } else { p };
                if base != held && stays(base) {
                    out.push(Clamp { first: i, last, from, less, most, times, base, pre });
                }
            }
        }
    }
    out
}

pub fn hold_once(f: &mut Function) {
    let all = clamps(f);
    if all.is_empty() {
        return;
    }
    let mut known: FxHashMap<(Block, Inst), Value> = FxHashMap::default();
    for c in all {
        let mut ahead = |f: &mut Function, op: Inst| {
            let op = match op {
                Inst::Bin(o, a, b) => match (o, f.as_iconst(a).map(|a| a as u32), f.as_iconst(b).map(|b| b as u32)) {
                    (BinOp::UMin, Some(a), Some(b)) => Inst::Iconst(Type::I32, a.min(b) as i32 as i64),
                    (BinOp::Add, Some(a), Some(b)) => Inst::Iconst(Type::I32, a.wrapping_add(b) as i32 as i64),
                    (BinOp::Mul, Some(a), Some(b)) => Inst::Iconst(Type::I32, a.wrapping_mul(b) as i32 as i64),
                    (BinOp::Sub, Some(a), Some(b)) => Inst::Iconst(Type::I32, a.wrapping_sub(b) as i32 as i64),
                    _ => op,
                },
                _ => op,
            };
            *known.entry((c.pre, op)).or_insert_with(|| {
                let i = f.make_inst(op, &[Type::I32], Span::NONE);
                f.blocks[c.pre].insts.push(i);
                f.insts[i].first
            })
        };
        let less = ahead(f, Inst::Iconst(Type::I32, c.less as i32 as i64));
        let room = ahead(f, Inst::Iconst(Type::I32, (u32::MAX - c.less) as i32 as i64));
        let most = ahead(f, Inst::Bin(BinOp::UMin, c.most, room));
        let limit = ahead(f, Inst::Bin(BinOp::Add, most, less));
        let back = match c.times {
            Some(k) => ahead(f, Inst::Bin(BinOp::Mul, k, less)),
            None => less,
        };
        let base = ahead(f, Inst::Bin(BinOp::Sub, c.base, back));
        let at = f.blocks.ids().find(|b| f.blocks[*b].insts.contains(&c.first)).unwrap();
        let least = f.make_inst(Inst::Bin(BinOp::UMax, c.from, less), &[Type::I32], Span::NONE);
        let place = f.blocks[at].insts.iter().position(|i| *i == c.first).unwrap();
        f.blocks[at].insts.insert(place, least);
        f.insts[c.first].op = Inst::Bin(BinOp::UMin, f.insts[least].first, limit);
        f.map_operands(c.last, |v| if v == c.base { base } else { v });
    }
    crate::sums::sweep(f);
}
