use dream_base::{FxHashMap, FxHashSet};
use dream_ir::build::Builder;
use dream_ir::*;

const WHOLE: u32 = 16;
const LEAST_LEVELS: u32 = 2;

struct Part {
    at: usize,
    adds: InstId,
    first: u32,
    lanes: u32,
}
struct Source {
    of: Value,
    signed: bool,
    total: InstId,
    parts: Vec<Part>,
}
struct Uses {
    count: FxHashMap<Value, u32>,
    by: FxHashMap<Value, InstId>,
}

pub fn in_pairs(f: &Function) -> Option<Function> {
    let loops = around(f);
    if loops.is_empty() {
        return None;
    }
    let uses = uses_of(f);
    let mut out: Option<Function> = None;
    let mut instead: FxHashMap<Value, Value> = FxHashMap::default();
    for (b, enters, again) in loops {
        let found = sources(f, &uses, b, again);
        if !found.is_empty() {
            rewrite(out.get_or_insert_with(|| f.clone()), &mut instead, b, enters, again, &found);
        }
    }
    let mut f = out?;
    let last = |v: Value| std::iter::successors(Some(v), |v| instead.get(v).copied()).last().unwrap();
    for b in f.blocks.ids().collect::<Vec<_>>() {
        for k in 0..f.blocks[b].insts.len() {
            f.map_operands(f.blocks[b].insts[k], last);
        }
        f.map_term_operands(b, last);
    }
    Some(f)
}

fn around(f: &Function) -> Vec<(Block, Target, Target)> {
    let is_sum = |v: &Value| f.ty(*v).bytes() == WHOLE && f.ty(*v).is_vector() && f.ty(*v).scalar_bytes() >= 4 && f.ty(*v).scalar().is_gpr();
    let again = |b: Block| match f.blocks[b].term {
        Term::Br { then, els, .. } if (then.block == b) != (els.block == b) && f.blocks[b].params.iter().any(is_sum) => Some((b, if then.block == b { then } else { els })),
        _ => None,
    };
    let loops: Vec<(Block, Target)> = f.blocks.ids().skip(1).filter_map(again).collect();
    if loops.is_empty() {
        return vec![];
    }
    let mut enters: FxHashMap<Block, Vec<Option<Target>>> = loops.iter().map(|l| (l.0, vec![])).collect();
    for (p, d) in f.blocks.iter_enumerated() {
        let hands_all = matches!(d.term, Term::Jump(_) | Term::Br { .. });
        f.successors(p, |t| {
            if t.block != p
                && let Some(all) = enters.get_mut(&t.block)
            {
                all.push(if hands_all { Some(t) } else { None });
            }
        });
    }
    loops.into_iter().filter_map(|(b, again)| if let [Some(t)] = enters[&b][..] { Some((b, t, again)) } else { None }).collect()
}

fn uses_of(f: &Function) -> Uses {
    let mut u = Uses { count: FxHashMap::default(), by: FxHashMap::default() };
    for d in f.blocks.iter() {
        for i in &d.insts {
            f.operands(&f.insts[*i].op, |v| {
                *u.count.entry(v).or_default() += 1;
                u.by.insert(v, *i);
            });
        }
        f.term_operands(&d.term, |v| *u.count.entry(v).or_default() += 2);
    }
    u
}

impl Uses {
    fn only(&self, v: Value) -> Option<InstId> {
        if self.count.get(&v) == Some(&1) { self.by.get(&v).copied() } else { None }
    }
}

fn total_of(f: &Function, uses: &Uses, next: Value) -> Option<InstId> {
    if uses.count.get(&next) != Some(&3) {
        return None;
    }
    let mut by = *uses.by.get(&next)?;
    loop {
        match f.insts[by].op {
            Inst::Bin(BinOp::Add, ..) => by = uses.only(f.insts[by].first)?,
            Inst::Reduce(RedOp::Add, _) => return Some(by),
            _ => return None,
        }
    }
}

fn sources(f: &Function, uses: &Uses, b: Block, again: Target) -> Vec<Source> {
    let mut found: Vec<Source> = vec![];
    let inside: FxHashSet<InstId> = f.blocks[b].insts.iter().copied().collect();
    for (at, (&p, &next)) in f.blocks[b].params.iter().zip(&f.vals[again.args]).enumerate() {
        let ty = f.ty(p);
        let Def::Inst(adds, _) = f.values[next].def else { continue };
        if ty.bytes() != WHOLE || !ty.is_vector() || ty.scalar_bytes() < 4 || !ty.scalar().is_gpr() || uses.only(p) != Some(adds) || !inside.contains(&adds) {
            continue;
        }
        let Inst::Bin(BinOp::Add, x, y) = f.insts[adds].op else { continue };
        let added = if x == p { y } else { x };
        let Some(total) = total_of(f, uses, next).filter(|t| !inside.contains(t)) else { continue };
        let Some((of, signed, first)) = widest_source(f, added) else { continue };
        let part = Part { at, adds, first, lanes: ty.lanes() };
        match found.iter_mut().find(|s| s.of == of && s.signed == signed && s.total == total) {
            Some(s) => s.parts.push(part),
            None => found.push(Source { of, signed, total, parts: vec![part] }),
        }
    }
    found.retain(|s| {
        let lanes = f.ty(s.of).lanes();
        let mut seen = vec![0; lanes as usize];
        s.parts.iter().for_each(|p| (p.first..p.first + p.lanes).for_each(|l| seen[l as usize] += 1));
        seen.iter().all(|n| *n == 1)
    });
    found
}

fn widest_source(f: &Function, added: Value) -> Option<(Value, bool, u32)> {
    let count = f.ty(added).lanes();
    let (mut v, mut first, mut signed) = (added, 0, None);
    loop {
        match f.def_inst(v) {
            Some(Inst::Cast(o @ (CastOp::Zext | CastOp::Sext), _, x)) if f.ty(x).scalar() != Type::B1 => {
                if signed.is_some_and(|s| s != (o == CastOp::Sext)) {
                    break;
                }
                signed = Some(o == CastOp::Sext);
                v = x;
            }
            Some(Inst::Shuffle(a, _, m)) if signed.is_some() => {
                let from = f.consts[m][first as usize] as u32;
                let in_a_row = (0..count).all(|k| f.consts[m][(first + k) as usize] as u32 == from + k);
                if !in_a_row || from + count > f.ty(a).lanes() || f.ty(v).scalar() == Type::B1 {
                    break;
                }
                (v, first) = (a, from);
            }
            _ => break,
        }
    }
    let levels = (f.ty(added).scalar_bytes() / f.ty(v).scalar_bytes()).ilog2();
    (levels >= LEAST_LEVELS && f.ty(v).bytes() == WHOLE).then_some((v, signed?, first))
}

fn rewrite(f: &mut Function, instead: &mut FxHashMap<Value, Value>, b: Block, enters: Target, again: Target, found: &[Source]) {
    let insts = std::mem::take(&mut f.blocks[b].insts);
    let term = std::mem::replace(&mut f.blocks[b].term, Term::None);
    let mut e = Builder::at(f, b);
    for i in insts {
        if let Some(s) = found.iter().find(|s| s.parts[0].adds == i) {
            e.span = e.f.spans[i];
            let p = e.f.blocks[b].params[s.parts[0].at];
            let to = e.f.ty(p);
            let sum = added_in_pairs(&mut e, s.of, s.signed, to);
            e.f.insts[i].op = Inst::Bin(BinOp::Add, p, sum);
        }
        e.f.blocks[b].insts.push(i);
    }
    f.blocks[b].term = term;
    for p in found.iter().flat_map(|s| &s.parts[1..]) {
        let (next, first) = (f.vals[again.args][p.at], f.vals[enters.args][p.at]);
        instead.insert(next, first);
        instead.insert(f.blocks[b].params[p.at], first);
    }
    let gone: Vec<usize> = found.iter().flat_map(|s| &s.parts[1..]).map(|p| p.at).collect();
    without(f, b, enters, again, &gone);
}
fn without(f: &mut Function, b: Block, enters: Target, again: Target, gone: &[usize]) {
    let mut k = 0;
    f.blocks[b].params.retain(|_| (!gone.contains(&k), k += 1).0);
    for (k, p) in f.blocks[b].params.clone().into_iter().enumerate() {
        f.values[p].def = Def::Param(b, k as u32);
    }
    let fewer = |f: &mut Function, t: Target| {
        let args: Vec<Value> = f.vals[t.args].iter().enumerate().filter(|a| !gone.contains(&a.0)).map(|a| *a.1).collect();
        Target { block: b, args: f.vals.extend(args) }
    };
    let (first, next) = (fewer(f, enters), fewer(f, again));
    for d in f.blocks.iter_mut() {
        let to = |t: &mut Target| {
            if *t == enters {
                *t = first;
            } else if *t == again {
                *t = next;
            }
        };
        match &mut d.term {
            Term::Jump(t) => to(t),
            Term::Br { then, els, .. } => {
                to(then);
                to(els);
            }
            _ => {}
        }
    }
}

fn added_in_pairs(e: &mut Builder, v: Value, signed: bool, to: Type) -> Value {
    let mut v = v;
    while e.f.ty(v).scalar_bytes() < to.scalar_bytes() {
        let bits = e.f.ty(v).scalar_bits();
        let lane = if bits == 8 { Type::I16 } else if bits == 16 { Type::I32 } else { Type::I64 };
        let wide = lane.vec(WHOLE / lane.bytes());
        let size = lane.bytes() as usize;
        let every = |e: &mut Builder, k: u64| e.vconst(wide, &k.to_le_bytes()[..size].repeat(WHOLE as usize / size));
        let x = e.cast(CastOp::Bitcast, wide, v);
        let half = every(e, bits as u64);
        let (low, high) = if signed {
            let up = e.bin(BinOp::Shl, x, half);
            (e.bin(BinOp::AShr, up, half), e.bin(BinOp::AShr, x, half))
        } else {
            let mask = every(e, u64::MAX >> (64 - bits));
            (e.bin(BinOp::And, x, mask), e.bin(BinOp::LShr, x, half))
        };
        v = e.bin(BinOp::Add, low, high);
    }
    v
}
