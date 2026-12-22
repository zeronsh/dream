use super::edit::*;
use super::known::Known;
use super::poly::Poly;
use super::scev::*;
use dream_base::FxHashMap;
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub fn run(f: &mut Function, k: &mut Known) -> bool {
    let merged = merge(f, &k.nest(f));
    if merged {
        k.insts();
    }
    let later = start_later(f, &k.nest(f));
    if later {
        k.insts();
    }
    merged | later
}

#[derive(Default)]
struct Uses {
    sums: Vec<(Value, i64)>,
    addresses: Vec<InstId>,
    edges: usize,
    others: bool,
}

struct Late {
    pre: Block,
    header: Block,
    latch: Block,
    at: usize,
    step: i64,
}

fn uses_of(f: &Function, n: &Nest) -> FxHashMap<Value, Uses> {
    let mut uses: FxHashMap<Value, Uses> = FxHashMap::default();
    for &b in &n.cfg.rpo {
        for &i in &f.blocks[b].insts {
            match f.insts[i].op {
                Inst::Bin(BinOp::Add, x, k) if f.as_iconst(k).is_some() => uses.entry(x).or_default().sums.push((f.insts[i].first, f.as_iconst(k).unwrap())),
                Inst::Addr { base, index, .. } if index.is_some() => {
                    uses.entry(base).or_default().others = true;
                    uses.entry(index).or_default().addresses.push(i);
                }
                ref op => f.operands(op, |v| uses.entry(v).or_default().others = true),
            }
        }
        let jumps = matches!(f.blocks[b].term, Term::Jump(_) | Term::Br { .. });
        f.term_operands(&f.blocks[b].term, |v| uses.entry(v).or_default().others |= !jumps);
        if jumps {
            f.successors(b, |t| f.vals[t.args].iter().for_each(|v| uses.entry(*v).or_default().edges += 1));
            if let Term::Br { cond, .. } = f.blocks[b].term {
                uses.entry(cond).or_default().others = true;
            }
        }
    }
    uses
}

fn moved(f: &Function, i: InstId, step: i64) -> Option<Inst> {
    let Inst::Addr { base, index, scale, disp } = f.insts[i].op else { return None };
    let disp = step.checked_mul(scale as i64).and_then(|d| (disp as i64).checked_sub(d)).and_then(|d| i32::try_from(d).ok())?;
    Some(Inst::Addr { base, index, scale, disp })
}

fn start_later(f: &mut Function, n: &Nest) -> bool {
    let uses = uses_of(f, n);
    let mut found = vec![];
    let mut map = Subst::default();
    for shape in n.shape.iter().flatten() {
        for (at, p) in f.blocks[shape.header].params.iter().enumerate() {
            let next = edge_args(f, shape.latch, shape.header)[at];
            let (Some(own), Some(after)) = (uses.get(p), uses.get(&next)) else { continue };
            let Some(step) = own.sums.iter().find(|s| s.0 == next).map(|s| s.1) else { continue };
            let alone = !own.others && own.edges == 0 && own.sums.iter().all(|s| s.1 == step) && own.addresses.iter().all(|i| moved(f, *i, step).is_some());
            let wasted = !after.others && after.edges == 1 && after.addresses.is_empty() && after.sums.iter().any(|s| s.1 == step);
            if f.ty(*p) == Type::I64 && alone && wasted {
                found.push((Late { pre: shape.pre, header: shape.header, latch: shape.latch, at, step }, own.addresses.clone()));
                own.sums.iter().for_each(|s| {
                    map.insert(s.0, *p);
                });
            }
        }
    }
    replace_uses(f, n.cfg.rpo.iter().copied(), &map);
    for (l, addresses) in &found {
        for i in addresses {
            f.insts[*i].op = moved(f, *i, l.step).unwrap();
        }
        for from in [l.pre, l.latch] {
            let old = edge_args(f, from, l.header)[l.at];
            let step = append(f, from, Inst::Iconst(Type::I64, l.step), dream_base::Span::NONE);
            let new = append(f, from, Inst::Bin(BinOp::Add, old, step), dream_base::Span::NONE);
            for_targets(f, from, |t, vals| {
                if t.block == l.header {
                    let mut args = vals[t.args].to_vec();
                    args[l.at] = new;
                    t.args = vals.extend(args);
                }
            });
        }
    }
    !found.is_empty()
}

fn merge(f: &mut Function, n: &Nest) -> bool {
    let mut twins: Vec<(LoopId, usize, usize, i64)> = vec![];
    {
        let mut s = Scev::new(f, n);
        for (l, shape) in n.shape.iter_enumerated() {
            let Some(shape) = shape else { continue };
            s.focus(l);
            let params = &f.blocks[shape.header].params;
            let mut kept: Vec<(usize, Type, Poly)> = vec![];
            for (k, p) in params.iter().enumerate() {
                let ty = f.ty(*p);
                if ty.is_vector() || ty.is_float() || ty.is_ptr() || ty == Type::B1 {
                    continue;
                }
                let Some(at) = position(&mut s, l, shape, *p, k) else { continue };
                let same = kept.iter().filter(|q| q.1 == ty).find_map(|q| Some((q.0, at.sub(&q.2)?.wrapped(ty.scalar_bits()).as_const()?)));
                match same {
                    Some((q, d)) => twins.push((l, k, q, d)),
                    None => kept.push((k, ty, at)),
                }
            }
        }
    }
    let mut map = Subst::default();
    for (l, k, q, d) in &twins {
        let h = n.loops.loops[*l].header;
        let (p, q) = (f.blocks[h].params[*k], f.blocks[h].params[*q]);
        let v = if *d == 0 {
            q
        } else {
            let ty = f.ty(q);
            let c = insert_before(f, h, 0, iconst_of(ty, *d), dream_base::Span::NONE);
            insert_before(f, h, 1, Inst::Bin(BinOp::Add, q, c), dream_base::Span::NONE)
        };
        map.insert(p, v);
    }
    if map.is_empty() {
        return false;
    }
    replace_uses(f, n.cfg.rpo.iter().copied(), &map);
    for (l, loop_) in n.loops.loops.iter_enumerated() {
        let mut dead = vec![false; f.blocks[loop_.header].params.len()];
        twins.iter().filter(|t| t.0 == l).for_each(|t| dead[t.1] = true);
        if dead.contains(&true) {
            remove_params(f, loop_.header, &n.cfg.preds[loop_.header], &dead);
        }
    }
    true
}

fn position(s: &mut Scev, l: LoopId, shape: &LoopShape, p: Value, k: usize) -> Option<Poly> {
    let bits = s.f.ty(p).scalar_bits();
    let own = s.poly(p);
    if let Some((_, d)) = own.split_iter(l)
        && d.as_const().is_some_and(|d| d != 0)
    {
        return Some(own);
    }
    let start = edge_args(s.f, shape.pre, shape.header)[k];
    let next = edge_args(s.f, shape.latch, shape.header)[k];
    let after = s.poly(next);
    let (rest, step) = after.split_iter(l)?;
    let step = step.as_const().filter(|d| *d != 0)?;
    if !s.n.invariant(l, &rest) {
        return None;
    }
    let first = rest.plus(step.wrapping_neg()).wrapped(bits);
    let start = s.poly(start).wrapped(bits);
    (start == first).then(|| after.plus(step.wrapping_neg()).wrapped(bits))
}
