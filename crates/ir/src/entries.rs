use crate::cfg::Cfg;
use crate::{Block, Builder, CastOp, Function, Inst, Target, Term, Type, Value};
use dream_base::BitSet;

const MOST_HEADS_TRIED: usize = 32;

struct Tangle {
    entries: Vec<Block>,
    heads_of_their_own: Vec<bool>,
    inside: BitSet,
}

pub fn enter_loops_at_one_place(f: &mut Function) -> bool {
    let mut changed = false;
    while let Some(tangle) = loop_with_several_entries(f) {
        enter_at_one_place(f, &tangle);
        changed = true;
    }
    changed
}

fn share(rooms: &mut Vec<Type>, types: &[Type]) -> Vec<usize> {
    let mut taken = vec![false; rooms.len()];
    types
        .iter()
        .map(|ty| {
            let free = (0..rooms.len()).find(|k| !taken[*k] && rooms[*k] == *ty);
            let k = free.unwrap_or_else(|| {
                rooms.push(*ty);
                taken.push(false);
                rooms.len() - 1
            });
            taken[k] = true;
            k
        })
        .collect()
}

fn enter_at_one_place(f: &mut Function, Tangle { entries, heads_of_their_own, inside }: &Tangle) {
    let given = f.blocks.len();
    let gate = f.add_block();
    let label = f.add_param(gate, Type::I32);
    let wanted: Vec<Vec<Type>> = entries.iter().map(|e| f.blocks[*e].params.iter().map(|v| f.ty(*v)).collect()).collect();
    let mut rooms = vec![];
    let places: Vec<Vec<usize>> = wanted.iter().map(|types| share(&mut rooms, types)).collect();
    let params: Vec<Value> = rooms.iter().map(|ty| f.add_param(gate, *ty)).collect();
    for b in f.blocks.ids().filter(|b| *b != gate).collect::<Vec<_>>() {
        let direct = matches!(f.blocks[b].term, Term::Jump(_));
        let leading = matches!(f.blocks[b].term, Term::Invoke { .. });
        let mut targets = vec![];
        f.successors(b, |t| targets.push(t));
        for t in &mut targets {
            let Some(k) = entries.iter().position(|e| *e == t.block) else { continue };
            if heads_of_their_own[k] && (b.0 as usize) < given && inside.contains(b.0 as usize) {
                continue;
            }
            let mut from = b;
            if !direct {
                let lead = if leading { &wanted[k][..wanted[k].len() - t.args.len()] } else { &[] };
                *t = block_that_jumps(f, *t, lead, b);
                from = t.block;
            }
            let Term::Jump(old) = std::mem::replace(&mut f.blocks[from].term, Term::None) else { unreachable!() };
            let given = f.vals[old.args].to_vec();
            let span = f.blocks[from].term_span;
            let mut x = Builder::at(f, from);
            x.span = span;
            let mut args = vec![x.iconst(Type::I32, k as i64)];
            for (at, ty) in rooms.iter().enumerate() {
                let own = places[k].iter().position(|p| *p == at);
                args.push(own.map_or_else(|| zero(&mut x, *ty), |i| given[i]));
            }
            x.jump(gate, &args);
            if direct {
                let Term::Jump(new) = f.blocks[from].term else { unreachable!() };
                *t = new;
            }
        }
        let mut targets = targets.into_iter();
        f.map_targets(b, |_| targets.next().unwrap());
    }
    let targets: Vec<(i64, Target)> = entries
        .iter()
        .zip(&places)
        .enumerate()
        .map(|(k, (e, place))| {
            let args = f.vals.extend(place.iter().map(|at| params[*at]));
            let to = Target { block: *e, args };
            (k as i64, if args.is_empty() { to } else { block_that_jumps(f, to, &[], gate) })
        })
        .collect();
    let default = targets[0].1;
    let cases = f.cases.extend(targets.into_iter().skip(1));
    f.blocks[gate].term = Term::Switch { val: label, cases, default };
}

fn entries_of(f: &Function, cfg: &Cfg, cycle: &[Block]) -> (BitSet, Vec<Block>) {
    let mut inside = BitSet::new(f.blocks.len());
    cycle.iter().for_each(|b| _ = inside.insert(b.0 as usize));
    let entries = cycle.iter().copied().filter(|b| *b == Function::ENTRY || cfg.preds[*b].iter().any(|p| !inside.contains(p.0 as usize))).collect();
    (inside, entries)
}

fn loop_with_several_entries(f: &Function) -> Option<Tangle> {
    let cfg = Cfg::compute(f);
    if !cfg.has_loops_with_several_entries() {
        return None;
    }
    let mut work = vec![cfg.rpo.clone()];
    while let Some(blocks) = work.pop() {
        for cycle in cycles(f, &blocks) {
            let (inside, mut entries) = entries_of(f, &cfg, &cycle);
            if entries.len() > 1 {
                let without = |e: Block| {
                    let rest: Vec<Block> = cycle.iter().copied().filter(|b| *b != e).collect();
                    cycles(f, &rest)
                };
                let tried = entries.len().min(MOST_HEADS_TRIED);
                let outermost = (0..tried).rev().max_by_key(|k| without(entries[*k]).iter().map(Vec::len).sum::<usize>()).unwrap();
                entries.swap(0, outermost);
                let within: Vec<(BitSet, Vec<Block>)> = without(entries[0]).iter().map(|c| entries_of(f, &cfg, c)).collect();
                let is_a_head = |e: &Block| *e != entries[0] && within.iter().all(|(inside, heads)| !inside.contains(e.0 as usize) || heads[..] == [*e]);
                let heads_of_their_own = entries.iter().map(is_a_head).collect();
                return Some(Tangle { entries, heads_of_their_own, inside });
            }
            let rest: Vec<Block> = cycle.into_iter().filter(|b| *b != entries[0]).collect();
            if !rest.is_empty() {
                work.push(rest);
            }
        }
    }
    None
}

fn cycles(f: &Function, blocks: &[Block]) -> Vec<Vec<Block>> {
    const UNSEEN: u32 = u32::MAX;
    let n = f.blocks.len();
    let mut within = vec![false; n];
    blocks.iter().for_each(|b| within[b.0 as usize] = true);
    let next: Vec<Vec<Block>> = f
        .blocks
        .ids()
        .map(|b| {
            let mut to = vec![];
            if within[b.0 as usize] {
                f.successors(b, |t| to.push(t.block));
                to.retain(|t| within[t.0 as usize]);
            }
            to
        })
        .collect();
    let (mut number, mut low, mut open) = (vec![UNSEEN; n], vec![0u32; n], vec![false; n]);
    let (mut count, mut stack, mut found) = (0, vec![], vec![]);
    for &root in blocks {
        if number[root.0 as usize] != UNSEEN {
            continue;
        }
        let mut path: Vec<(Block, usize)> = vec![(root, 0)];
        while let Some((b, k)) = path.last_mut() {
            let i = b.0 as usize;
            if *k == 0 {
                (number[i], low[i], open[i]) = (count, count, true);
                count += 1;
                stack.push(*b);
            }
            if let Some(&t) = next[i].get(*k) {
                *k += 1;
                let j = t.0 as usize;
                if number[j] == UNSEEN {
                    path.push((t, 0));
                } else if open[j] {
                    low[i] = low[i].min(number[j]);
                }
                continue;
            }
            let b = *b;
            path.pop();
            if let Some((p, _)) = path.last() {
                let p = p.0 as usize;
                low[p] = low[p].min(low[i]);
            }
            if low[i] == number[i] {
                let mut cycle = vec![];
                loop {
                    let x = stack.pop().unwrap();
                    open[x.0 as usize] = false;
                    cycle.push(x);
                    if x == b {
                        break;
                    }
                }
                if cycle.len() > 1 || next[i].contains(&b) {
                    found.push(cycle);
                }
            }
        }
    }
    found
}

pub fn zero(x: &mut Builder, ty: Type) -> Value {
    if ty.is_vector() {
        x.vconst(ty, &vec![0; ty.bytes() as usize])
    } else if ty.is_float() {
        x.ins(Inst::Fconst(ty, 0))
    } else if ty.is_ptr() {
        let none = x.i64(0);
        x.cast(CastOp::IntToPtr, ty, none)
    } else {
        x.iconst(ty, 0)
    }
}

pub fn block_that_jumps(f: &mut Function, to: Target, leading: &[Type], like: Block) -> Target {
    let b = f.add_block();
    let mut args: Vec<Value> = leading.iter().map(|ty| f.add_param(b, *ty)).collect();
    args.extend_from_slice(&f.vals[to.args].to_vec());
    let args = f.vals.extend(args);
    f.blocks[b].term = Term::Jump(Target { block: to.block, args });
    f.blocks[b].term_span = f.blocks[like].term_span;
    f.blocks[b].cold = f.blocks[to.block].cold;
    Target { block: b, args: Default::default() }
}
