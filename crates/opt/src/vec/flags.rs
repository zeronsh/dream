use super::Costs;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::scev::edge_args;
use dream_base::BitSet;
use dream_cpu::Cpu;
use dream_ir::*;

const MAX_DEPTH: u32 = 6;

pub fn widen(f: &mut Function, known: &mut Known, m: &Module, cpu: &Cpu) -> bool {
    let n = known.nest(f);
    let mut work = vec![];
    for l in n.loops.loops.ids() {
        let Some(shape) = n.shape[l].as_ref().filter(|x| x.innermost && !n.cold.contains(x.header.0 as usize)) else { continue };
        let next = edge_args(f, shape.latch, shape.header);
        let carried = |k: usize| f.ty(f.blocks[shape.header].params[k]) == Type::B1 && n.defined_in(l, next[k]) && !f.blocks[shape.header].params.contains(&next[k]);
        let flags: Vec<(usize, Type)> = (0..next.len()).filter(|k| carried(*k)).map(|k| (k, width(f, next[k], 0).unwrap_or(Type::I8))).collect();
        if !flags.is_empty() {
            work.push((shape.header, [shape.pre, shape.latch], flags));
        }
    }
    let mut changed = false;
    for (header, edges, flags) in work {
        let mut trial = f.clone();
        for (k, ty) in flags {
            carry(&mut trial, header, edges, k, ty);
        }
        if Costs::new(&trial, Known::default().nest(&trial), m).cycles(cpu, header).is_some() {
            *f = trial;
            changed = true;
        }
    }
    if changed {
        known.insts();
    }
    changed
}

fn width(f: &Function, v: Value, depth: u32) -> Option<Type> {
    if depth > MAX_DEPTH {
        return None;
    }
    match f.def_inst(v)? {
        Inst::Cmp(_, a, _) | Inst::Fcmp(_, a, _) => match f.ty(a).scalar_bytes() {
            k @ (1 | 2 | 4 | 8) if !f.ty(a).is_vector() => Some(Type::int_of_bytes(k)),
            _ => None,
        },
        Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor, a, b) => width(f, a, depth + 1).or_else(|| width(f, b, depth + 1)),
        Inst::Un(UnOp::Not, a) => width(f, a, depth + 1),
        Inst::Select(c, ..) => width(f, c, depth + 1),
        _ => None,
    }
}

fn collects(f: &Function, old: Value, v: Value, depth: u32) -> bool {
    v == old || depth < MAX_DEPTH && matches!(f.def_inst(v), Some(Inst::Bin(BinOp::And | BinOp::Or, a, b)) if collects(f, old, a, depth + 1) != collects(f, old, b, depth + 1))
}

fn widened(e: &mut Emit, ty: Type, old: Value, v: Value) -> Value {
    if v == old {
        return v;
    }
    match e.f.def_inst(v) {
        Some(Inst::Bin(o @ (BinOp::And | BinOp::Or), a, b)) if collects(e.f, old, v, 0) => {
            let (a, b) = (widened(e, ty, old, a), widened(e, ty, old, b));
            e.bin(o, a, b)
        }
        _ => e.cast(CastOp::Sext, ty, v),
    }
}

fn leaves_wide(f: &mut Function, latch: Block, flag: Value, wide: Value) {
    let ty = f.ty(wide);
    let mut exits = vec![];
    f.successors(latch, |t| exits.push(t.block));
    for exit in exits {
        let args = edge_args(f, latch, exit).to_vec();
        let count = f.blocks.ids().map(|b| { let mut n = 0; f.successors(b, |t| n += (t.block == exit) as u32); n }).sum::<u32>();
        if count != 1 || !args.contains(&flag) {
            continue;
        }
        let span = f.blocks[latch].term_span;
        for j in (0..args.len()).filter(|j| args[*j] == flag) {
            let p = f.blocks[exit].params[j];
            f.values[p].ty = ty;
            let zero = insert_before(f, exit, 0, Inst::Iconst(ty, 0), span);
            let test = insert_before(f, exit, 1, Inst::Cmp(Cc::Slt, p, zero), span);
            replace_uses(f, p, test, f.blocks[exit].insts[1]);
        }
        for_targets(f, latch, |t, vals| {
            if t.block == exit {
                let args = vals[t.args].iter().map(|a| if *a == flag { wide } else { *a }).collect::<Vec<_>>();
                t.args = vals.extend(args);
            }
        });
    }
}

fn replace_uses(f: &mut Function, old: Value, new: Value, except: InstId) {
    let blocks: Vec<Block> = f.blocks.ids().collect();
    for b in blocks {
        for i in f.blocks[b].insts.clone() {
            let joins = matches!(f.insts[i].op, Inst::Bin(BinOp::And | BinOp::Or, ..)) && f.ty(f.insts[i].first) == f.ty(old);
            if i != except && !joins {
                f.map_operands(i, |v| if v == old { new } else { v });
            }
        }
        f.map_term_operands(b, |v| if v == old { new } else { v });
    }
}

fn carry(f: &mut Function, header: Block, edges: [Block; 2], k: usize, ty: Type) {
    let span = f.blocks[edges[1]].term_span;
    let old = f.blocks[header].params[k];
    f.values[old].ty = ty;
    for from in edges {
        let flag = edge_args(f, from, header)[k];
        let mut e = Emit::new(f, span);
        let wide = if from == edges[1] { widened(&mut e, ty, old, flag) } else { e.cast(CastOp::Sext, ty, flag) };
        e.append_to(from);
        if from == edges[1] && collects(f, old, flag, 0) {
            leaves_wide(f, from, flag, wide);
        }
        for_targets(f, from, |t, vals| {
            if t.block == header {
                let mut args = vals[t.args].to_vec();
                args[k] = wide;
                t.args = vals.extend(args);
            }
        });
    }
    let zero = append(f, edges[0], Inst::Iconst(ty, 0), span);
    let flag = insert_before(f, header, 0, Inst::Cmp(Cc::Slt, old, zero), span);
    let test = f.blocks[header].insts[0];
    replace_uses(f, old, flag, test);
    drop_unused(f);
}

fn drop_unused(f: &mut Function) {
    let blocks: Vec<Block> = f.blocks.ids().collect();
    loop {
        let mut used = BitSet::new(f.values.len());
        for b in &blocks {
            for i in &f.blocks[*b].insts {
                f.operands(&f.insts[*i].op, |v| { used.insert(v.0 as usize); });
            }
            f.term_operands(&f.blocks[*b].term, |v| { used.insert(v.0 as usize); });
        }
        let mut dropped = false;
        for b in &blocks {
            let Function { blocks, insts, .. } = &mut *f;
            let list = &mut blocks[*b].insts;
            let n = list.len();
            list.retain(|i| !matches!(insts[*i].op, Inst::Bin(BinOp::And | BinOp::Or, ..) | Inst::Cmp(..)) || used.contains(insts[*i].first.0 as usize));
            dropped |= list.len() != n;
        }
        if !dropped {
            return;
        }
    }
}
