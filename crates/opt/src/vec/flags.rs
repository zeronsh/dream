use super::Costs;
use crate::loops::edit::*;
use crate::loops::known::Known;
use crate::loops::scev::edge_args;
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

fn carry(f: &mut Function, header: Block, edges: [Block; 2], k: usize, ty: Type) {
    let span = f.blocks[edges[1]].term_span;
    let old = f.blocks[header].params[k];
    for from in edges {
        let flag = edge_args(f, from, header)[k];
        let mut e = Emit::new(f, span);
        let wide = e.cast(CastOp::Sext, ty, flag);
        e.append_to(from);
        for_targets(f, from, |t, vals| {
            if t.block == header {
                let mut args = vals[t.args].to_vec();
                args[k] = wide;
                t.args = vals.extend(args);
            }
        });
    }
    f.values[old].ty = ty;
    let zero = append(f, edges[0], Inst::Iconst(ty, 0), span);
    let flag = insert_before(f, header, 0, Inst::Cmp(Cc::Slt, old, zero), span);
    let test = f.blocks[header].insts[0];
    let blocks: Vec<Block> = f.blocks.ids().collect();
    for b in blocks {
        for i in f.blocks[b].insts.clone() {
            if i != test {
                f.map_operands(i, |v| if v == old { flag } else { v });
            }
        }
        f.map_term_operands(b, |v| if v == old { flag } else { v });
    }
}
