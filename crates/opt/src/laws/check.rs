use super::find::Site;
use crate::clone::Cloner;
use crate::loops::edit::*;
use crate::loops::scev::edge_args;
use crate::loops::unroll::forget_local;
use dream_ir::*;

pub fn agree(e: &mut Emit, a: &[Value], b: &[Value]) {
    let mut all: Option<Value> = None;
    for (x, y) in a.iter().zip(b) {
        let ty = e.f.ty(*x);
        let bits = |e: &mut Emit, v: Value| if ty.is_float() { e.ins(Inst::Cast(CastOp::Bitcast, Type::int_of_bytes(ty.bytes()), v)) } else { v };
        let (x, y) = (bits(e, *x), bits(e, *y));
        let same = e.cmp(Cc::Eq, x, y);
        all = Some(all.map_or(same, |a| e.and(a, same)));
    }
    let i = e.f.make_inst(Inst::Check(all.expect("a value has parts"), TrapCode::Unreachable), &[], e.span);
    e.out.push(i);
}

pub fn witness(f: &mut Function, site: &Site) -> Block {
    let (h, pre, latch) = (site.shape.header, site.shape.pre, site.shape.latch);
    let span = f.blocks[latch].term_span;
    let exit = site.shape.exits[0].1;
    let entry = edge_args(f, pre, h).to_vec();
    let mut c = Cloner::default();
    c.region(f, &site.blocks);
    let blocks: Vec<Block> = site.blocks.iter().map(|b| c.block(*b)).collect();
    forget_local(f, &blocks, site.depth);
    let (ch, cl) = (c.block(h), c.block(latch));
    let parts: Vec<usize> = site.reds.iter().flat_map(|r| r.at.iter().copied()).collect();
    let results = |f: &Function, latch: Block, h: Block| -> Vec<Value> {
        let next = edge_args(f, latch, h);
        parts.iter().map(|p| next[*p]).collect()
    };
    let land = |f: &mut Function, latch: Block, vs: &[Value]| {
        let b = f.add_block();
        let params: Vec<Value> = vs.iter().map(|v| f.ty(*v)).collect::<Vec<_>>().into_iter().map(|t| f.add_param(b, t)).collect();
        let args = f.vals.extend(vs.iter().copied());
        for_targets(f, latch, |t, _| {
            if t.block == exit {
                *t = Target { block: b, args };
            }
        });
        f.blocks[b].term_span = span;
        (b, params)
    };
    let expected = results(f, cl, ch);
    let (go, expected) = land(f, cl, &expected);
    let out = edge_args(f, latch, exit).to_vec();
    let mut all = out.clone();
    all.extend(results(f, latch, h));
    let (compare, got) = land(f, latch, &all);
    retarget(f, pre, h, ch);
    let into = f.vals.extend(entry);
    f.blocks[go].term = Term::Jump(Target { block: h, args: into });
    let (outs, got) = got.split_at(out.len());
    let mut e = Emit::new(f, span);
    agree(&mut e, got, &expected);
    let on = e.target(exit, outs);
    e.append_to(compare);
    f.blocks[compare].term = Term::Jump(on);
    ch
}
