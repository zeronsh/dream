use super::find::{Reduction, Site, args_of, incoming};
use super::split::call;
use crate::loops::edit::*;
use crate::loops::scev::{Nest, edge_args, emit_trip};
use dream_ir::*;

fn chain(f: &Function, n: &Nest, site: &Site, r: &Reduction) -> Option<Vec<Vec<Value>>> {
    let mut last: Vec<Value> = r.at.iter().map(|p| f.blocks[site.shape.header].params[*p]).collect();
    let mut given = vec![];
    for &(b, i, left) in &r.calls {
        let (x, y) = f.vals[args_of(f, i)].split_at(r.op.n);
        let (mine, other) = if left { (x, y) } else { (y, x) };
        if mine != last || !n.cfg.dominates(b, site.shape.latch) || other.iter().any(|v| n.defined_in(site.l, *v)) {
            return None;
        }
        given.push(other.to_vec());
        last = f.insts[i].results().collect();
    }
    let back = edge_args(f, site.shape.latch, site.shape.header);
    r.at.iter().zip(&last).all(|(p, v)| back[*p] == *v).then_some(given)
}

fn used_later(f: &Function, n: &Nest, site: &Site, vs: &[Value]) -> bool {
    let mut used = false;
    for &b in n.cfg.rpo.iter().filter(|b| !n.loops.contains(site.l, **b)) {
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| used |= vs.contains(&v));
        }
        f.term_operands(&f.blocks[b].term, |v| used |= vs.contains(&v));
    }
    let left = |e: &(Block, Vec<Value>)| n.loops.contains(site.l, e.0) && e.1.iter().any(|v| vs.contains(v));
    used || site.shape.exits.iter().any(|x| incoming(f, &n.cfg, x.1).iter().any(left))
}

pub fn raise(f: &mut Function, n: &Nest, site: &Site, r: &Reduction) -> bool {
    let Some(given) = chain(f, n, site, r) else { return false };
    let (h, pre, latch) = (site.shape.header, site.shape.pre, site.shape.latch);
    let mut early: Vec<Value> = r.at.iter().map(|p| f.blocks[h].params[*p]).collect();
    let results = |f: &Function, i: InstId| f.insts[i].results().collect::<Vec<Value>>();
    let (last, before) = r.calls.split_last().unwrap();
    before.iter().for_each(|c| early.extend(results(f, c.1)));
    if used_later(f, n, site, &early) {
        return false;
    }
    let span = f.spans[last.1];
    let entry = edge_args(f, pre, h).to_vec();
    let start: Vec<Value> = r.at.iter().map(|p| entry[*p]).collect();
    let types: Vec<Type> = start.iter().map(|v| f.ty(*v)).collect();
    let made: Vec<Block> = (0..5).map(|_| f.add_block()).collect();
    let [head, odd, joined, square, done] = made[..] else { unreachable!() };
    let mut params = |b: Block| -> Vec<Value> { types.iter().map(|t| f.add_param(b, *t)).collect() };
    let (acc, base) = (params(head), params(head));
    let (whole, result) = (params(joined), params(done));
    let turns = f.add_param(head, Type::I64);

    let mut e = Emit::new(f, span);
    let trip = emit_trip(&mut e, &site.trip);
    let step = given[1..].iter().fold(given[0].clone(), |x, y| call(&mut e, &r.op, &x, y));
    let first: Vec<Value> = start.iter().chain(&step).copied().chain([trip]).collect();
    let into = e.target(head, &first);
    e.append_to(pre);
    f.blocks[pre].term = Term::Jump(into);

    let mut e = Emit::new(f, span);
    let one = e.iconst(Type::I64, 1);
    let bit = e.bin(BinOp::And, turns, one);
    let zero = e.iconst(Type::I64, 0);
    let set = e.cmp(Cc::Ne, bit, zero);
    let (then, els) = (e.target(odd, &[]), e.target(joined, &acc));
    e.append_to(head);
    f.blocks[head].term = Term::Br { cond: set, then, els, hint: Hint::None };

    let mut e = Emit::new(f, span);
    let more = call(&mut e, &r.op, &acc, &base);
    let on = e.target(joined, &more);
    e.append_to(odd);
    f.blocks[odd].term = Term::Jump(on);

    let mut e = Emit::new(f, span);
    let half = e.bini(BinOp::LShr, turns, 1);
    let zero = e.iconst(Type::I64, 0);
    let over = e.cmp(Cc::Eq, half, zero);
    let (then, els) = (e.target(done, &whole), e.target(square, &[]));
    e.append_to(joined);
    f.blocks[joined].term = Term::Br { cond: over, then, els, hint: Hint::None };

    let mut e = Emit::new(f, span);
    let next = call(&mut e, &r.op, &base, &base);
    let again: Vec<Value> = whole.iter().chain(&next).copied().chain([half]).collect();
    let again = e.target(head, &again);
    e.append_to(square);
    f.blocks[square].term = Term::Jump(again);

    let into = f.vals.extend(entry);
    f.blocks[done].term = Term::Jump(Target { block: h, args: into });
    for b in made {
        f.blocks[b].term_span = span;
    }
    let map: Subst = results(f, last.1).into_iter().zip(result).collect();
    for c in &r.calls {
        f.insts[c.1] = InstNode { op: Inst::Nop, first: Value::NONE, count: 0 };
    }
    replace_uses(f, n.cfg.rpo.iter().copied(), &map);
    let dead: Vec<bool> = (0..f.blocks[h].params.len()).map(|p| r.at.contains(&p)).collect();
    remove_params(f, h, &[done, latch], &dead);
    true
}
