use super::weave;
use crate::loops::edit::*;
use crate::loops::scev::*;
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::cfg::LoopId;
use dream_ir::*;

pub struct Rows {
    pub all: Value,
    pub loads: Vec<Value>,
}
impl Rows {
    pub fn maker(&self, f: &Function) -> InstId {
        let Def::Inst(i, _) = f.values[self.all].def else { unreachable!() };
        i
    }
    pub fn chain(&self, f: &Function) -> FxHashSet<InstId> {
        let mut out = FxHashSet::default();
        let mut open = vec![self.all];
        while let Some(v) = open.pop() {
            let Def::Inst(i, _) = f.values[v].def else { continue };
            if out.insert(i) {
                match f.insts[i].op {
                    Inst::Splat(_, x) => open.push(x),
                    Inst::Insert(a, x, _) => open.extend([a, x]),
                    Inst::Shuffle(a, b, _) => open.extend([a, b]),
                    _ => {}
                }
            }
        }
        out
    }
}

struct Tiling {
    shape: LoopShape,
    trip: Trip,
    rows: Vec<Rows>,
    side: usize,
}

pub fn run(f: &mut Function, n: &Nest, mut rows: Vec<Rows>) -> Vec<Block> {
    let mut found = vec![];
    {
        let mut s = Scev::new(f, n);
        for l in n.loops.loops.ids() {
            let Some(t) = plan(&mut s, l, &mut rows) else { continue };
            found.push(t);
        }
    }
    found.iter().map(|t| build(f, t)).collect()
}

fn plan(s: &mut Scev, l: LoopId, rows: &mut Vec<Rows>) -> Option<Tiling> {
    let (f, n) = (s.f, s.n);
    let shape = n.shape[l].clone()?;
    let h = shape.header;
    let mine = |r: &Rows| n.home[r.all] == h;
    let side = rows.iter().find(|r| mine(r))?.loads.len();
    let [(from, _)] = shape.exits[..] else { return None };
    if !shape.innermost || shape.latch != h || from != h || n.loops.loops[l].blocks.len() != 1 {
        return None;
    }
    let exit = |b: Block| b != h;
    let leaks = f.blocks.ids().filter(|b| exit(*b) && n.cfg.reachable(*b)).any(|b| {
        let mut used = false;
        for i in &f.blocks[b].insts {
            f.operands(&f.insts[*i].op, |v| used |= n.home[v] == h);
        }
        f.term_operands(&f.blocks[b].term, |v| used |= n.home[v] == h);
        used
    });
    if leaks {
        return None;
    }
    s.focus(l);
    let trip = s.exit_trip(l, h)?;
    if trip.known.is_some_and(|k| k < side as u64) {
        return None;
    }
    let (own, others) = std::mem::take(rows).into_iter().partition(|r| mine(r) && r.loads.len() == side);
    *rows = others;
    Some(Tiling { shape, trip, rows: own, side })
}

fn build(f: &mut Function, t: &Tiling) -> Block {
    let (h, side) = (t.shape.header, t.side);
    let span = f.blocks[h].term_span;
    let entry = edge_args(f, t.shape.pre, h).to_vec();
    let exit = t.shape.exits[0].1;
    let (next, left) = (edge_args(f, h, h).to_vec(), edge_args(f, h, exit).to_vec());
    let params = f.blocks[h].params.clone();
    let tys: Vec<Type> = params.iter().map(|p| f.ty(*p)).collect();
    let left_tys: Vec<Type> = left.iter().map(|p| f.ty(*p)).collect();
    let body = f.blocks[h].insts.clone();
    let (tile, middle, rest) = (f.add_block(), f.add_block(), f.add_block());
    let mut map: Subst = Subst::default();
    for (p, ty) in params.iter().zip(&tys) {
        let q = f.add_param(tile, *ty);
        map.insert(*p, q);
    }
    let count = f.add_param(tile, Type::I64);
    let skipped: FxHashSet<InstId> = t.rows.iter().flat_map(|r| r.chain(f)).collect();
    let mut columns: FxHashMap<Value, Vec<Value>> = FxHashMap::default();
    for j in 0..side {
        for &i in &body {
            let v = f.insts[i].first;
            if skipped.contains(&i) {
                let Some(r) = t.rows.iter().find(|r| r.all == v) else { continue };
                if j == 0 {
                    let mut e = Emit::new(f, span);
                    let whole: Vec<Value> = r
                        .loads
                        .iter()
                        .map(|x| {
                            let Some(Inst::Load(ty, p, off, m)) = e.f.def_inst(*x) else { unreachable!() };
                            e.ins(Inst::Load(ty.vec(side as u32), get(&map, p), off, m))
                        })
                        .collect();
                    let turned = weave::transpose(&mut e, &whole).expect("rows of a size that has a network");
                    e.append_to(tile);
                    columns.insert(v, turned);
                }
                map.insert(v, columns[&v][j]);
                continue;
            }
            let mut op = f.insts[i].op;
            visit_direct(&mut op, |x| *x = get(&map, *x));
            let ty = v.is_some().then(|| f.ty(v));
            let c = f.make_inst(op, ty.as_slice(), f.spans[i]);
            f.blocks[tile].insts.push(c);
            if v.is_some() {
                map.insert(v, f.insts[c].first);
            }
        }
        let after: Vec<Value> = next.iter().map(|v| get(&map, *v)).collect();
        if j + 1 < side {
            params.iter().zip(after).for_each(|(p, v)| _ = map.insert(*p, v));
        } else {
            let gone: Vec<Value> = left.iter().map(|v| get(&map, *v)).collect();
            let mut e = Emit::new(f, span);
            let trip = emit_trip(&mut e, &t.trip);
            let whole = e.bini(BinOp::And, trip, -(side as i64));
            let few = e.iconst(Type::I64, side as i64);
            let enough = e.cmp(Cc::Uge, trip, few);
            let zero = e.iconst(Type::I64, 0);
            let mut first = entry.clone();
            first.push(zero);
            let (go, skip) = (e.target(tile, &first), e.target(rest, &entry));
            e.append_to(t.shape.pre);
            f.blocks[t.shape.pre].term = match f.as_iconst(enough) {
                Some(1) => Term::Jump(go),
                _ => Term::Br { cond: enough, then: go, els: skip, hint: Hint::None },
            };
            let mut e = Emit::new(f, span);
            let done = e.bini(BinOp::Add, count, side as i64);
            let more = e.cmp(Cc::Ne, done, whole);
            let mut again = after.clone();
            again.push(done);
            let out: Vec<Value> = after.iter().chain(&gone).copied().collect();
            let (then, els) = (e.target(tile, &again), e.target(middle, &out));
            e.append_to(tile);
            f.blocks[tile].term = Term::Br { cond: more, then, els, hint: Hint::None };
            let resumed: Vec<Value> = tys.iter().map(|ty| f.add_param(middle, *ty)).collect();
            let passed: Vec<Value> = left_tys.iter().map(|ty| f.add_param(middle, *ty)).collect();
            let start: Vec<Value> = tys.iter().map(|ty| f.add_param(rest, *ty)).collect();
            let mut e = Emit::new(f, span);
            let all = e.cmp(Cc::Eq, whole, trip);
            let (then, els) = (e.target(exit, &passed), e.target(rest, &resumed));
            let into = e.target(h, &start);
            e.append_to(middle);
            f.blocks[middle].term = Term::Br { cond: all, then, els, hint: Hint::None };
            f.blocks[rest].term = Term::Jump(into);
        }
    }
    for b in [tile, middle, rest] {
        f.blocks[b].term_span = span;
    }
    tile
}
