use crate::finish::{NOWHERE, Room, last};
use dream_base::{List, SourceMap, Span};
use dream_ir::*;

const MOST_WORK: usize = 3;
const MOST_VALUES: usize = 2;
const LONGEST: u32 = 400;
const MOST_MOVED: usize = 8;

struct Side {
    join: Block,
    args: List<Value>,
    through: Option<Block>,
}

pub struct Choices<'a> {
    pub sources: &'a SourceMap,
}
impl Choices<'_> {
    fn on_one_line(&self, f: &Function, p: Block, sides: &[Side; 2]) -> bool {
        let (mut lo, mut hi) = (u32::MAX, 0);
        let mut include = |s: Span| {
            let s = self.sources.settled_span(s);
            if !s.is_none() {
                (lo, hi) = (lo.min(s.lo), hi.max(s.hi));
            }
        };
        include(f.blocks[p].term_span);
        for b in sides.iter().filter_map(|s| s.through) {
            include(f.blocks[b].term_span);
            f.blocks[b].insts.iter().for_each(|i| include(f.spans[*i]));
        }
        if lo >= hi {
            return true;
        }
        let Some(file) = self.sources.file_at(lo).map(|f| self.sources.file(f)) else { return false };
        let is_one_function = |text: &[u8]| text.split(|c| !c.is_ascii_alphanumeric() && *c != b'_').all(|word| word != b"fn");
        let part = || file.text.as_bytes().get((lo - file.base) as usize..(hi - file.base) as usize);
        file.module.starts_with("std.") || hi - lo <= LONGEST && part().is_some_and(|t| !t.contains(&b'\n') && is_one_function(t))
    }

    pub fn make(&self, room: &mut Room, f: &mut Function) -> bool {
        let mut made = false;
        for k in (0..room.order.len()).rev() {
            let p = room.order[k];
            while self.choose(room, f, p) {
                made = true;
            }
        }
        if made {
            gather(room, f);
            for v in 0..room.real.len() as u32 {
                last(&mut room.real, Value(v));
            }
        }
        made
    }

    fn choose(&self, room: &mut Room, f: &mut Function, p: Block) -> bool {
        let Term::Br { cond, then, els, hint: Hint::None } = f.blocks[p].term else { return false };
        let sides = [then, els].map(|t| side(room, f, t));
        let join = sides[0].join;
        if join != sides[1].join || join == p {
            return false;
        }
        let work: usize = sides.iter().filter_map(|s| s.through).map(|b| f.blocks[b].insts.iter().filter(|i| !is_constant(&f.insts[**i].op)).count()).sum();
        let args = |s: &Side, k: usize| room.settled(f.vals[s.args][k]);
        let n = sides[0].args.len();
        let differ: Vec<usize> = (0..n).filter(|k| args(&sides[0], *k) != args(&sides[1], *k)).collect();
        let fits = |k: &usize| args(&sides[0], *k).is_some() && args(&sides[1], *k).is_some() && f.ty(args(&sides[0], *k)).is_gpr();
        if work > MOST_WORK || differ.len() > MOST_VALUES || !differ.iter().all(fits) || !self.on_one_line(f, p, &sides) {
            return false;
        }

        let span = f.blocks[p].term_span;
        let at = room.end(p);
        for s in &sides {
            if let Some(b) = s.through {
                let insts = std::mem::take(&mut f.blocks[b].insts);
                f.blocks[at].insts.extend(insts);
            }
        }
        let cond = room.settled(cond);
        let mut chosen: Vec<Value> = (0..n).map(|k| room.settled(f.vals[sides[0].args][k])).collect();
        for k in differ {
            let other = room.settled(f.vals[sides[1].args][k]);
            chosen[k] = select(f, at, cond, chosen[k], other, span);
        }
        let from = sides.map(|s| s.through.unwrap_or(p));
        let only_here = join != Function::ENTRY && {
            let mut edge = room.spots[join.0 as usize].edges;
            let mut only = true;
            while only && edge != NOWHERE {
                let e = room.edges[edge as usize];
                only = from.contains(&room.owner(e.from));
                edge = e.next;
            }
            only
        };
        from.iter().filter(|b| **b != p).for_each(|b| room.spots[b.0 as usize].becomes = p);
        if !only_here {
            let args = f.vals.extend(chosen);
            f.blocks[p].term = Term::Jump(Target { block: join, args });
            return true;
        }
        room.map_all(f.values.len());
        for (q, v) in f.blocks[join].params.iter().zip(chosen) {
            room.real[q.0 as usize] = v;
        }
        room.spots[join.0 as usize].becomes = p;
        let insts = std::mem::take(&mut f.blocks[join].insts);
        let to = if insts.len() > MOST_MOVED { join } else { at };
        for i in insts {
            answer(room, f, to, i);
            f.blocks[to].insts.push(i);
        }
        room.link(p, at, join, to);
        f.blocks[p].term = std::mem::replace(&mut f.blocks[join].term, Term::Unreachable);
        f.blocks[p].term_span = f.blocks[join].term_span;
        true
    }
}

fn gather(room: &Room, f: &mut Function) {
    for k in 0..room.spots.len() {
        let mut next = room.spots[k].next;
        if next.is_none() || room.spots[k].becomes.is_some() {
            continue;
        }
        let mut insts = std::mem::take(&mut f.blocks[Block(k as u32)].insts);
        while next.is_some() {
            insts.append(&mut f.blocks[next].insts);
            next = room.spots[next.0 as usize].next;
        }
        f.blocks[Block(k as u32)].insts = insts;
    }
}

fn side(room: &Room, f: &Function, t: Target) -> Side {
    let b = &f.blocks[t.block];
    match b.term {
        Term::Jump(on) if room.only_edge(t.block).is_some() && b.params.is_empty() && !b.cold && room.end(t.block) == t.block && on.block != t.block && b.insts.iter().all(|i| is_cheap(f, *i)) => Side { join: on.block, args: on.args, through: Some(t.block) },
        _ => Side { join: t.block, args: t.args, through: None },
    }
}

fn is_constant(op: &Inst) -> bool {
    matches!(op, Inst::Iconst(..) | Inst::GlobalAddr(..) | Inst::FuncAddr(_) | Inst::SlotAddr(..))
}
fn is_cheap(f: &Function, i: InstId) -> bool {
    let gpr = |v: Value| f.ty(v).is_gpr();
    match f.insts[i].op {
        Inst::Bin(op, a, _) => gpr(a) && !op.is_div(),
        Inst::Cmp(_, a, _) | Inst::Select(_, a, _) => gpr(a),
        Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc | CastOp::PtrToInt | CastOp::IntToPtr, to, a) => to.is_gpr() && gpr(a),
        Inst::Addr { .. } => true,
        op => is_constant(&op),
    }
}

fn add(f: &mut Function, p: Block, op: Inst, ty: Type, span: Span) -> Value {
    let i = f.make_inst(op, &[ty], span);
    f.blocks[p].insts.push(i);
    f.insts[i].first
}
fn select(f: &mut Function, p: Block, cond: Value, a: Value, b: Value, span: Span) -> Value {
    let ty = f.ty(a);
    if ty == Type::B1 {
        match (f.as_iconst(a), f.as_iconst(b)) {
            (Some(1), Some(0)) => return cond,
            (Some(0), Some(1)) => return negated(f, p, cond, span),
            _ => {}
        }
    }
    add(f, p, Inst::Select(cond, a, b), ty, span)
}
fn negated(f: &mut Function, p: Block, cond: Value, span: Span) -> Value {
    let one = add(f, p, Inst::Iconst(Type::B1, 1), Type::B1, span);
    add(f, p, Inst::Bin(BinOp::Xor, cond, one), Type::B1, span)
}

fn answer(room: &mut Room, f: &mut Function, p: Block, i: InstId) {
    let Inst::Cmp(cc @ (Cc::Eq | Cc::Ne), x, k) = f.insts[i].op else { return };
    let (Some(k), result) = (f.as_iconst(room.settled(k)), f.insts[i].first) else { return };
    let Some((cond, when)) = decided(room, f, room.settled(x), k) else { return };
    let span = f.spans[i];
    room.real[result.0 as usize] = if when == (cc == Cc::Eq) { cond } else { negated(f, p, cond, span) };
    room.map_all(f.values.len());
}
fn decided(room: &Room, f: &Function, x: Value, k: i64) -> Option<(Value, bool)> {
    let Some(Inst::Select(cond, a, b)) = f.def_inst(x) else { return None };
    let (a, b) = (room.settled(a), room.settled(b));
    let is = |v: Value| f.as_iconst(v) == Some(k);
    let never = |v: Value| match f.def_inst(v) {
        Some(Inst::Iconst(_, c)) => c != k,
        Some(Inst::Select(_, a, b)) => [a, b].iter().all(|v| f.as_iconst(room.settled(*v)).is_some_and(|c| c != k)),
        _ => false,
    };
    match () {
        _ if is(a) && never(b) => Some((room.settled(cond), true)),
        _ if never(a) && is(b) => Some((room.settled(cond), false)),
        _ => None,
    }
}
