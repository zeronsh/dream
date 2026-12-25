use crate::code::{Num, Op, Var};
use crate::op::drop;
use crate::select::{Body, End, Piece};
use dream_base::BitSet;
use dream_ir::Block;
use dream_ir::cfg::{Cfg, Loops};
use std::collections::HashMap;

const NOWHERE: u32 = u32::MAX;
const FULL_LOOKS: usize = 32;

pub struct Locals {
    pub of: Vec<u32>,
    pub types: Vec<Num>,
}

fn successors(end: &End, mut f: impl FnMut(Block)) {
    match end {
        End::Jump(b) => f(*b),
        End::Branch(a, b, _) => {
            f(*a);
            f(*b);
        }
        End::Table(list, other) => {
            list.iter().for_each(|b| f(*b));
            f(*other);
        }
        End::Leave => {}
    }
}

pub fn tidy(ops: &mut Vec<Op>) {
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    for op in ops.drain(..) {
        let mut last = out.len();
        while last > 0 && matches!(out[last - 1], Op::At(_)) {
            last -= 1;
        }
        let before = last.checked_sub(1).map(|k| out[k]);
        match (before, op) {
            (Some(Op::Set(a)), Op::Get(b)) if a == b => out[last - 1] = Op::Tee(a),
            (Some(Op::Get(_) | Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) | Op::Global(..)), Op::Plain(d)) if d == drop => _ = out.remove(last - 1),
            (Some(Op::Tee(a)), Op::Plain(d)) if d == drop => out[last - 1] = Op::Set(a),
            _ => out.push(op),
        }
    }
    *ops = out;
}

#[derive(Clone, Default)]
struct Range {
    parts: Vec<(u32, u32)>,
}
impl Range {
    fn meets(&self, o: &Range) -> bool {
        let (a, b) = if self.parts.len() <= o.parts.len() { (&self.parts, &o.parts) } else { (&o.parts, &self.parts) };
        if a.is_empty() || a[0].0 >= b[b.len() - 1].1 || b[0].0 >= a[a.len() - 1].1 {
            return false;
        }
        if a.len() * 8 < b.len() {
            return a.iter().any(|(from, to)| {
                let k = b.partition_point(|p| p.1 <= *from);
                b.get(k).is_some_and(|p| p.0 < *to)
            });
        }
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            if a[i].1 <= b[j].0 {
                i += 1;
            } else if b[j].1 <= a[i].0 {
                j += 1;
            } else {
                return true;
            }
        }
        false
    }
    fn join(&mut self, o: &Range) {
        if self.parts.last().is_none_or(|l| o.parts.first().is_none_or(|f| l.1 <= f.0)) {
            self.parts.extend_from_slice(&o.parts);
            return;
        }
        self.parts.extend_from_slice(&o.parts);
        self.parts.sort_unstable();
    }
}

fn root(up: &mut [u32], mut v: u32) -> u32 {
    while up[v as usize] != v {
        up[v as usize] = up[up[v as usize] as usize];
        v = up[v as usize];
    }
    v
}

const BITS_OF_LIKE_USE: u32 = 3;

pub fn assign(body: &mut Body, cfg: &Cfg, loops: &Loops) -> Locals {
    let count = body.vars.len();
    for piece in body.pieces.iter_mut().flatten() {
        tidy(&mut piece.ops);
    }
    let sides = movable_sides(body, cfg);
    let mut first = None;
    if !sides.is_empty() {
        let (mut up, ..) = merge(body, cfg, loops);
        let up: Vec<u32> = (0..count as u32).map(|v| root(&mut up, v)).collect();
        for piece in body.pieces.iter_mut().flatten() {
            rename(&mut piece.ops, &up);
            tidy(&mut piece.ops);
        }
        lift_moves(body, cfg, movable_sides(body, cfg));
        first = Some(up);
    }
    let (mut up, mut ranges, uses) = merge(body, cfg, loops);
    let mut taken: Vec<(Num, Range, u64)> = vec![];
    let mut place = vec![u32::MAX; count];
    for v in 0..body.params {
        place[v] = v as u32;
        taken.push((body.vars[v], std::mem::take(&mut ranges[v]), u64::MAX));
    }
    let mut classes: Vec<u32> = (body.params as u32..count as u32).filter(|v| up[*v as usize] == *v && !ranges[*v as usize].parts.is_empty()).collect();
    classes.sort_by_key(|v| ranges[*v as usize].parts[0].0);
    let mut of_type: HashMap<Num, Vec<u32>> = HashMap::new();
    for (k, t) in taken.iter().enumerate() {
        of_type.entry(t.0).or_default().push(k as u32);
    }
    for v in classes {
        let range = std::mem::take(&mut ranges[v as usize]);
        let list = of_type.entry(body.vars[v as usize]).or_default();
        let start = range.parts[0].0;
        let mut looks = 0;
        let found = list.iter().copied().find(|k| {
            let other = &taken[*k as usize].1;
            if other.parts.last().is_none_or(|l| l.1 <= start) {
                return true;
            }
            looks += 1;
            looks <= FULL_LOOKS && !other.meets(&range)
        });
        let k = found.unwrap_or_else(|| {
            taken.push((body.vars[v as usize], Range::default(), 0));
            list.push(taken.len() as u32 - 1);
            taken.len() as u32 - 1
        });
        let t = &mut taken[k as usize];
        t.1.join(&range);
        t.2 = t.2.saturating_add(uses[v as usize]);
        place[v as usize] = k;
    }
    let mut order: Vec<u32> = (body.params as u32..taken.len() as u32).collect();
    let mut total: HashMap<Num, u64> = HashMap::new();
    for t in &taken[body.params..] {
        *total.entry(t.0).or_default() += t.2;
    }
    order.sort_by_key(|k| {
        let t = &taken[*k as usize];
        (std::cmp::Reverse(total[&t.0]), t.0, std::cmp::Reverse(t.2.checked_ilog2().unwrap_or(0) / BITS_OF_LIKE_USE), *k)
    });
    let mut index: Vec<u32> = (0..taken.len() as u32).collect();
    for (at, k) in order.iter().enumerate() {
        index[*k as usize] = (body.params + at) as u32;
    }
    let types = order.iter().map(|k| taken[*k as usize].0).collect();
    let of = (0..count as u32)
        .map(|v| first.as_ref().map_or(v, |f| f[v as usize]))
        .map(|v| index.get(place[root(&mut up, v) as usize] as usize).copied().unwrap_or(0))
        .collect();
    Locals { of, types }
}

fn rename(ops: &mut Vec<Op>, to: &[u32]) {
    let mut out: Vec<Op> = Vec::with_capacity(ops.len());
    for mut op in ops.drain(..) {
        if let Op::Get(v) | Op::Set(v) | Op::Tee(v) = &mut op {
            v.0 = to[v.0 as usize];
        }
        match (out.last(), op) {
            (Some(Op::Get(a)), Op::Set(b)) if *a == b => _ = out.pop(),
            (Some(Op::Get(a) | Op::Tee(a)), Op::Tee(b)) if *a == b => {}
            _ => out.push(op),
        }
    }
    *ops = out;
}

fn merge(body: &mut Body, cfg: &Cfg, loops: &Loops) -> (Vec<u32>, Vec<Range>, Vec<u64>) {
    let count = body.vars.len();
    let mut ranges = ranges(body, cfg, count);
    let mut wishes: Vec<(u32, Var, Var)> = vec![];
    let mut uses = vec![0u64; count];
    for &b in &cfg.rpo {
        let Some(piece) = &body.pieces[b] else { continue };
        let depth = loops.depth(b).min(8);
        let mut stack: Vec<Option<Var>> = vec![];
        for op in &piece.ops {
            if let Op::Get(v) | Op::Set(v) | Op::Tee(v) = op {
                uses[v.0 as usize] += 1;
            }
            match op {
                Op::Get(v) => stack.push(Some(*v)),
                Op::Set(v) | Op::Tee(v) => {
                    if let Some(from) = stack.pop().flatten()
                        && from != *v
                    {
                        wishes.push((depth, from, *v));
                    }
                    if matches!(op, Op::Tee(_)) {
                        stack.push(Some(*v));
                    }
                }
                Op::At(_) => {}
                _ => stack.clear(),
            }
        }
    }
    wishes.sort_by_key(|w| std::cmp::Reverse(w.0));
    let mut up: Vec<u32> = (0..count as u32).collect();
    for (_, a, b) in wishes {
        let (mut a, mut b) = (root(&mut up, a.0), root(&mut up, b.0));
        if a == b || body.vars[a as usize] != body.vars[b as usize] {
            continue;
        }
        if (b as usize) < body.params {
            std::mem::swap(&mut a, &mut b);
        }
        if (b as usize) < body.params || ranges[a as usize].meets(&ranges[b as usize]) {
            continue;
        }
        up[b as usize] = a;
        let gone = std::mem::take(&mut ranges[b as usize]);
        ranges[a as usize].join(&gone);
        uses[a as usize] += uses[b as usize];
    }
    (up, ranges, uses)
}

struct Live {
    far: Vec<u32>,
    number: Vec<u32>,
    before: Vec<BitSet>,
    after: Vec<BitSet>,
}

fn live(body: &Body, cfg: &Cfg, count: usize) -> Live {
    const SEVERAL: u32 = u32::MAX - 1;
    let blocks = body.pieces.len();
    let mut home = vec![NOWHERE; count];
    for v in &mut home[..body.params] {
        *v = 0;
    }
    for &b in &cfg.rpo {
        for op in body.pieces[b].iter().flat_map(|p| &p.ops) {
            if let Op::Get(v) | Op::Set(v) | Op::Tee(v) = op {
                let h = &mut home[v.0 as usize];
                *h = if *h == NOWHERE || *h == b.0 { b.0 } else { SEVERAL };
            }
        }
    }
    let mut number = vec![NOWHERE; count];
    let mut far = vec![];
    for v in 0..count {
        if home[v] == SEVERAL {
            number[v] = far.len() as u32;
            far.push(v as u32);
        }
    }
    let n = far.len();
    let mut uses: Vec<BitSet> = vec![BitSet::default(); blocks];
    let mut defs: Vec<BitSet> = vec![BitSet::default(); blocks];
    for &b in &cfg.rpo {
        let (mut u, mut d) = (BitSet::new(n), BitSet::new(n));
        for op in body.pieces[b].iter().flat_map(|p| &p.ops) {
            if let Op::Get(v) | Op::Set(v) | Op::Tee(v) = op {
                let k = number[v.0 as usize];
                if k == NOWHERE {
                    continue;
                }
                if matches!(op, Op::Get(_)) {
                    if !d.contains(k as usize) {
                        u.insert(k as usize);
                    }
                } else {
                    d.insert(k as usize);
                }
            }
        }
        uses[b.0 as usize] = u;
        defs[b.0 as usize] = d;
    }
    let mut live_in = uses;
    let mut live_out: Vec<BitSet> = vec![BitSet::default(); blocks];
    for &b in &cfg.rpo {
        live_out[b.0 as usize] = BitSet::new(n);
    }
    let mut changed = n > 0;
    while changed {
        changed = false;
        for &b in cfg.rpo.iter().rev() {
            let mut out = std::mem::take(&mut live_out[b.0 as usize]);
            let mut grew = false;
            if let Some(p) = &body.pieces[b] {
                successors(&p.end, |s| grew |= out.union_with(&live_in[s.0 as usize]));
            }
            if grew {
                let mut through = out.clone();
                through.subtract(&defs[b.0 as usize]);
                changed |= live_in[b.0 as usize].union_with(&through);
            }
            live_out[b.0 as usize] = out;
        }
    }
    Live { far, number, before: live_in, after: live_out }
}

const MOVES_AHEAD: usize = 4;

fn movable_sides(body: &Body, cfg: &Cfg) -> Vec<(Block, Block, Block)> {
    let is_move = |op: &Op| matches!(op, Op::Get(_) | Op::Set(_) | Op::I32(_) | Op::I64(_) | Op::F32(_) | Op::F64(_) | Op::V128(_) | Op::Global(..) | Op::Func(_) | Op::ThreadBlock | Op::At(_));
    let sets = |ops: &[Op]| ops.iter().filter(|op| matches!(op, Op::Set(_))).count();
    let mut found: Vec<(Block, Block, Block)> = vec![];
    for &b in &cfg.rpo {
        let Some(Piece { end: End::Branch(yes, no, _), .. }) = &body.pieces[b] else { continue };
        for (side, other) in [(*yes, *no), (*no, *yes)] {
            if side != other
                && cfg.preds[side].len() == 1
                && let Some(Piece { ops, end: End::Jump(to) }) = &body.pieces[side]
                && cfg.preds[*to].len() > 1
                && (1..=MOVES_AHEAD).contains(&sets(ops))
                && ops.iter().all(is_move)
            {
                found.push((b, side, other));
            }
        }
    }
    found
}

fn lift_moves(body: &mut Body, cfg: &Cfg, mut found: Vec<(Block, Block, Block)>) {
    if found.is_empty() {
        return;
    }
    let live = live(body, cfg, body.vars.len());
    let mut done = BitSet::new(body.pieces.len());
    found.sort_by_key(|(b, side, _)| matches!(body.pieces[*side], Some(Piece { end: End::Jump(to), .. }) if cfg.order[to] > cfg.order[*b]));
    for (b, side, other) in found {
        let needed = |op: &Op| matches!(op, Op::Set(v) if live.number[v.0 as usize] != NOWHERE && live.before[other.0 as usize].contains(live.number[v.0 as usize] as usize));
        if done.contains(b.0 as usize) || body.pieces[side].as_ref().unwrap().ops.iter().any(needed) {
            continue;
        }
        done.insert(b.0 as usize);
        let moves = std::mem::take(&mut body.pieces[side].as_mut().unwrap().ops);
        body.pieces[b].as_mut().unwrap().ops.extend(moves);
    }
}

fn ranges(body: &mut Body, cfg: &Cfg, count: usize) -> Vec<Range> {
    let Live { far, before: live_in, after: live_out, .. } = live(body, cfg, count);
    let mut ranges: Vec<Range> = vec![Range::default(); count];
    let mut end = vec![0u32; count];
    let mut at = 2u32;
    for &b in &cfg.rpo {
        let Some(piece) = &mut body.pieces[b] else { continue };
        let from = at;
        let to = from + 2 * piece.ops.len() as u32 + 2;
        at = to;
        for k in live_out[b.0 as usize].iter() {
            end[far[k] as usize] = to;
        }
        let mut touched: Vec<u32> = vec![];
        for (k, op) in piece.ops.iter_mut().enumerate().rev() {
            let p = from + 2 * k as u32;
            match *op {
                Op::Get(v) => {
                    if end[v.0 as usize] == 0 {
                        end[v.0 as usize] = p + 1;
                    }
                }
                Op::Set(v) | Op::Tee(v) => {
                    let e = std::mem::take(&mut end[v.0 as usize]);
                    if e == 0 {
                        *op = if matches!(op, Op::Set(_)) { Op::Plain(drop) } else { Op::Plain(crate::op::nop) };
                        continue;
                    }
                    ranges[v.0 as usize].parts.push((p + 1, e));
                    touched.push(v.0);
                }
                _ => {}
            }
        }
        for k in live_in[b.0 as usize].iter() {
            let v = far[k];
            let e = std::mem::take(&mut end[v as usize]);
            if e != 0 {
                ranges[v as usize].parts.push((from, e));
                touched.push(v);
            }
        }
        if b == dream_ir::Function::ENTRY {
            for v in 0..body.params {
                let e = std::mem::take(&mut end[v]);
                if e != 0 {
                    ranges[v].parts.push((0, e));
                    touched.push(v as u32);
                }
            }
        }
        for v in touched {
            close(&mut ranges[v as usize].parts, if b == dream_ir::Function::ENTRY { 0 } else { from });
        }
    }
    ranges
}

fn close(parts: &mut Vec<(u32, u32)>, from: u32) {
    let k = parts.iter().rposition(|p| p.0 < from).map_or(0, |k| k + 1);
    parts[k..].sort_unstable();
    if k > 0 && k < parts.len() && parts[k - 1].1 == parts[k].0 {
        parts[k - 1].1 = parts[k].1;
        parts.remove(k);
    }
}
