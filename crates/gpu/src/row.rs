use dream_base::{FxHashMap, FxHashSet, List, Span};
use dream_ir::cfg::Cfg;
use dream_ir::{BinOp, Block, CastOp, Cc, CkOp, Def, Function, Inst, Target, Term, Type, Value};
use dream_opt::clone::Cloner;
use dream_opt::loops::edit::{Emit, push_args};

const MOST_BLOCKS: usize = 96;
const MOST_COPIED: usize = 160;
const MOST_BETWEEN: usize = 16;
const FEWEST_IN_A_ROW: usize = 3;
const FARTHEST: i64 = 1 << 12;
const MOST_ROWS: usize = 64;

struct Link {
    head: Block,
    cond: Value,
    sides: [Target; 2],
    is_kept: bool,
}

struct Row {
    links: Vec<Link>,
    region: Vec<Block>,
    end: Block,
}

#[derive(Clone, Copy, PartialEq)]
struct Index {
    base: Option<Value>,
    is_widened: bool,
    end: Value,
}

struct Below {
    of: Index,
    j: Value,
    at: i64,
    when: bool,
}

struct Rows<'a> {
    f: &'a Function,
    cfg: &'a Cfg,
}

fn may_stand_twice(op: &Inst) -> bool {
    !matches!(op, Inst::Call(..) | Inst::Syscall(_) | Inst::Privileged(..) | Inst::Fence(_) | Inst::SwitchStack { .. })
}

impl Rows<'_> {
    fn fails(&self, t: Target) -> bool {
        self.cfg.preds[t.block].len() == 1 && matches!(self.f.blocks[t.block].term, Term::Trap(_) | Term::Unreachable) && self.is_plain(t.block)
    }
    fn is_plain(&self, b: Block) -> bool {
        self.f.blocks[b].insts.iter().all(|i| may_stand_twice(&self.f.insts[*i].op))
    }
    fn along(&self, mut b: Block, to: &mut Vec<Block>) -> Option<Block> {
        loop {
            if !self.is_plain(b) || to.len() > MOST_BLOCKS {
                return None;
            }
            to.push(b);
            let next = match self.f.blocks[b].term {
                Term::Jump(t) => t.block,
                Term::Br { then, els, .. } if self.fails(then) => {
                    to.push(then.block);
                    els.block
                }
                Term::Br { then, els, .. } if self.fails(els) => {
                    to.push(els.block);
                    then.block
                }
                _ => return Some(b),
            };
            if self.cfg.preds[next].len() != 1 {
                return Some(b);
            }
            b = next;
        }
    }
    fn side(&self, t: Target, to: &mut Vec<Block>) -> Option<Block> {
        if self.cfg.preds[t.block].len() != 1 {
            return Some(t.block);
        }
        let last = self.along(t.block, to)?;
        let mut next = None;
        let mut ways = 0;
        self.f.successors(last, |t| {
            if !self.fails(t) {
                next = Some(t.block);
                ways += 1;
            }
        });
        next.filter(|_| ways == 1)
    }
    fn link(&self, head: Block) -> Option<(Link, Vec<Block>, Block)> {
        let Term::Br { cond, then, els, .. } = self.f.blocks[head].term else { return None };
        let mut region = vec![];
        let end = self.side(then, &mut region)?;
        let is_join = self.side(els, &mut region)? == end && !region.is_empty() && end != head && (self.cfg.preds[end].len() == 2 || !self.cfg.dominates(head, end));
        let is_kept = region.iter().any(|b| self.f.blocks[*b].insts.iter().any(|i| !self.f.insts[*i].op.is_pure()));
        is_join.then_some((Link { head, cond, sides: [then, els], is_kept }, region, end))
    }
    fn row(&self, first: Block, goes_on: impl Fn(&Link, &Link) -> bool) -> Option<Row> {
        let (link, region, end) = self.link(first)?;
        let mut row = Row { links: vec![link], region, end };
        loop {
            let mut between = vec![];
            let next = self.along(row.end, &mut between).filter(|_| self.cfg.preds[row.end].len() == 2 && self.cfg.dominates(first, row.end)).and_then(|head| self.link(head)).filter(|(l, ..)| goes_on(&row.links[0], l));
            let Some((link, region, end)) = next else { return Some(row) };
            row.links.push(link);
            row.region.extend(between);
            row.region.extend(region);
            row.end = end;
            if row.region.len() > MOST_BLOCKS {
                return Some(row);
            }
        }
    }
    fn same(&self, x: Value, y: Value) -> Option<bool> {
        if x == y {
            return Some(true);
        }
        match (self.f.def_inst(x)?, self.f.def_inst(y)?) {
            (Inst::Cmp(a, x0, x1), Inst::Cmp(b, y0, y1)) if (x0, x1) == (y0, y1) && (a == b || a == b.negate()) => Some(a == b),
            (Inst::Cmp(a, x0, x1), Inst::Cmp(b, y0, y1)) if (x0, x1) == (y1, y0) && (a == b.swap() || a == b.swap().negate()) => Some(a == b.swap()),
            (_, Inst::Bin(BinOp::Xor, z, one)) if z == x && self.f.as_iconst(one).is_some_and(|k| k & 1 == 1) => Some(false),
            (Inst::Bin(BinOp::Xor, z, one), _) if z == y && self.f.as_iconst(one).is_some_and(|k| k & 1 == 1) => Some(false),
            _ => None,
        }
    }
    fn below(&self, cond: Value) -> Option<Below> {
        let (j, end, when) = match self.f.def_inst(cond)? {
            Inst::Cmp(Cc::Ult, j, n) | Inst::Cmp(Cc::Ugt, n, j) => (j, n, true),
            Inst::Cmp(Cc::Uge, j, n) | Inst::Cmp(Cc::Ule, n, j) => (j, n, false),
            _ => return None,
        };
        let whole_j = j;
        let known = |v: Value| self.f.as_iconst(v).filter(|k| (-FARTHEST..=FARTHEST).contains(k));
        let whole = self.f.ty(j);
        if ![Type::I32, Type::I64].contains(&whole) {
            return None;
        }
        if let Some(k) = known(j) {
            return (k >= 0).then_some(Below { of: Index { base: None, is_widened: false, end }, j, at: k, when });
        }
        let (j, is_widened) = match self.f.def_inst(j) {
            Some(Inst::Cast(CastOp::Zext, _, x)) if self.f.ty(x) == Type::I32 => (x, true),
            _ => (j, false),
        };
        let has_room = |x: Value, k: i64| matches!(self.f.def_inst(x), Some(Inst::Bin(BinOp::Shl, _, by)) if self.f.as_iconst(by).is_some_and(|by| (0..32).contains(&by) && k >= 0 && k < 1 << by));
        let (base, at) = match self.f.def_inst(j) {
            Some(Inst::Bin(BinOp::Add, x, k) | Inst::Ck(CkOp::UAdd, x, k)) if let Some(k) = known(k) => (x, k),
            Some(Inst::Bin(BinOp::Or, x, k)) if let Some(k) = known(k).filter(|k| has_room(x, *k)) => (x, k),
            _ => (j, 0),
        };
        Some(Below { of: Index { base: Some(base), is_widened, end }, j: whole_j, at, when })
    }
    fn is_ready(&self, v: Value, at: Block) -> bool {
        let home = match self.f.values[v].def {
            Def::Param(b, _) => b,
            Def::Inst(i, _) => {
                let Some(b) = self.cfg.rpo.iter().find(|b| self.f.blocks[**b].insts.contains(&i)) else { return false };
                *b
            }
        };
        self.cfg.dominates(home, at)
    }
}

fn own_values(f: &Function, region: &[Block]) -> FxHashSet<Value> {
    region.iter().flat_map(|b| f.blocks[*b].params.iter().copied().chain(f.blocks[*b].insts.iter().flat_map(|i| f.insts[*i].results()))).collect()
}

fn weight(f: &Function, blocks: &[Block]) -> usize {
    blocks.iter().flat_map(|b| &f.blocks[*b].insts).filter(|i| !f.insts[**i].op.is_const()).count()
}

fn give_values_on(f: &mut Function, cfg: &Cfg, row: &Row, copy: &Cloner) {
    let own = own_values(f, &row.region);
    let inside: FxHashSet<Block> = row.region.iter().copied().collect();
    let outside: Vec<Block> = cfg.rpo.iter().copied().filter(|b| !inside.contains(b)).collect();
    let mut wanted: Vec<Value> = vec![];
    let mut want = |v: Value| {
        if own.contains(&v) && !wanted.contains(&v) {
            wanted.push(v);
        }
    };
    for b in &outside {
        for i in &f.blocks[*b].insts {
            f.operands(&f.insts[*i].op, &mut want);
        }
        f.term_operands(&f.blocks[*b].term, &mut want);
    }
    let now: FxHashMap<Value, Value> = wanted.iter().map(|v| (*v, f.add_param(row.end, f.ty(*v)))).collect();
    let to = |v: Value| now.get(&v).copied().unwrap_or(v);
    for b in outside {
        for k in 0..f.blocks[b].insts.len() {
            f.map_operands(f.blocks[b].insts[k], to);
        }
        f.map_term_operands(b, to);
    }
    let copied: Vec<Value> = wanted.iter().map(|v| copy.vals.get(*v)).collect();
    for b in &row.region {
        push_args(f, *b, row.end, &wanted);
        push_args(f, copy.block(*b), row.end, &copied);
    }
}

fn move_ahead(f: &mut Function, row: &Row) {
    let mut own = own_values(f, &row.region);
    let first = row.links[0].head;
    for l in &row.links[1..] {
        let mut left = vec![];
        for i in std::mem::take(&mut f.blocks[l.head].insts) {
            let op = f.insts[i].op;
            let mut is_free = op.is_pure() && !op.may_ub();
            f.operands(&op, |v| is_free &= !own.contains(&v));
            if is_free {
                f.insts[i].results().for_each(|v| _ = own.remove(&v));
                f.blocks[first].insts.push(i);
            } else {
                left.push(i);
            }
        }
        f.blocks[l.head].insts = left;
    }
}

fn ask_once(f: &mut Function, cfg: &Cfg, row: &Row) -> bool {
    let turned: Vec<usize> = {
        let rows = Rows { f, cfg };
        row.links.iter().map(|l| !rows.same(row.links[0].cond, l.cond).unwrap() as usize).collect()
    };
    let bodies: FxHashSet<Block> = {
        let rows = Rows { f, cfg };
        row.links.iter().flat_map(|l| rows.link(l.head).unwrap().1).collect()
    };
    move_ahead(f, row);
    let between: Vec<Block> = row.region.iter().copied().filter(|b| !bodies.contains(b)).collect();
    if weight(f, &between) > MOST_BETWEEN {
        return false;
    }
    let mut copy = Cloner::default();
    copy.region(f, &row.region);
    for (l, turned) in row.links.iter().zip(&turned).skip(1) {
        let no = copy.target(f, l.sides[1 - turned]);
        f.blocks[copy.block(l.head)].term = Term::Jump(no);
        f.blocks[l.head].term = Term::Jump(l.sides[*turned]);
    }
    let first = &row.links[0];
    let els = copy.target(f, first.sides[1]);
    if let Term::Br { els: to, .. } = &mut f.blocks[first.head].term {
        *to = els;
    }
    give_values_on(f, cfg, row, &copy);
    true
}

fn ask_for_the_last(f: &mut Function, cfg: &Cfg, row: &Row) -> bool {
    let all: Vec<Below> = {
        let rows = Rows { f, cfg };
        row.links.iter().map(|l| rows.below(l.cond).unwrap()).collect()
    };
    let (least, most) = all.iter().fold((i64::MAX, i64::MIN), |(lo, hi), b| (lo.min(b.at), hi.max(b.at)));
    let first = row.links[0].head;
    let Index { base, is_widened, end } = all[0].of;
    let whole = f.ty(end);
    let is_even = all.iter().all(|b| b.of == all[0].of);
    if !is_even {
        move_ahead(f, row);
        let own = own_values(f, &row.region);
        if all.iter().any(|b| own.contains(&b.j)) {
            return false;
        }
    }
    let mut e = Emit::new(f, Span::NONE);
    let is_below = match base {
        _ if !is_even => {
            let mut js: Vec<Value> = vec![];
            for b in &all {
                if !js.contains(&b.j) {
                    js.push(b.j);
                }
            }
            while js.len() > 1 {
                js = js.chunks(2).map(|p| if let [x, y] = p { e.bin(BinOp::UMax, *x, *y) } else { p[0] }).collect();
            }
            e.cmp(Cc::Ult, js[0], end)
        }
        None => {
            let last = e.iconst(whole, most);
            e.cmp(Cc::Ult, last, end)
        }
        Some(base) => {
            let low = e.bini(BinOp::Add, base, least);
            let reach = e.iconst(whole, most - least);
            let end = e.bin(BinOp::UMax, end, reach);
            let end = e.bin(BinOp::Sub, end, reach);
            if is_widened {
                let wide = e.cast(CastOp::Zext, whole, low);
                e.cmp(Cc::Ult, wide, end)
            } else {
                e.cmp(Cc::Ult, low, end)
            }
        }
    };
    e.append_to(first);
    let mut copy = Cloner::default();
    copy.region(f, &row.region);
    let side = |k: usize| row.links[k].sides[!all[k].when as usize];
    for k in 1..row.links.len() {
        let to = copy.target(f, side(k));
        f.blocks[copy.block(row.links[k].head)].term = Term::Jump(to);
    }
    let then = copy.target(f, side(0));
    let each = f.add_block();
    f.blocks[each].term = f.blocks[first].term;
    f.blocks[each].term_span = f.blocks[first].term_span;
    let Term::Br { hint, .. } = f.blocks[first].term else { unreachable!() };
    f.blocks[first].term = Term::Br { cond: is_below, then, els: Target { block: each, args: List::new(0, 0) }, hint };
    give_values_on(f, cfg, row, &copy);
    true
}

pub fn ask_once_for_a_row(f: &mut Function) -> bool {
    let mut done: FxHashSet<Block> = FxHashSet::default();
    let mut changed = false;
    for _ in 0..MOST_ROWS {
        let cfg = Cfg::compute(f);
        let rows = Rows { f, cfg: &cfg };
        let found = cfg.rpo.iter().filter(|b| !done.contains(b)).find_map(|b| {
            let Term::Br { cond, .. } = f.blocks[*b].term else { return None };
            if let Some(row) = rows.row(*b, |x, y| rows.same(x.cond, y.cond).is_some()).filter(|r| r.links.len() > 1) {
                return Some((row, true));
            }
            let own = rows.below(cond)?;
            let row = rows.row(*b, |_, y| y.is_kept && rows.below(y.cond).is_some_and(|o| o.of.end == own.of.end))?;
            let is_worth = row.links.len() >= FEWEST_IN_A_ROW && row.links[0].is_kept && weight(f, &row.region) <= MOST_COPIED;
            (is_worth && own.of.base.is_none_or(|v| rows.is_ready(v, *b)) && rows.is_ready(own.of.end, *b)).then_some((row, false))
        });
        let Some((row, is_same)) = found else { break };
        done.extend(row.links.iter().map(|l| l.head));
        if is_same {
            changed |= ask_once(f, &cfg, &row);
        } else {
            let each = f.blocks.next_id();
            changed |= ask_for_the_last(f, &cfg, &row);
            done.extend((each.0..f.blocks.len() as u32).map(Block));
        }
    }
    changed
}
