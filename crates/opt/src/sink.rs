use crate::clone::Cloner;
use crate::pm::{Body, Change, Pass};
use crate::simplify::is_leaf;
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::*;

pub const SINK: Pass = Pass { name: "sink", run };

#[derive(Clone, Copy, PartialEq)]
enum Place {
    Nowhere,
    In(Block),
    Many,
}
impl Place {
    fn and(self, b: Block) -> Place {
        match self {
            Place::Nowhere => Place::In(b),
            Place::In(c) if c == b => self,
            _ => Place::Many,
        }
    }
}

fn above(cfg: &Cfg, mut a: Block, mut b: Block) -> Block {
    while a != b {
        if cfg.place(a) > cfg.place(b) {
            a = cfg.idom[a];
        } else {
            b = cfg.idom[b];
        }
    }
    a
}

fn over(cfg: &Cfg, a: Place, b: Place) -> Place {
    match (a, b) {
        (Place::Nowhere, x) | (x, Place::Nowhere) => x,
        (Place::In(x), Place::In(y)) => Place::In(above(cfg, x, y)),
        _ => Place::Many,
    }
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let loops = body.loops();
    let f = &mut body.f;
    let sides_of = |f: &Function, b: Block| {
        let Term::Br { then, els, .. } = f.blocks[b].term else { return [None, None] };
        let open = |s: Block| cfg.preds[s] == [b] && loops.depth(s) <= loops.depth(b);
        [then.block, els.block].map(|s| (then.block != els.block && open(s)).then_some(s))
    };
    let mut away = vec![Place::Many; f.values.len()];
    let mut home = vec![Block::NONE; f.values.len()];
    let mut some = false;
    for &b in &cfg.rpo {
        if sides_of(f, b) == [None, None] {
            continue;
        }
        for &i in &f.blocks[b].insts {
            let node = &f.insts[i];
            if node.count == 1 && could_move(&node.op, false) {
                (home[node.first.0 as usize], away[node.first.0 as usize]) = (b, Place::Nowhere);
                some = true;
            }
        }
    }
    for &b in cfg.rpo.iter().filter(|_| some) {
        let mut note = |v: Value| {
            let k = v.0 as usize;
            if away[k] == Place::Many || home[k] == b || away[k] == Place::In(b) {
                return;
            }
            away[k] = over(&cfg, away[k], Place::In(b));
            if away[k] == Place::In(home[k]) {
                away[k] = Place::Many;
            }
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&f.blocks[b].term, &mut note);
    }
    let mut changed = false;
    let mut near = vec![Place::Nowhere; f.values.len()];
    for &b in cfg.rpo.iter().rev() {
        let sides = sides_of(f, b);
        if !some || sides == [None, None] {
            continue;
        }
        f.term_operands(&f.blocks[b].term, |v| {
            if home[v.0 as usize] == b {
                near[v.0 as usize] = Place::In(b);
            }
        });
        let mut settled = false;
        let mut moved: Vec<(InstId, Block)> = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            let node = f.insts[i];
            let movable = node.count == 1 && could_move(&node.op, settled);
            settled |= node.op.has_effect();
            let uses = if movable { over(&cfg, away[node.first.0 as usize], near[node.first.0 as usize]) } else { Place::Many };
            let to = match uses {
                Place::In(at) => sides.into_iter().flatten().find(|s| cfg.dominates(*s, at)).unwrap_or(b),
                _ => b,
            };
            if to != b {
                moved.push((i, to));
            }
            f.operands(&node.op, |v| {
                let place = &mut near[v.0 as usize];
                if home[v.0 as usize] == b && *place != Place::In(b) {
                    *place = over(&cfg, *place, Place::In(to));
                }
            });
        }
        if moved.is_empty() {
            continue;
        }
        f.blocks[b].insts.retain(|i| !moved.iter().any(|m| m.0 == *i));
        for (i, to) in moved {
            let at = first_test(f, to, i);
            f.blocks[to].insts.insert(at, i);
            f.insts[i].results().for_each(|v| home[v.0 as usize] = to);
        }
        changed = true;
    }
    if changed | into_arms(f, &cfg, &loops) | into_one(f, &cfg, &loops) { Change::Insts } else { Change::None }
}

fn first_test(f: &Function, b: Block, moved: InstId) -> usize {
    let v = f.insts[moved].first;
    let uses = |i: &InstId| {
        let mut any = false;
        f.operands(&f.insts[*i].op, |x| any |= x == v);
        any
    };
    let is_test = |i: &InstId| matches!(f.insts[*i].op, Inst::Cmp(Cc::Eq | Cc::Ne, a, z) if a == v && f.as_iconst(z) == Some(0));
    let reads = matches!(f.insts[moved].op, Inst::Load(..));
    let stays = |k: &usize| is_test(&f.blocks[b].insts[*k]) && !(reads && f.blocks[b].insts[..*k].iter().any(|i| f.insts[*i].op.has_effect()));
    f.blocks[b].insts.iter().position(uses).filter(stays).unwrap_or(0)
}

const LONGEST_WAY: usize = 8;

fn is_quiet_between(f: &Function, cfg: &Cfg, from: Block, to: Block) -> bool {
    let mut way = vec![to];
    let mut k = 0;
    while k < way.len() {
        for &p in &cfg.preds[way[k]] {
            if p == from || p != to && way.contains(&p) {
                continue;
            }
            if p == to || way.len() == LONGEST_WAY || f.blocks[p].insts.iter().any(|i| f.insts[*i].op.has_effect()) || matches!(f.blocks[p].term, Term::Invoke { .. }) {
                return false;
            }
            way.push(p);
        }
        k += 1;
    }
    true
}

fn into_one(f: &mut Function, cfg: &Cfg, loops: &Loops) -> bool {
    let decides = |f: &Function, b: Block| matches!(f.blocks[b].term, Term::Switch { .. });
    if !cfg.rpo.iter().any(|b| f.blocks[*b].cold && cfg.preds[*b].len() > 1 || decides(f, *b)) {
        return false;
    }
    let mut used = vec![Place::Nowhere; f.values.len()];
    let mut uses = vec![0u32; f.values.len()];
    for &b in &cfg.rpo {
        let mut note = |v: Value| {
            used[v.0 as usize] = used[v.0 as usize].and(b);
            uses[v.0 as usize] += 1;
        };
        f.blocks[b].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&f.blocks[b].term, &mut note);
    }
    let mut changed = false;
    for &b in cfg.rpo.iter().rev() {
        if f.blocks[b].cold {
            continue;
        }
        let mut settled = matches!(f.blocks[b].term, Term::Invoke { .. });
        let mut moved: Vec<(InstId, Block)> = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            let node = f.insts[i];
            if node.count == 1
                && (matches!(node.op, Inst::Load(..) | Inst::Cast(..)) || decides(f, b) && is_decoding(f, &node.op))
                && let Place::In(to) = used[node.first.0 as usize]
                && to != b
                && (f.blocks[to].cold || !matches!(node.op, Inst::Load(..)) && decides(f, b))
                && loops.depth(to) <= loops.depth(b)
                && could_move(&node.op, settled)
                && (!matches!(node.op, Inst::Load(..)) || is_quiet_between(f, cfg, b, to))
            {
                moved.push((i, to));
                f.operands(&node.op, |v| {
                    let k = v.0 as usize;
                    used[k] = if uses[k] == 1 { Place::In(to) } else { used[k].and(to) };
                });
            }
            settled |= node.op.has_effect();
        }
        f.blocks[b].insts.retain(|i| !moved.iter().any(|m| m.0 == *i));
        for (i, to) in moved {
            f.blocks[to].insts.insert(0, i);
            changed = true;
        }
    }
    changed
}

const MOST_ARMS: usize = 127;
const ELSEWHERE: u128 = 1 << 127;

fn into_arms(f: &mut Function, cfg: &Cfg, loops: &Loops) -> bool {
    let mut switches: Vec<(Block, Vec<Block>)> = vec![];
    let (mut arm_of, mut slot, mut users) = (vec![], vec![], vec![(Block(0), ELSEWHERE)]);
    for &b in &cfg.rpo {
        let Term::Switch { val, .. } = f.blocks[b].term else { continue };
        if loops.depth(b) == 0 {
            continue;
        }
        let mut arms: Vec<Block> = vec![];
        f.successors(b, |t| {
            if !arms.contains(&t.block) {
                arms.push(t.block);
            }
        });
        arms.retain(|&s| cfg.preds[s].iter().all(|p| *p == b) && loops.depth(s) <= loops.depth(b));
        arms.truncate(MOST_ARMS);
        if arms.len() < 2 {
            continue;
        }
        arm_of.resize(f.blocks.len(), (Block(0), ELSEWHERE));
        slot.resize(f.values.len(), 0u32);
        let first = users.len();
        for &i in &f.blocks[b].insts {
            for v in f.insts[i].results() {
                slot[v.0 as usize] = users.len() as u32;
                users.push((b, 0));
            }
        }
        f.successors(b, |t| f.vals[t.args].iter().for_each(|v| users[slot[v.0 as usize] as usize].1 = ELSEWHERE));
        users[slot[val.0 as usize] as usize].1 = ELSEWHERE;
        let (mut settled, mut could) = (false, false);
        for &i in f.blocks[b].insts.iter().rev() {
            let node = f.insts[i];
            if node.count == 1 && users[slot[node.first.0 as usize] as usize].1 == 0 && could_move(&node.op, settled) {
                could = true;
            } else {
                f.operands(&node.op, |v| users[slot[v.0 as usize] as usize].1 = ELSEWHERE);
            }
            settled |= node.op.has_effect();
        }
        if could {
            arms.iter().enumerate().for_each(|(k, s)| arm_of[s.0 as usize] = (b, 1 << k));
            switches.push((b, arms));
        } else {
            f.blocks[b].insts.iter().for_each(|i| f.insts[*i].results().for_each(|v| slot[v.0 as usize] = 0));
            users.truncate(first);
        }
    }
    if switches.is_empty() {
        return false;
    }
    for &c in &cfg.rpo {
        let (from, arm) = arm_of[c.0 as usize];
        let mut note = |v: Value| {
            let known = &mut users[slot[v.0 as usize] as usize];
            if known.0 != c {
                known.1 |= if known.0 == from { arm } else { ELSEWHERE };
            }
        };
        f.blocks[c].insts.iter().for_each(|i| f.operands(&f.insts[*i].op, &mut note));
        f.term_operands(&f.blocks[c].term, &mut note);
    }
    let mut changed = false;
    for (b, arms) in switches {
        let mut settled = false;
        let mut moved: Vec<(InstId, u128)> = vec![];
        for &i in f.blocks[b].insts.iter().rev() {
            let node = f.insts[i];
            let uses = if node.count == 1 { users[slot[node.first.0 as usize] as usize].1 } else { ELSEWHERE };
            let few = uses & ELSEWHERE == 0 && uses != 0 && (uses.count_ones() as usize) < arms.len();
            let movable = few && could_move(&node.op, settled) && (matches!(node.op, Inst::Load(..)) || uses.is_power_of_two() || is_decoding(f, &node.op));
            settled |= node.op.has_effect();
            let to = if movable { uses } else { ELSEWHERE };
            if movable {
                moved.push((i, uses));
            }
            f.operands(&node.op, |v| {
                let known = &mut users[slot[v.0 as usize] as usize];
                if known.0 == b {
                    known.1 |= to;
                }
            });
        }
        if moved.is_empty() {
            continue;
        }
        changed = true;
        f.blocks[b].insts.retain(|i| !moved.iter().any(|m| m.0 == *i));
        let mut cloner = Cloner::default();
        for (k, &arm) in arms.iter().enumerate() {
            cloner.clear();
            let mut insts: Vec<InstId> = moved.iter().rev().filter(|m| m.1 >> k & 1 != 0).map(|m| cloner.inst(f, m.0)).collect();
            if insts.is_empty() {
                continue;
            }
            for i in f.blocks[arm].insts.clone() {
                f.map_operands(i, |v| cloner.vals.get(v));
                insts.push(i);
            }
            f.map_term_operands(arm, |v| cloner.vals.get(v));
            f.blocks[arm].insts = insts;
        }
        slot.resize(f.values.len(), 0);
    }
    changed
}

fn could_move(op: &Inst, settled: bool) -> bool {
    match op {
        Inst::Load(_, _, _, m) => !m.has(Mem::VOLATILE) && !settled,
        op => op.is_pure() && !is_leaf(op),
    }
}

fn is_decoding(f: &Function, op: &Inst) -> bool {
    let scalar = |v: Value| !f.ty(v).is_vector();
    match *op {
        Inst::Bin(BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Shl | BinOp::LShr | BinOp::AShr | BinOp::Add | BinOp::Sub, a, c) => scalar(a) && f.as_iconst(c).is_some(),
        Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, a) => scalar(a),
        Inst::Addr { index, .. } => index.is_none(),
        _ => false,
    }
}
