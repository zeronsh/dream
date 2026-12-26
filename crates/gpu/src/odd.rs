use dream_base::FxHashSet;
use dream_ir::{BinOp, Block, Function, Inst, InstId, Type, UnOp, Value};

const FARTHEST: usize = 1024;

pub struct Users {
    of: Vec<Vec<InstId>>,
    leaves: Vec<bool>,
}

impl Users {
    pub fn new(f: &Function) -> Users {
        let mut all = Users { of: vec![vec![]; f.values.len()], leaves: vec![false; f.values.len()] };
        for b in f.blocks.ids().collect::<Vec<Block>>() {
            for i in &f.blocks[b].insts {
                f.operands(&f.insts[*i].op, |v| {
                    let own = &mut all.of[v.0 as usize];
                    if own.last() != Some(i) {
                        own.push(*i);
                    }
                });
            }
            f.term_operands(&f.blocks[b].term, |v| all.leaves[v.0 as usize] = true);
        }
        all
    }
    fn beside(&self, v: Value) -> &[InstId] {
        self.of.get(v.0 as usize).map_or(&[], |l| l)
    }
}

fn is_as_odd(op: &Inst) -> Option<Value> {
    match *op {
        Inst::Un(UnOp::FNeg | UnOp::FAbs | UnOp::FFloor | UnOp::FCeil | UnOp::FTrunc | UnOp::FRound, x) => Some(x),
        _ => None,
    }
}

fn odd_with(f: &Function, users: &Users, x: Value) -> FxHashSet<Value> {
    let mut first = x;
    while let Some(from) = f.def_inst(first).as_ref().and_then(is_as_odd) {
        first = from;
    }
    let mut all = FxHashSet::from_iter([first]);
    let mut open = vec![first];
    while let Some(v) = open.pop().filter(|_| all.len() < FARTHEST) {
        for i in users.beside(v) {
            let op = &f.insts[*i].op;
            let is_odd = match *op {
                Inst::Bin(BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv, ..) | Inst::Fma(..) | Inst::Un(UnOp::FSqrt, _) => true,
                Inst::Select(_, x, y) => all.contains(&x) && all.contains(&y),
                _ => is_as_odd(op).is_some(),
            };
            let r = f.insts[*i].first;
            if is_odd && f.ty(r) == Type::F32 && all.insert(r) {
                open.push(r);
            }
        }
    }
    all
}

pub fn is_lost_where_it_is_odd(f: &Function, users: &Users, cast: InstId, x: Value) -> bool {
    let odd = odd_with(f, users, x);
    let first = f.insts[cast].first;
    let (mut seen, mut open) = (FxHashSet::from_iter([first]), vec![first]);
    while let Some(v) = open.pop() {
        if users.leaves[v.0 as usize] || seen.len() > FARTHEST {
            return false;
        }
        for i in users.beside(v) {
            let own = &f.insts[*i];
            if own.results().all(|r| odd.contains(&r)) && own.count > 0 {
                continue;
            }
            if !own.op.is_pure() || own.op.may_ub() {
                return false;
            }
            open.extend(own.results().filter(|r| seen.insert(*r)));
        }
    }
    true
}
