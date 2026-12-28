use crate::edit::rename_all;
use crate::pm::{Body, Change, Pass};
use dream_base::{FxHashMap, FxHashSet};
use dream_ir::*;

pub const JOIN_TWINS: Pass = Pass { name: "join-twins", run };

const ROUNDS: usize = 32;

struct Twins {
    of: Vec<Value>,
    edges: Vec<Vec<Target>>,
    members: Vec<(Block, u32, Value)>,
}

fn lead(f: &Function, b: Block, edges: &[Target]) -> usize {
    edges.iter().map(|t| f.blocks[b].params.len() - t.args.len()).max().unwrap_or(0)
}

fn candidates(f: &Function, rpo: &[Block]) -> Option<Twins> {
    let has_two_alike = |b: &Block| {
        let params = &f.blocks[*b].params;
        params.iter().enumerate().any(|(k, p)| params[..k].iter().any(|q| f.ty(*q) == f.ty(*p)))
    };
    if !rpo[1..].iter().any(has_two_alike) {
        return None;
    }
    let mut edges: Vec<Vec<Target>> = vec![vec![]; f.blocks.len()];
    for &p in rpo {
        f.successors(p, |t| edges[t.block.0 as usize].push(t));
    }
    let mut of: Vec<Value> = f.values.ids().collect();
    let mut members = vec![];
    let mut first: Vec<(Type, Value)> = vec![];
    for &b in &rpo[1..] {
        let from = lead(f, b, &edges[b.0 as usize]);
        first.clear();
        for (k, &p) in f.blocks[b].params.iter().enumerate().skip(from) {
            match first.iter().find(|x| x.0 == f.ty(p)) {
                Some(x) => {
                    of[p.0 as usize] = x.1;
                    members.push((b, k as u32, p));
                }
                None => first.push((f.ty(p), p)),
            }
        }
    }
    (!members.is_empty()).then_some(Twins { of, edges, members })
}

impl Twins {
    fn number(&mut self, f: &Function, rpo: &[Block], known: &mut FxHashMap<Inst, Value>) {
        known.clear();
        for &b in rpo {
            for &i in &f.blocks[b].insts {
                let node = &f.insts[i];
                if node.count != 1 || !node.op.is_pure() {
                    continue;
                }
                let mut op = node.op;
                if visit_direct(&mut op, |v| *v = self.of[v.0 as usize]).is_none() {
                    self.of[node.first.0 as usize] = *known.entry(op).or_insert(node.first);
                }
            }
        }
    }

    fn part(&mut self, f: &Function) -> bool {
        let mut parted = false;
        let mut at = 0;
        let mut leaders: Vec<(Value, u32, Value)> = vec![];
        while at < self.members.len() {
            let b = self.members[at].0;
            let to = at + self.members[at..].iter().take_while(|m| m.0 == b).count();
            let edges = &self.edges[b.0 as usize];
            let params = &f.blocks[b].params;
            let given = |t: &Target, k: u32| self.of[f.vals[t.args][k as usize + t.args.len() - params.len()].0 as usize];
            let agree = |j: u32, k: u32| edges.iter().all(|t| given(t, j) == given(t, k));
            leaders.clear();
            let mut changes = vec![];
            for &(_, k, p) in &self.members[at..to] {
                let old = self.of[p.0 as usize];
                if old == p {
                    leaders.push((p, k, p));
                    continue;
                }
                let j = params.iter().position(|q| *q == old).expect("a twin stands beside the first one") as u32;
                if agree(j, k) {
                    continue;
                }
                let new = leaders.iter().find(|x| x.0 == old && agree(x.1, k)).map_or(p, |x| x.2);
                if new == p {
                    leaders.push((old, k, p));
                }
                changes.push((p, new));
            }
            parted |= !changes.is_empty();
            changes.into_iter().for_each(|(p, new)| self.of[p.0 as usize] = new);
            at = to;
        }
        parted
    }
}

fn run(body: &mut Body) -> Change {
    let cfg = body.cfg();
    let f = &mut body.f;
    let Some(mut twins) = candidates(f, &cfg.rpo) else { return Change::None };
    let mut known = FxHashMap::default();
    for round in 0.. {
        if round == ROUNDS {
            return Change::None;
        }
        twins.number(f, &cfg.rpo, &mut known);
        if !twins.part(f) {
            break;
        }
        twins.members.retain(|m| twins.of[m.2.0 as usize] != m.2);
        if twins.members.is_empty() {
            return Change::None;
        }
    }
    let joined: FxHashSet<Value> = twins.members.iter().map(|m| m.2).collect();
    let now: Vec<Value> = f.values.ids().map(|v| if joined.contains(&v) { twins.of[v.0 as usize] } else { v }).collect();
    rename_all(f, cfg.rpo.iter().copied(), &now);
    Change::Insts
}
