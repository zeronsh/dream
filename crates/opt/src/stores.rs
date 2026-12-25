use crate::pm::{Body, Change, Pass};
use dream_ir::cfg::{Cfg, Loops};
use dream_ir::claims::Claims;
use dream_ir::*;

pub const JOIN_STORES: Pass = Pass { name: "join-stores", run };

const MOST_WAYS: usize = 4;
const MOST_AFTER: usize = 16;

fn run(body: &mut Body) -> Change {
    let (cfg, loops) = (body.cfg(), body.loops());
    let claims = Claims::of(&body.f);
    let mut changed = false;
    for &b in &cfg.rpo {
        while meets(&body.f, &claims, &cfg, &loops, b) && join(&mut body.f, &claims, b, &cfg.preds[b]) {
            changed = true;
        }
    }
    if changed { Change::Insts } else { Change::None }
}

pub fn has_work(body: &mut Body) -> bool {
    let (cfg, loops) = (body.cfg(), body.loops());
    let claims = Claims::of(&body.f);
    cfg.rpo.iter().any(|b| meets(&body.f, &claims, &cfg, &loops, *b))
}

fn meets(f: &Function, claims: &Claims, cfg: &Cfg, loops: &Loops, b: Block) -> bool {
    let ways = &cfg.preds[b];
    let inner = loops.of[b].is_some() && loops.loops[loops.of[b]].header != b;
    inner
        && !f.blocks[b].cold
        && (2..=MOST_WAYS).contains(&ways.len())
        && ways.iter().all(|p| matches!(f.blocks[*p].term, Term::Jump(_)) && !f.blocks[*p].cold && loops.of[*p] == loops.of[b] && last_store(f, claims, *p).is_some())
}

fn last_store(f: &Function, claims: &Claims, b: Block) -> Option<usize> {
    let insts = &f.blocks[b].insts;
    let quiet = |i: InstId| f.insts[i].op.is_pure() || matches!(f.insts[i].op, Inst::Nop | Inst::Assume(_) | Inst::Valid(..));
    let k = (0..insts.len()).rev().filter(|k| !claims.has(insts[*k])).take(MOST_AFTER).find(|k| !quiet(insts[*k]))?;
    matches!(f.insts[insts[k]].op, Inst::Store(..)).then_some(k)
}

fn join(f: &mut Function, claims: &Claims, b: Block, ways: &[Block]) -> bool {
    let Some(found) = ways.iter().map(|p| last_store(f, claims, *p).map(|k| (*p, k))).collect::<Option<Vec<_>>>() else { return false };
    let store = |f: &Function, (p, k): (Block, usize)| match f.insts[f.blocks[p].insts[k]].op {
        Inst::Store(v, at, off, m) => (v, at, off, m),
        _ => unreachable!(),
    };
    let (first, at, off, mut mem) = store(f, found[0]);
    let never = Mem::VOLATILE | Mem::NONTEMPORAL;
    let mut same = true;
    for &one in &found {
        let (v, to, by, m) = store(f, one);
        if to != at || by != off || f.ty(v) != f.ty(first) || m.has(never) {
            return false;
        }
        same &= v == first;
        let alias = if { m.alias } == { mem.alias } { m.alias } else { AliasId::NONE };
        mem = Mem { align_log2: m.align_log2.min(mem.align_log2), flags: m.flags & mem.flags, alias };
    }
    let span = f.spans[f.blocks[found[0].0].insts[found[0].1]];
    let value = if same { first } else { f.add_param(b, f.ty(first)) };
    for (p, k) in found {
        let (v, ..) = store(f, (p, k));
        f.blocks[p].insts.remove(k);
        if !same {
            let Term::Jump(t) = f.blocks[p].term else { unreachable!() };
            let args = f.vals[t.args].iter().copied().chain([v]).collect::<Vec<_>>();
            let args = f.vals.extend(args);
            f.blocks[p].term = Term::Jump(Target { block: t.block, args });
        }
    }
    let i = f.make_inst(Inst::Store(value, at, off, mem), &[], span);
    f.blocks[b].insts.insert(0, i);
    true
}
