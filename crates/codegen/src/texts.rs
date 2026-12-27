use dream_ir::{END_WORD, Function, Inst, MIDDLE_WORD, OTHER_WORD, SCRATCH_START_WORD, Target, Term, Value, WRITE_WORD};
use std::collections::BTreeSet;

const WORDS_FOR_TEXTS: [i32; 6] = [0, WRITE_WORD, END_WORD, OTHER_WORD, MIDDLE_WORD, SCRATCH_START_WORD];
const MOST_PLACES: usize = 64;

pub fn makes_none(f: &Function) -> bool {
    let mut places: BTreeSet<(Value, i32)> = BTreeSet::new();
    let mut placed = vec![false; f.values.len()];
    let insts = || f.blocks.iter().flat_map(|b| &b.insts).map(|i| (*i, f.insts[*i].op));
    for (i, op) in insts() {
        if matches!(op, Inst::ThreadPtr) {
            places.extend(f.insts[i].results().map(|v| (v, 0)));
            f.insts[i].results().for_each(|v| placed[v.0 as usize] = true);
        }
    }
    loop {
        let known = places.len();
        let mut more = |from: Value, to: Value, by: i32, places: &mut BTreeSet<(Value, i32)>| {
            if !placed[from.0 as usize] {
                return;
            }
            placed[to.0 as usize] = true;
            let added: Vec<_> = places.range((from, i32::MIN)..=(from, i32::MAX)).map(|p| (to, p.1.saturating_add(by))).collect();
            places.extend(added);
        };
        if known == 0 {
            return true;
        }
        for (i, op) in insts() {
            match op {
                Inst::Addr { base, index, disp, .. } if index.is_none() => f.insts[i].results().for_each(|v| more(base, v, disp, &mut places)),
                Inst::Select(_, a, b) => f.insts[i].results().for_each(|v| [a, b].iter().for_each(|from| more(*from, v, 0, &mut places))),
                _ => {}
            }
        }
        for b in f.blocks.iter() {
            each_target(f, &b.term, |t| f.vals[t.args].iter().zip(&f.blocks[t.block].params).for_each(|(from, to)| more(*from, *to, 0, &mut places)));
        }
        if places.len() == known {
            break;
        }
        if places.len() > MOST_PLACES {
            return false;
        }
    }
    let of = |v: Value| places.range((v, i32::MIN)..=(v, i32::MAX)).map(|p| p.1);
    let is_other = |v: Value| !placed[v.0 as usize];
    let is_apart = |p: Value, disp: i32, bytes: u32| of(p).map(|at| at.saturating_add(disp)).all(|at| WORDS_FOR_TEXTS.iter().all(|w| at >= w * 8 + 8 || at.saturating_add(bytes as i32) <= w * 8));
    let all = |each: &mut dyn FnMut(&mut dyn FnMut(Value))| {
        let mut other = true;
        each(&mut |v| other &= is_other(v));
        other
    };
    insts().all(|(_, op)| match op {
        Inst::Load(ty, p, disp, _) => is_other(p) || is_apart(p, disp, ty.bytes()),
        Inst::Store(v, p, disp, _) => is_other(v) && (is_other(p) || is_apart(p, disp, f.ty(v).bytes())),
        Inst::Addr { index, .. } if index.is_none() => true,
        Inst::Select(c, ..) => is_other(c),
        Inst::Cmp(..) | Inst::Nop => true,
        op => all(&mut |see| f.operands(&op, see)),
    }) && f.blocks.iter().all(|b| match b.term {
        Term::Jump(_) | Term::Br { .. } => true,
        Term::Switch { val, .. } => is_other(val),
        t => all(&mut |see| f.term_operands(&t, see)),
    })
}

fn each_target(f: &Function, t: &Term, mut see: impl FnMut(Target)) {
    match *t {
        Term::Jump(to) => see(to),
        Term::Br { then, els, .. } => [then, els].into_iter().for_each(see),
        Term::Switch { cases, default, .. } => f.cases[cases].iter().map(|c| c.1).chain([default]).for_each(see),
        _ => {}
    }
}
