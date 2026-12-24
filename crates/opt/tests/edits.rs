use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, mutate};
use dream_ir::*;
use dream_opt::{Opts, Order, optimize, optimize_and_keep};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn calls(f: &Function) -> Vec<InstId> {
    let is_call = |i: &InstId| matches!(f.insts[*i].op, Inst::Call(Callee::Func(_), _));
    f.blocks.iter().flat_map(|b| b.insts.iter().copied()).filter(is_call).collect()
}

fn edited(m: &Module, id: FuncId, r: &mut Rng) -> Function {
    let mut f = m.bodies[id].clone().unwrap();
    let like: Vec<FuncId> = m.decls.ids().filter(|g| *g != id && m.bodies[*g].is_some() && m.decls[*g].sig == m.decls[id].sig && m.decls[*g].attrs == m.decls[id].attrs).collect();
    match r.below(6) {
        0 if !like.is_empty() => return m.bodies[like[r.below(like.len())]].clone().unwrap(),
        1 | 2 if !calls(&f).is_empty() => {
            let all = calls(&f);
            let i = all[r.below(all.len())];
            let Inst::Call(Callee::Func(g), args) = f.insts[i].op else { unreachable!() };
            let others: Vec<FuncId> = m.decls.ids().filter(|h| m.decls[*h].sig == m.decls[g].sig).collect();
            f.insts[i].op = Inst::Call(Callee::Func(others[r.below(others.len())]), args);
        }
        3 | 4 if !calls(&f).is_empty() => {
            let all = calls(&f);
            let i = all[r.below(all.len())];
            let Inst::Call(_, args) = f.insts[i].op else { unreachable!() };
            let (a, b) = (r.below(args.len().max(1)), r.below(args.len().max(1)));
            if a != b && f.ty(f.vals[args][a]) == f.ty(f.vals[args][b]) {
                f.vals[args][a] = f.vals[args][b];
            }
        }
        _ => {
            let mut all = m.clone();
            mutate(r.next(), &mut all);
            f = all.bodies[id].take().unwrap();
        }
    }
    f
}

fn renumber(f: &mut Function, to: &[FuncId]) {
    let moved = |g: &mut FuncId| *g = to[g.0 as usize];
    for node in f.insts.iter_mut() {
        if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = &mut node.op {
            moved(g);
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = &mut b.term {
            moved(g);
        }
    }
}

fn used(m: &Module) -> Vec<FuncId> {
    let mut seen: Vec<FuncId> = m.entry.into_iter().chain(m.decls.ids().filter(|f| m.decls[*f].attrs.export)).collect();
    seen.extend(m.globals.iter().flat_map(|g| &g.relocs).filter_map(|r| if let Sym::Func(f) = r.1 { Some(f) } else { None }));
    let mut next = 0;
    while next < seen.len() {
        if let Some(f) = &m.bodies[seen[next]] {
            let mut found = vec![];
            f.insts.iter().for_each(|i| if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = i.op { found.push(g) });
            f.blocks.iter().for_each(|b| if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = b.term { found.push(g) });
            found.retain(|g| !seen.contains(g));
            seen.extend(found);
        }
        next += 1;
    }
    seen.sort_unstable();
    seen.dedup();
    seen
}

fn in_order(m: &Module, order: &[FuncId]) -> Module {
    let mut to = vec![FuncId::NONE; m.decls.len()];
    order.iter().enumerate().for_each(|(k, f)| to[f.0 as usize] = FuncId(k as u32));
    let mut new = Module { decls: Default::default(), bodies: Default::default(), entry: m.entry.map(|f| to[f.0 as usize]), ..m.clone() };
    for f in order {
        new.decls.push(m.decls[*f].clone());
        let mut body = m.bodies[*f].clone();
        body.iter_mut().for_each(|b| renumber(b, &to));
        new.bodies.push(body);
    }
    for r in new.globals.iter_mut().flat_map(|g| &mut g.relocs) {
        if let Sym::Func(f) = &mut r.1 {
            *f = to[f.0 as usize];
        }
    }
    new
}

fn check(m: &Module, seed: u64, edits: usize, taken_over: &AtomicUsize) {
    let opts = Opts::default();
    let mut kept_module = m.clone();
    let mut kept = optimize_and_keep(&mut kept_module, &opts, true).1.expect("plain options keep what they made");
    kept.settle(&mut kept_module);
    let functions: Vec<FuncId> = m.decls.ids().filter(|f| m.bodies[*f].is_some()).collect();
    let mut r = Rng(seed);
    for k in 0..edits {
        let (mut new, mut again) = (m.clone(), kept_module.clone());
        let mut changed: Vec<FuncId> = (0..1 + r.below(2)).map(|_| functions[r.below(functions.len())]).collect();
        if r.below(3) == 0 {
            let from = functions[r.below(functions.len())];
            let id = FuncId(new.decls.len() as u32);
            let decl = FuncDecl { name: "added".into(), attrs: FuncAttrs { export: false, ..m.decls[from].attrs }, ..m.decls[from].clone() };
            again.decls.push(decl.clone());
            again.bodies.push(None);
            new.decls.push(decl);
            new.bodies.push(m.bodies[from].clone());
            new.bodies[id].as_mut().unwrap().attrs.export = false;
            changed.push(id);
        }
        changed.sort_unstable();
        changed.dedup();
        for &f in &changed {
            new.bodies[f] = Some(edited(&new, f, &mut r));
        }
        if verify::module(&new).is_err() {
            continue;
        }
        let mut order = if r.below(2) == 0 { used(&new) } else { new.decls.ids().collect() };
        for _ in 0..[0, 0, 1, 4][r.below(4)] {
            let (a, b) = (r.below(order.len()), r.below(order.len()));
            order.swap(a, b);
        }
        let mut kept = kept.clone();
        let lowered = changed.iter().filter(|f| order.contains(f)).map(|f| (*f, new.bodies[*f].clone().unwrap())).collect();
        let made = kept.redo(&mut again, &opts, lowered, &Order { functions: order.clone(), globals: m.globals.ids().collect() }).finished;
        let mut clean = in_order(&new, &order);
        optimize(&mut clean, &opts);
        for (i, &f) in order.iter().enumerate() {
            let (v, i) = (made[f.0 as usize], FuncId(i as u32));
            let same = match clean.bodies[i].as_mut() {
                Some(b) => {
                    renumber(b, &order);
                    v.is_some() && kept.body(v) == b && again.decls[f].sig == clean.decls[i].sig
                }
                None => !v.is_some(),
            };
            assert!(same, "seed {seed}, edit {k} of {changed:?} in {order:?}: {f} differs from a clean build\n{m}");
            taken_over.fetch_add((v.is_some() && kept.finished().get(f.0 as usize) == Some(&v)) as usize, Ordering::Relaxed);
        }
        let same = |a: &Sym, b: &Sym| match (a, b) {
            (Sym::Func(a), Sym::Func(b)) => *a == order[b.0 as usize],
            (a, b) => a == b,
        };
        let globals = again.globals.iter().zip(clean.globals.iter()).flat_map(|(a, b)| a.relocs.iter().zip(&b.relocs));
        assert!(globals.into_iter().all(|(a, b)| same(&a.1, &b.1)), "seed {seed}, edit {k} of {changed:?} in {order:?}: globals differ\n{m}");
    }
}

#[test]
fn optimizing_again_after_an_edit_equals_optimizing_afresh() {
    let number = |name: &str, d: u64| std::env::var(name).ok().map_or(d, |s| s.parse().unwrap());
    let (first, count) = (number("DREAM_FUZZ_FROM", 0), number("DREAM_FUZZ", 150));
    let taken_over = AtomicUsize::new(0);
    let many = Campaign { config: Some(Config { functions: 14, statements: 5, long_signatures: true, ..Config::default() }), ..Campaign::new(first, count / 2) };
    let campaigns = [Campaign::new(first, count), Campaign::native(first, count), Campaign::edges(first, count / 4), Campaign::rings(first, count / 2), many];
    for c in campaigns {
        dream_base::par::par_for(c.count as usize, 1, |i| check(&c.case(first + i as u64).module, first + i as u64, 6, &taken_over));
    }
    assert!(taken_over.into_inner() as u64 > count, "hardly anything was taken over");
}
