use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, mutate};
use dream_cpu::Cpu;
use dream_ir::parse::parse_module;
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

fn check(m: &Module, cpu: &Cpu, seed: u64, edits: usize, taken_over: &AtomicUsize) {
    let opts = Opts { cpu, ..Opts::default() };
    let mut plain = m.clone();
    if !cpu.has_vectors() {
        plain.without_vectors();
    }
    if verify::module(&plain).is_err() {
        return;
    }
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
    let without_vectors = Campaign::native(first, count / 2);
    let scalar = Cpu::named("rv64gc").unwrap();
    assert!(!scalar.has_vectors());
    for (c, cpu) in campaigns.iter().map(|c| (c, Cpu::baseline())).chain([(&without_vectors, scalar)]) {
        dream_base::par::par_for(c.count as usize, 1, |i| check(&c.case(first + i as u64).module, cpu, first + i as u64, 6, &taken_over));
    }
    assert!(taken_over.into_inner() as u64 > count, "hardly anything was taken over");
}

#[test]
fn a_function_of_a_circle_is_copied_as_soon_as_only_one_place_calls_it() {
    let steps: String = (0..70).map(|k| format!("  v{} = mul v{}, v0\n  v{} = xor v{}, v1\n", 2 * k + 4, 2 * k + 3, 2 * k + 5, 2 * k + 4)).collect();
    let main = |calls: &str| format!("func @main(v0: i64) -> i64 export {{\nb0:\n  v1 = call @{calls}(v0)\n  v2 = call @around(v1)\n  ret v2\n}}\n");
    let rest = format!(
        "func @around(v0: i64) -> i64 noinline {{\nb0:\n  v1 = iconst.i64 1\n  v2 = cmp.slt v0, v1\n  br v2, b1, b2\nb1:\n  ret v0\nb2:\n  v3 = sub v0, v1\n  v4 = call @body(v3)\n  ret v4\n}}\n\
         func @body(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 77\n  v2 = iconst.i64 2\n  v3 = udiv v0, v2\n{steps}  v144 = call @back(v3)\n  v145 = xor v144, v143\n  ret v145\n}}\n\
         func @other(v0: i64) -> i64 noinline {{\nb0:\n  v1 = call @body(v0)\n  ret v1\n}}\n\
         func @back(v0: i64) -> i64 noinline {{\nb0:\n  v1 = call @around(v0)\n  v2 = neg v1\n  ret v2\n}}\n"
    );
    let of = |calls: &str| parse_module(&(main(calls) + &rest)).unwrap();
    let (m, new) = (of("other"), of("around"));
    let opts = Opts::default();
    let mut module = m.clone();
    let mut kept = optimize_and_keep(&mut module, &opts, true).1.unwrap();
    kept.settle(&mut module);
    let order = used(&new);
    let mut clean = in_order(&new, &order);
    optimize(&mut clean, &opts);
    let (main, around) = (FuncId(0), FuncId(1));
    let made = kept.redo(&mut module, &opts, vec![(main, new.bodies[main].clone().unwrap())], &Order { functions: order.clone(), globals: vec![] }).finished;
    assert!(clean.bodies[FuncId(2)].is_none(), "{clean}");
    renumber(clean.bodies[around].as_mut().unwrap(), &order);
    assert!(Some(kept.body(made[1])) == clean.bodies[around].as_ref());
}
