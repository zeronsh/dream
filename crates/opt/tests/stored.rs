use dream_base::{FxHashMap, Hash128, Span};
use dream_interp::diff::Campaign;
use dream_interp::fuzz::{Config, mutate};
use dream_ir::parse::parse_module;
use dream_ir::*;
use dream_opt::stored::Bodies;
use dream_opt::{Opts, optimize};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Default)]
struct Kept {
    bodies: Mutex<FxHashMap<Hash128, &'static [u8]>>,
    found: AtomicU64,
    asked: AtomicU64,
}
impl Bodies for Kept {
    fn get(&self, key: Hash128) -> Option<&[u8]> {
        let found = self.bodies.lock().unwrap().get(&key).copied();
        self.asked.fetch_add(1, Ordering::Relaxed);
        self.found.fetch_add(found.is_some() as u64, Ordering::Relaxed);
        found
    }
    fn put(&self, key: Hash128, body: &[u8]) {
        self.bodies.lock().unwrap().insert(key, body.to_vec().leak());
    }
}

struct Rng(u64);
impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ z >> 31) % n as u64) as usize
    }
}

fn attributed(m: &mut Module, f: FuncId, change: impl Fn(&mut FuncAttrs)) {
    change(&mut m.decls[f].attrs);
    if let Some(b) = &mut m.bodies[f] {
        change(&mut b.attrs);
    }
}

fn edited(m: &Module, r: &mut Rng) -> Module {
    let mut new = m.clone();
    let f = FuncId(r.below(m.decls.len()) as u32);
    match r.below(9) {
        0 => attributed(&mut new, f, |a| a.cold = !a.cold),
        1 => attributed(&mut new, f, |a| a.small = !a.small),
        2 => attributed(&mut new, f, |a| a.inline = if a.inline == Inline::Never { Inline::Auto } else { Inline::Never }),
        3 if !m.globals.is_empty() => {
            let g = &mut new.globals[GlobalId(r.below(m.globals.len()) as u32)];
            match r.below(3) {
                0 => g.writable = !g.writable,
                1 => g.data.iter_mut().take(9).for_each(|b| *b = b.wrapping_add(1)),
                _ => g.zeroed += 8,
            }
        }
        3 | 8 => {
            let by = 7 * r.below(4) as u32;
            if let Some(f) = &mut new.bodies[f] {
                f.spans.iter_mut().chain(f.blocks.iter_mut().map(|b| &mut b.term_span)).for_each(|s| *s = Span::new(s.lo + by, s.hi + by));
            }
        }
        4 => {
            let first = new.clone();
            let moved = |f: FuncId| FuncId(f.0 + 1);
            new.decls = Default::default();
            new.bodies = Default::default();
            new.decls.push(FuncDecl { name: "before".into(), ..first.decls[f].clone() });
            new.bodies.push(None);
            for (d, b) in first.decls.iter().zip(first.bodies.iter()) {
                new.decls.push(d.clone());
                new.bodies.push(b.clone());
            }
            new.bodies.iter_mut().flatten().for_each(|b| renumber(b, moved));
            new.entry = first.entry.map(moved);
            new.globals.iter_mut().flat_map(|g| &mut g.relocs).for_each(|r| if let Sym::Func(f) = &mut r.1 { *f = moved(*f) });
        }
        _ => mutate(r.below(usize::MAX) as u64, &mut new),
    }
    new
}

fn placed(m: &mut Module, r: &mut Rng) {
    for f in m.bodies.iter_mut().flatten() {
        let first = 10 + 7 * r.below(4) as u32;
        let mut span = || Span::new(first + r.below(9) as u32, 60);
        f.spans.iter_mut().for_each(|s| *s = span());
        f.blocks.iter_mut().for_each(|b| b.term_span = span());
    }
}

fn renumber(f: &mut Function, to: impl Fn(FuncId) -> FuncId) {
    for node in f.insts.iter_mut() {
        if let Inst::Call(Callee::Func(g), _) | Inst::FuncAddr(g) = &mut node.op {
            *g = to(*g);
        }
    }
    for b in f.blocks.iter_mut() {
        if let Term::Invoke { callee: Callee::Func(g), .. } | Term::TailCall(Callee::Func(g), _) = &mut b.term {
            *g = to(*g);
        }
    }
}

fn same_with_and_without<'k>(m: &Module, opts: impl Fn(Option<&'k dyn Bodies>) -> Opts<'k>, kept: &'k Kept, what: impl Fn() -> String) {
    let (mut with, mut without) = (m.clone(), m.clone());
    optimize(&mut with, &opts(Some(kept)));
    optimize(&mut without, &opts(None));
    for f in m.decls.ids() {
        assert!(with.bodies[f] == without.bodies[f], "{}: @{} differs from a build without a store\n{m}\n; with\n{with}\n; without\n{without}", what(), m.decls[f].name);
    }
}

#[test]
fn bodies_of_a_store_are_those_of_a_build_without_one() {
    let number = |name: &str, d: u64| std::env::var(name).ok().map_or(d, |s| s.parse().unwrap());
    let (first, count) = (number("DREAM_FUZZ_FROM", 0), number("DREAM_FUZZ", 150));
    let kept = Kept::default();
    let many = Campaign { config: Some(Config { functions: 14, statements: 5, long_signatures: true, ..Config::default() }), ..Campaign::new(first, count / 2) };
    for c in [Campaign::new(first, count), Campaign::native(first, count), Campaign::edges(first, count / 4), Campaign::rings(first, count / 2), many] {
        dream_base::par::par_for(c.count as usize, 1, |i| {
            let seed = first + i as u64;
            let mut m = c.case(seed).module;
            let mut r = Rng(seed);
            if r.below(3) > 0 {
                placed(&mut m, &mut r);
            }
            if r.below(3) > 0 {
                (0..m.decls.len()).for_each(|f| attributed(&mut m, FuncId(f as u32), |a| a.inline = Inline::Never));
            }
            for k in 0..6 {
                let new = if k == 0 { m.clone() } else { edited(&m, &mut r) };
                if verify::module(&new).is_ok() {
                    let (small, traps_return) = (r.below(5) == 0, r.below(5) == 0);
                    same_with_and_without(&new, |bodies| Opts { small, traps_return, verify: false, bodies, ..Opts::default() }, &kept, || format!("seed {seed}, edit {k}"));
                }
            }
        });
    }
    let (found, asked) = (kept.found.load(Ordering::Relaxed), kept.asked.load(Ordering::Relaxed));
    assert!(found * 4 > asked, "only {found} of {asked} bodies were taken from the store");
    assert!(found < asked);
}

#[test]
fn what_a_table_of_functions_holds_is_part_of_the_question() {
    let table = |first: &str, second: &str, k: i64| {
        parse_module(&format!(
            "sig 0 (i64) -> i64\nglobal $table align 8 x{} reloc 0 @{first}+0 reloc 8 @{second}+0\n\
             func @one(v0: i64) -> i64 noinline {{\nb0:\n  v1 = iconst.i64 {k}\n  v2 = mul v0, v1\n  ret v2\n}}\n\
             func @two(v0: i64) -> i64 noinline {{\nb0:\n  v1 = iconst.i64 5\n  v2 = xor v0, v1\n  ret v2\n}}\n\
             func @main(v0: i64) -> i64 export {{\nb0:\n  v1 = global $table+0\n  v2 = iconst.i64 0\n  jump b1(v2, v0)\nb1(v3: i64, v4: i64):\n  v5 = iconst.i64 8\n  v6 = mul v3, v5\n  v7 = add v1, v6\n  v8 = load.i64 v7 + 0 align 8\n  v9 = call v8:sig0(v4)\n  v10 = iconst.i64 1\n  v11 = add v3, v10\n  v12 = iconst.i64 2\n  v13 = cmp.slt v11, v12\n  br v13, b1(v11, v9), b2\nb2:\n  ret v9\n}}\n",
            "0".repeat(32)
        )).unwrap()
    };
    let kept = Kept::default();
    for (k, m) in [table("one", "two", 3), table("two", "one", 3), table("one", "one", 3), table("one", "two", 7), table("one", "two", 3)].iter().enumerate() {
        same_with_and_without(m, |bodies| Opts { verify: false, bodies, ..Opts::default() }, &kept, || format!("table {k}"));
    }
    let found = kept.found.load(Ordering::Relaxed);
    assert!(found >= 3, "{found}");
}

#[test]
fn what_is_copied_follows_the_size_of_the_callee_and_how_often_it_is_called() {
    let module = |size: usize, others: usize, attributes: &str, entry: bool| {
        let steps: String = (0..size).map(|k| 2 * k + 2).map(|b| format!("  v{} = mul v{b}, v{b}\n  v{} = xor v{}, v{b}\n", b + 1, b + 2, b + 1)).collect();
        let calls: String = (0..others).map(|k| format!("  v{} = call @step(v{k}, v0)\n", k + 1)).collect();
        let last = 2 * size + 2;
        parse_module(&format!(
            "func @step(v0: i64, v1: i64) -> i64 {attributes} {{\nb0:\n  v2 = add v0, v1\n{steps}  ret v{last}\n}}\n\
             func @main(v0: i64) -> i64 export {{\nb0:\n  v1 = iconst.i64 0\n  jump b1(v1, v0)\nb1(v2: i64, v3: i64):\n  v4 = call @step(v3, v2)\n  v5 = iconst.i64 1\n  v6 = add v2, v5\n  v7 = cmp.slt v6, v0\n  br v7, b1(v6, v4), b2\nb2:\n  v8 = call @step(v4, v5)\n  ret v8\n}}\n\
             func @other(v0: i64) -> i64 export {{\nb0:\n{calls}  ret v{others}\n}}\n{}",
            if entry { "entry @step\n" } else { "" }
        )).unwrap()
    };
    let kept = Kept::default();
    for small in [false, true] {
        for attributes in ["", "inline", "export"] {
            for size in [260, 1, 180, 4, 80, 8, 40, 16, 22] {
                for others in [0, 1, 3, 9, 30] {
                    for entry in [false, true] {
                        let what = || format!("{size} steps, {others} other calls, {attributes}, entry {entry}, small {small}");
                        same_with_and_without(&module(size, others, attributes, entry), |bodies| Opts { verify: false, small, bodies, ..Opts::default() }, &kept, what);
                    }
                }
            }
        }
    }
}

#[test]
fn who_is_done_first_in_a_circle_is_part_of_the_question() {
    let module = |first: &str, second: &str, back: &str| {
        parse_module(&format!(
            "func @{first}(v0: i64) -> i64 export {{\nb0:\n  v1 = iconst.i64 1\n  v2 = cmp.slt v0, v1\n  br v2, b1, b2\nb1:\n  ret v0\nb2:\n  v3 = sub v0, v1\n  v4 = call @{second}(v3)\n  ret v4\n}}\n\
             func @{second}(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 3\n  v2 = mul v0, v1\n  v3 = call @{back}(v2)\n  ret v3\n}}\n\
             func @leaf(v0: i64) -> i64 {{\nb0:\n  v1 = iconst.i64 5\n  v2 = xor v0, v1\n  ret v2\n}}\n"
        )).unwrap()
    };
    let circle = |back: &str| [module("a", "b", back), module("b", "a", back)];
    let all: Vec<Module> = ["a", "leaf", "b", "leaf"].into_iter().flat_map(circle).collect();
    for from in 0..all.len() {
        let kept = Kept::default();
        for k in 0..all.len() {
            let m = &all[(from + k) % all.len()];
            same_with_and_without(m, |bodies| Opts { verify: false, bodies, ..Opts::default() }, &kept, || format!("from {from}, module {k}"));
        }
    }
}

#[test]
fn laws_of_a_function_are_part_of_the_question() {
    const LAWFUL: &str = include_str!("passes/pipeline/lawful-calls.ir");
    let kept = Kept::default();
    let changes = [("", ""), (" law associative alike", ""), (" law commutative alike", ""), (" law left_identity alike", ""), ("left_identity alike law identity 0", "left_identity alike law identity 1"), ("undoes alike 2", "undoes alike 9"), ("law name 2", "law name 9"), ("associative alike", "associative"), (" law left_identity law identity 0", "")];
    for (k, (from, to)) in changes.iter().chain(&changes).enumerate() {
        assert!(LAWFUL.contains(from), "{from}");
        let m = parse_module(&LAWFUL.replace(from, to)).unwrap();
        same_with_and_without(&m, |bodies| Opts { verify: false, bodies, ..Opts::default() }, &kept, || format!("change {k}"));
    }
    assert!(kept.found.load(Ordering::Relaxed) > 0);
}

#[test]
fn what_is_known_of_a_callee_that_stays_a_call_is_part_of_the_question() {
    let module = |flags: &str| {
        parse_module(&format!(
            "func @read(v0: ptr) -> i64 noinline {{\nb0:\n  v1 = load.i64 v0 + 0 align 8{flags}\n  ret v1\n}}\n\
             func @main(v0: ptr) -> i64 export {{\nb0:\n  v1 = call @read(v0)\n  v2 = load.i64 v0 + 8 align 8\n  v3 = call @read(v0)\n  v4 = load.i64 v0 + 8 align 8\n  v5 = add v2, v4\n  ret v5\n}}\n"
        ))
        .unwrap()
    };
    let kept = Kept::default();
    for flags in ["", " volatile", "", " volatile"] {
        same_with_and_without(&module(flags), |bodies| Opts { verify: false, bodies, ..Opts::default() }, &kept, || format!("read{flags}"));
    }
}
