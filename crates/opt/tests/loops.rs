use dream_cpu::Cpu;
use dream_interp::diff::check_transform;
use dream_interp::fuzz::Case;
use dream_interp::{Limits, Machine, NoHost, Outcome, Val};
use dream_ir::{FuncId, Function, Module, Type, parse, print, verify};
use std::sync::atomic::{AtomicUsize, Ordering};

const THREADS: usize = 4;
const CHUNKS: usize = 8;
const SEEDS: u64 = 400;

struct Rng(u64);
impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5851_f42d_4c95_7f2d)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ z >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: usize) -> usize {
        ((self.next() as u128 * n as u128) >> 64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick(&mut self, v: &[i32]) -> i32 {
        v[self.below(v.len())]
    }
}

type Snapshot = (Outcome, Vec<Vec<u8>>);

fn fill(r: &mut Rng, bytes: usize, style: usize) -> Vec<u8> {
    let mut b = vec![0u8; bytes];
    for w in b.chunks_mut(8) {
        let v = match style {
            0 => (r.next() as i64 >> 50).to_le_bytes(),
            1 => ((r.below(200) as i64 - 100) as i32 as u32 as u64 | (r.below(9) as u64) << 32).to_le_bytes(),
            2 => (1.0f64 + r.below(100) as f64).to_le_bytes(),
            3 => r.next().to_le_bytes(),
            4 => {
                let (a, c) = (r.below(16) as f32, r.below(16) as f32);
                (a.to_bits() as u64 | (c.to_bits() as u64) << 32).to_le_bytes()
            }
            _ => (r.next() & 0x7f7f_7f7f_7f7f_7f7f).to_le_bytes(),
        };
        let n = w.len();
        w.copy_from_slice(&v[..n]);
    }
    b
}

const COUNTS: &[i32] = &[0, 1, 2, 3, 5, 8, 10, 11, 16, 17, 31, 32, 33, 63, 64, 65, 100, 130];
const LONG_COUNTS: &[i32] = &[0, 1, 2, 130, 255, 256, 257, 258, 300, 383, 384, 385, 389, 500];

fn run(m: &Module, name: &str, seed: u64, counts: &[i32]) -> Snapshot {
    let mut r = Rng::new(seed);
    let id = m.find(name).unwrap();
    let mut k = Machine::with(m, Limits { fuel: 4_000_000, memory: 64 << 20, depth: 100, ..Limits::default() }, Box::new(NoHost)).unwrap();
    let style = r.below(6);
    let mut buffers = vec![];
    let mut args = vec![];
    let n = r.pick(counts) as i64;
    let sig = &m.decls[id].sig;
    for p in &sig.params {
        args.push(match p.ty {
            Type::PTR => {
                let mut data = fill(&mut r, 2048, style);
                if p.deref == 24 {
                    let heap = k.buffer(&fill(&mut r, 4096, style), 8).unwrap();
                    data.truncate(24);
                    let cap = r.below(200) as u64;
                    data[8..16].copy_from_slice(&(r.below(cap as usize + 1) as u64).to_le_bytes());
                    data[16..24].copy_from_slice(&cap.to_le_bytes());
                    let hdr = k.buffer(&data, 32).unwrap();
                    k.mem.poke_ptr(hdr.w[0], &heap).unwrap();
                    buffers.push((heap, 4096));
                    buffers.push((hdr, 24));
                    args.push(hdr);
                    continue;
                }
                let v = k.buffer(&data, 32).unwrap();
                buffers.push((v, 2048));
                v
            }
            Type::I64 => Val::i64(if r.chance(75) { n } else { (n + r.below(9) as i64 - 4).max(0) }),
            Type::I32 => Val::i32(r.below(100) as i32 - 50),
            Type::I16 => Val::i16(r.next() as i16),
            Type::I8 => Val::i8(r.next() as i8 & 0x7f),
            Type::B1 => Val::b1(r.chance(50)),
            Type::F32 => Val::f32(r.below(7) as f32),
            Type::F64 => Val::f64(r.below(7) as f64),
            t => panic!("no argument generator for {t:?}"),
        });
    }
    let o = k.call(id, &args);
    let mem = buffers.iter().map(|(p, n)| k.read(*p, *n).unwrap().0).collect();
    (o, mem)
}

fn check(name: &str, text: &str, pass: &dyn Fn(&mut Function, &Module)) {
    let before = parse::parse_module(text).unwrap_or_else(|e| panic!("{name}: {e}"));
    verify::module(&before).unwrap_or_else(|e| panic!("{name}: {e}"));
    let mut after = before.clone();
    for id in before.bodies.ids() {
        let Some(mut f) = after.bodies[id].take() else { continue };
        pass(&mut f, &before);
        f.compact();
        verify::function(&before, &f).unwrap_or_else(|e| panic!("{name}: @{}: {e}\n{}", before.decls[id].name, print::function(Some(&before), &before.decls[id].name, &f)));
        after.bodies[id] = Some(f);
    }
    let ids: Vec<_> = before.bodies.ids().collect();
    let next = AtomicUsize::new(0);
    let useful: Vec<AtomicUsize> = ids.iter().map(|_| AtomicUsize::new(0)).collect();
    std::thread::scope(|scope| {
        for _ in 0..THREADS {
            scope.spawn(|| {
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&id) = ids.get(k / CHUNKS) else { break };
                    let part = (k % CHUNKS) as u64;
                    let n = compare(name, &before, &after, id, part * SEEDS / CHUNKS as u64..(part + 1) * SEEDS / CHUNKS as u64);
                    useful[k / CHUNKS].fetch_add(n, Ordering::Relaxed);
                }
            });
        }
    });
    for (id, n) in ids.iter().zip(&useful) {
        let n = n.load(Ordering::Relaxed);
        assert!(n > 40, "{name}: @{}: only {n} runs were defined", before.decls[*id].name);
    }
}

fn compare(name: &str, before: &Module, after: &Module, id: FuncId, seeds: std::ops::Range<u64>) -> usize {
    let func = &before.decls[id].name;
    let counts = if ["records.ir", "long.ir"].contains(&name) { LONG_COUNTS } else { COUNTS };
    let mut useful = 0;
    for seed in seeds {
        let (a, am) = run(before, func, seed, counts);
        if matches!(a, Outcome::UndefinedBehaviour(_) | Outcome::OutOfFuel) {
            continue;
        }
        useful += 1;
        let (b, bm) = run(after, func, seed, counts);
        let same = match (&a, &b) {
            (Outcome::Returned(x), Outcome::Returned(y)) => x.len() == y.len() && x.iter().zip(y).all(|(x, y)| x.w == y.w || x.ty.is_float() && f64::from_bits(x.w[0]).is_nan() && f64::from_bits(y.w[0]).is_nan()),
            (Outcome::Trapped(x, _), Outcome::Trapped(y, _)) => x == y,
            _ => a == b,
        };
        let traps = matches!(a, Outcome::Trapped(..));
        if !same || !traps && am != bm {
            let show = |m: &Module| print::function(Some(m), func, m.bodies[id].as_ref().unwrap());
            panic!("{name}: @{func} seed {seed}: {a:?} became {b:?}, memory equal: {}\n{}\n{}", am == bm, show(before), show(after));
        }
    }
    useful
}

fn all_files(pass: &dyn Fn(&mut Function, &Module)) {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/loops");
    let mut files: Vec<_> = std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "ir")).collect();
    files.sort();
    for p in files {
        check(p.file_name().unwrap().to_str().unwrap(), &std::fs::read_to_string(&p).unwrap(), pass);
    }
}

#[test]
fn canonical_form_preserves_behaviour() {
    all_files(&|f, _| {
        dream_opt::loops::canon::run(f, &mut Default::default());
    });
}

#[test]
fn early_passes_preserve_behaviour() {
    all_files(&|f, m| {
        dream_opt::loops::early(f, &mut Default::default(), m);
    });
}

#[test]
fn full_pipeline_preserves_behaviour() {
    all_files(&|f, m| {
        dream_opt::loops::optimize(f, m);
    });
}

#[test]
fn full_pipeline_for_arm_preserves_behaviour() {
    let cpu = dream_cpu::Cpu::named(dream_cpu::APPLE_M1).unwrap();
    all_files(&|f, m| {
        dream_opt::loops::optimize_for(f, m, cpu);
    });
}

#[test]
fn full_pipeline_run_twice_preserves_behaviour() {
    all_files(&|f, m| {
        dream_opt::loops::optimize(f, m);
        f.compact();
        dream_opt::loops::optimize(f, m);
    });
}

#[test]
fn loops_for_wide_vectors_and_masks_preserve_behaviour() {
    let cpu = Cpu::named("znver5").unwrap();
    all_files(&|f, m| {
        dream_opt::loops::optimize_for(f, m, cpu);
    });
}

#[test]
fn a_loop_over_several_lists_ends_with_the_shortest() {
    all_files(&|f, _| {
        let known = &mut Default::default();
        dream_opt::loops::canon::run(f, known);
        dream_opt::loops::ends::run(f, known);
    });
    let m = parse::parse_module(include_str!("loops/ends.ir")).unwrap();
    for (name, ends, vectors) in [("two_lists", 1, true), ("three_lists", 1, true), ("with_a_sign", 1, true), ("ends_that_differ", 2, false), ("found_before_both_ends", 2, false), ("writes_before_it_asks", 2, false)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        let mut known = Default::default();
        dream_opt::loops::canon::run(&mut f, &mut known);
        dream_opt::loops::ends::run(&mut f, &mut known);
        let nest = known.nest(&f);
        let exits: Vec<usize> = nest.shape.iter().flatten().map(|s| s.exits.len()).collect();
        assert_eq!(exits, [ends], "@{name}:\n{}", print::function(Some(&m), name, &f));
        dream_opt::loops::optimize(&mut f, &m);
        let has = f.values.iter().any(|v| v.ty.is_vector());
        assert!(has || !vectors, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn masks_cover_what_is_left_of_a_loop() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    for name in ["apart", "in_place", "picked"] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("znver5").unwrap());
        f.compact();
        let has = |g: &dyn Fn(&dream_ir::Inst) -> bool| f.insts.iter().any(|i| g(&i.op));
        let wide = f.values.iter().any(|v| v.ty.bytes() == 64);
        let masked = has(&|i| matches!(i, dream_ir::Inst::MaskStore(..))) && has(&|i| matches!(i, dream_ir::Inst::MaskLoad(..)));
        assert!(wide && masked, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn what_is_left_of_a_loop_that_only_reads_is_read_by_a_mask_with_avx2() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    for (name, wanted) in [("pushed", true), ("in_place", false)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("x86-64-v3").unwrap());
        f.compact();
        let masked = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::MaskLoad(..)));
        let written = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::MaskStore(..)));
        assert!(masked == wanted && !written, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn bytes_are_taken_256_at_a_time_unless_they_depend_on_nearer_ones() {
    let m = parse::parse_module(include_str!("loops/long.ir")).unwrap();
    for (name, want) in [("any_of_the_bits", 256), ("a_hundred_and_ninety_two_apart", 128)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("znver5").unwrap());
        f.compact();
        let loaded = |b: &dream_ir::BlockData| b.insts.iter().map(|i| if let dream_ir::Inst::Load(t, ..) = f.insts[*i].op { t.bytes() } else { 0 }).sum::<u32>();
        assert_eq!(f.blocks.iter().map(loaded).max(), Some(want), "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn counters_of_which_one_moves_are_bits_of_a_mask() {
    let m = parse::parse_module(include_str!("loops/classes.ir")).unwrap();
    for (cpu, lanes) in [("x86-64-v3", 32), ("znver5", 64)] {
        let mut f = m.bodies[m.find("one_of_four").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        let all = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Un(dream_ir::UnOp::MoveMask, x) if f.ty(x).lanes() == lanes)).count();
        let wide = f.values.iter().any(|v| v.ty.is_vector() && v.ty.scalar() == Type::I64);
        assert!(all >= 4 && !wide, "{cpu}: {all}\n{}", print::function(Some(&m), "one_of_four", &f));
    }
}

#[test]
fn narrow_results_are_computed_in_narrow_lanes() {
    let fills = parse::parse_module(include_str!("loops/low-bits.ir")).unwrap();
    let m = parse::parse_module(include_str!("loops/narrow.ir")).unwrap();
    let fills = ["fill_with_the_counter", "fill_with_a_shifted_counter"].map(|name| (&fills, fills.find(name).unwrap()));
    for (m, id) in m.bodies.ids().map(|id| (&m, id)).chain(fills) {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize(&mut f, m);
        f.compact();
        let wide = |ty: Type| ty.is_vector() && ty.is_int() && ty.scalar_bits() > 16;
        let vectors = f.values.iter().filter(|v| v.ty.is_vector()).count();
        assert!(vectors > 0 && !f.values.iter().any(|v| wide(v.ty)), "@{name}:\n{}", print::function(Some(m), name, &f));
    }
}

#[test]
fn long_loops_that_look_for_a_record_are_vectorized() {
    let m = parse::parse_module(include_str!("loops/records.ir")).unwrap();
    for (name, wanted) in [("argmin", true), ("running_max", true), ("running_count", true), ("farthest", true), ("overwritten", false), ("shifted", false), ("largest", true), ("smallest", true), ("place_of_the_largest", true), ("largest_or_not_a_number", false), ("last_lowest", true), ("first_highest_word", true), ("last_highest_byte", true)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        assert_eq!(f.values.iter().any(|v| v.ty.is_vector()), wanted, "@{name}:\n{}", print::function(Some(&m), name, &f));
        let folds = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Reduce(op, _) if !matches!(op, dream_ir::RedOp::Or | dream_ir::RedOp::And))).count();
        assert!(folds > 0 || !(name.contains("lowest") || name.contains("highest")), "@{name}: a block that holds a record is gone through one by one");
    }
}

#[test]
fn a_loop_that_asks_whose_turn_it_is_is_written_out_for_each() {
    let m = parse::parse_module(include_str!("loops/in-turn.ir")).unwrap();
    for (name, most) in [("every_other", 2), ("a_step_of_its_own_for_each_of_four", 4)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let loads = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Load(..))).count();
        let asks = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Bin(dream_ir::BinOp::And, _, k) if matches!(f.as_iconst(k), Some(1 | 3)))).count();
        assert!(loads > most && asks < 2, "@{name}: {loads} turns ask {asks} times\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn what_a_view_holds_and_what_is_read_beside_it_make_vectors_safe() {
    let m = parse::parse_module(include_str!("loops/views.ir")).unwrap();
    for (name, wanted) in [("columns", true), ("between_two_others", true), ("after_both_others", false)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        assert_eq!(f.values.iter().any(|v| v.ty.is_vector()), wanted, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn rows_of_a_nest_are_computed_side_by_side() {
    let m = parse::parse_module(include_str!("loops/outer.ir")).unwrap();
    for (name, wanted) in [("row_sums", true), ("column_sums", true), ("quotients", true), ("smaller_ones", true), ("overlapping_rows", false), ("turned", true), ("met", false), ("told_apart_when_it_runs", true), ("rows_of_a_loaded_size", true)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let stored = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector()));
        assert_eq!(stored, wanted, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn sums_in_order_and_checked_products_have_vectors() {
    let m = parse::parse_module(include_str!("loops/in-order.ir")).unwrap();
    for id in m.bodies.ids() {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("znver5").unwrap());
        f.compact();
        assert_eq!(f.values.iter().any(|v| v.ty.is_vector()), name != "seen_from_outside", "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn a_factor_that_was_narrow_is_not_asked_whether_it_is() {
    let m = parse::parse_module(include_str!("loops/in-order.ir")).unwrap();
    let name = "checked_products_of_a_narrow_factor";
    let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
    dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("znver5").unwrap());
    f.compact();
    let shifted = |x: dream_ir::Value| matches!(f.def_inst(x), Some(dream_ir::Inst::Bin(dream_ir::BinOp::Or, ..)));
    let asked: Vec<bool> = f.insts.iter().filter_map(|i| if let dream_ir::Inst::Bin(dream_ir::BinOp::LShr, x, _) = i.op { f.ty(x).is_vector().then(|| shifted(x)) } else { None }).collect();
    assert!(!asked.is_empty() && !asked.contains(&true), "{}", print::function(Some(&m), name, &f));
}

#[test]
fn conditions_shifted_into_a_number_are_the_mask_of_a_vector() {
    let m = parse::parse_module(include_str!("loops/masks.ir")).unwrap();
    for id in m.bodies.ids() {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        let masks = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Un(dream_ir::UnOp::MoveMask, _))).count();
        assert_eq!(masks > 0, name != "a_bit_that_is_added_up", "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn places_and_sums_of_64_bits_are_worked_on_in_vectors() {
    let m = parse::parse_module(include_str!("loops/numbers.ir")).unwrap();
    for id in m.bodies.ids() {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let made = |what: &dyn Fn(&dream_ir::Inst) -> bool| f.insts.iter().filter(|i| what(&i.op)).count();
        let wide = |v: dream_ir::Value| f.ty(v).is_vector();
        let found = match &name[..] {
            "place_times_value" => made(&|i| matches!(i, dream_ir::Inst::Bin(dream_ir::BinOp::Mul, a, _) if wide(*a))),
            "signed_total" => made(&|i| matches!(i, dream_ir::Inst::Un(dream_ir::UnOp::Clz, _))),
            "any_and_all" => made(&|i| matches!(i, dream_ir::Inst::Un(dream_ir::UnOp::MoveMask, _))),
            _ => made(&|i| matches!(i, dream_ir::Inst::Cast(dream_ir::CastOp::SiToFp | dream_ir::CastOp::UiToFp, _, a) if wide(*a) && f.ty(*a).scalar_bytes() == 4)),
        };
        assert!(found > 0, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn members_of_records_are_taken_apart_and_joined_in_vectors() {
    let m = parse::parse_module(include_str!("loops/members.ir")).unwrap();
    for id in m.bodies.ids() {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let shuffles = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Shuffle(..))).count();
        let stores = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector())).count();
        assert!(stores > 0 && shuffles <= 7 * stores, "@{name}: {shuffles} shuffles for {stores} stores\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn a_short_rest_is_a_vector_that_overlaps_the_last_one() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    for (name, wanted) in [("apart", true), ("in_place", false), ("picked", true)] {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let once = f.blocks.iter().any(|b| {
            matches!(b.term, dream_ir::Term::Jump(_) | dream_ir::Term::Ret(_)) && b.insts.iter().any(|i| matches!(f.insts[*i].op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector()))
        });
        assert_eq!(once, wanted, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn vectors_are_not_wider_than_a_loop_is_long() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    for name in ["at_most_sixteen", "between_one_and_sixteen", "sixteen_or_a_tested_length"] {
        assert_eq!(most_lanes(&m, name), Some(16), "{name}");
    }
}

#[test]
fn a_search_that_ends_within_a_few_turns_has_no_vectors() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    assert_eq!(most_lanes(&m, "a_search_of_at_most_31"), None);
}

#[test]
fn a_loop_that_a_counter_ends_after_two_turns_has_no_vectors() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    assert_eq!(most_lanes(&m, "twelve_bits_of_each"), None);
}

#[test]
fn what_is_written_side_by_side_fits_into_the_registers() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    let f = optimized(&m, "numbers_beside_their_places");
    let is_wide = |i: &dream_ir::Inst| matches!(i, dream_ir::Inst::Store(v, ..) if f.ty(*v).is_vector());
    let most = f.blocks.iter().map(|b| b.insts.iter().filter(|i| is_wide(&f.insts[**i].op)).count()).max().unwrap();
    assert!((1..=8).contains(&most), "{}", print::function(Some(&m), "numbers_beside_their_places", &f));
}

fn most_lanes(m: &Module, name: &str) -> Option<u32> {
    optimized(m, name).values.iter().filter(|v| v.ty.is_vector()).map(|v| v.ty.lanes()).max()
}

fn optimized(m: &Module, name: &str) -> Function {
    let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
    dream_opt::loops::optimize(&mut f, m);
    f.compact();
    f
}

#[test]
fn columns_with_a_checked_distance_are_vectorized() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    let f = optimized(&m, "columns");
    let stores = f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector())).count();
    assert!(stores >= 2, "{}", print::function(Some(&m), "columns", &f));
}

#[test]
fn five_written_and_three_read_columns_are_told_apart() {
    let m = parse::parse_module(include_str!("loops/short.ir")).unwrap();
    let f = optimized(&m, "eight_columns");
    let stores = f.blocks.iter().flat_map(|b| &b.insts).filter(|i| matches!(f.insts[**i].op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector())).count();
    assert!(stores >= 5, "{}", print::function(Some(&m), "eight_columns", &f));
}

#[test]
fn a_nest_of_short_loops_becomes_straight_code() {
    let m = parse::parse_module(include_str!("loops/nests.ir")).unwrap();
    let f = optimized(&m, "product_of_three");
    assert!(f.blocks.iter().all(|b| matches!(b.term, dream_ir::Term::Jump(_) | dream_ir::Term::Ret(_))), "{}", print::function(Some(&m), "product_of_three", &f));
}

#[test]
fn elements_found_by_a_checked_index_are_loaded_after_the_check() {
    let m = parse::parse_module(include_str!("loops/tables.ir")).unwrap();
    for (name, wanted) in [("gather", true), ("translate", true), ("looked_up_and_counted", true), ("unpacked", true), ("decides_on_a_looked_up_value", false)] {
        let f = optimized(&m, name);
        let vectors = f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(f.insts[*i].op, dream_ir::Inst::Store(v, ..) if f.ty(v).is_vector()));
        assert_eq!(vectors, wanted, "@{name}:\n{}", print::function(Some(&m), name, &f));
    }
}

#[test]
fn a_load_that_decides_whether_a_loop_goes_on_is_not_done_ahead() {
    let module = parse::parse_module(include_str!("loops/decides.ir")).unwrap();
    for name in ["checked", "left"] {
        let case = Case { entry: module.find(name).unwrap(), module: module.clone(), mem: vec![0; 64] };
        check_transform(&case, &|m| _ = dream_opt::optimize(m, &Default::default())).unwrap();
        check_transform(&case, &|m| {
            let before = m.clone();
            m.bodies.iter_mut().flatten().for_each(|f| _ = dream_opt::loops::optimize(f, &before));
        })
        .unwrap();
    }
}

#[test]
fn what_is_added_only_sometimes_is_kept_where_it_is_added() {
    let m = parse::parse_module(include_str!("loops/long.ir")).unwrap();
    let f = optimized(&m, "even_elements");
    let has = |g: &dyn Fn(&dream_ir::Inst) -> bool| f.insts.iter().any(|i| g(&i.op));
    let turned = has(&|i| matches!(i, dream_ir::Inst::Bin(dream_ir::BinOp::AndNot, ..) | dream_ir::Inst::Un(dream_ir::UnOp::Not, _)));
    let equal = has(&|i| matches!(i, dream_ir::Inst::Cmp(dream_ir::Cc::Eq, a, _) if f.ty(*a).is_vector()));
    assert!(equal && !turned, "{}", print::function(Some(&m), "even_elements", &f));
}

#[test]
fn a_condition_that_is_collected_is_a_vector_of_masks() {
    let m = parse::parse_module(include_str!("loops/flags.ir")).unwrap();
    for name in ["any_or_all", "one_of_sixteen"] {
        assert!(most_lanes(&m, name) >= Some(4), "@{name}:\n{}", print::function(Some(&m), name, &optimized(&m, name)));
    }
}

#[test]
fn a_counter_does_not_keep_a_loop_from_being_unrolled() {
    let text = "func @highest(v0: ptr, v1: i64, v2: f32) -> f32 {
b0:
  v3 = iconst.i64 0
  jump b1(v3, v2)
b1(v4: i64, v5: f32):
  v6 = addr v0 + v4 * 4 + 0
  v7 = load.f32 v6 + 0 align 4
  v8 = fcmp.olt v5, v7
  br v8, b2, b3(v5)
b2:
  jump b3(v7)
b3(v9: f32):
  v10 = iconst.i64 1
  v11 = add v4, v10
  v12 = cmp.ult v11, v1
  br v12, b1(v11, v9), b4
b4:
  ret v9
}
";
    let m = parse::parse_module(text).unwrap_or_else(|e| panic!("{e}"));
    for cpu in ["x86-64-v3", "znver5"] {
        let mut f = m.bodies[m.find("highest").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        let single = f.insts.iter().filter(|i| matches!(i.op, dream_ir::Inst::Load(Type::F32, ..))).count();
        assert!(single >= 4, "{cpu}: {single} loads\n{}", print::function(Some(&m), "highest", &f));
    }
}

#[test]
fn products_of_16_bits_are_computed_in_lanes_of_16_bits() {
    use dream_ir::{BinOp, Inst};
    let m = parse::parse_module(include_str!("loops/products.ir")).unwrap();
    for cpu in ["x86-64-v3", "znver5"] {
        for id in m.bodies.ids() {
            let name = &m.decls[id].name;
            let mut f = m.bodies[id].clone().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
            f.compact();
            let has = |op: BinOp, ty: Type| f.insts.iter().any(|i| matches!(i.op, Inst::Bin(o, a, _) if o == op && f.ty(a).is_vector() && f.ty(a).scalar() == ty));
            let stored = name.ends_with("signed_products") && !name.starts_with("sum") || name == "shifted_products";
            let narrow = if stored { cpu != "znver5" } else { !name.contains("unsigned") && !name.ends_with("large") };
            let high = if name == "unsigned_products" { BinOp::UMulHi } else { BinOp::SMulHi };
            assert_eq!((has(high, Type::I16), has(BinOp::Mul, Type::I32)), (narrow, !narrow), "@{name} for {cpu}:\n{}", print::function(Some(&m), name, &f));
        }
    }
}

#[test]
fn numbers_of_64_bits_in_a_nest_become_floats_in_one_instruction_where_the_processor_can() {
    let m = parse::parse_module(include_str!("loops/converted.ir")).unwrap();
    for (cpu, wanted) in [("znver5", true), ("x86-64-v3", false), ("apple-m1", true)] {
        let mut f = m.bodies[m.find("rows").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        let converted = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Cast(dream_ir::CastOp::UiToFp, t, _) if t.is_vector()));
        assert_eq!(converted, wanted, "{cpu}:\n{}", print::function(Some(&m), "rows", &f));
        assert!(f.values.iter().any(|v| v.ty.is_vector()));
    }
}

#[test]
fn rows_of_three_are_taken_apart_where_one_instruction_does_it() {
    let m = parse::parse_module(include_str!("loops/turned.ir")).unwrap();
    for cpu in ["apple-m1", "armv8-a"] {
        let mut f = m.bodies[m.find("turned").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        let count = |what: fn(&dream_ir::Inst) -> bool| f.insts.iter().filter(|i| what(&i.op)).count();
        let loads = count(|i| matches!(i, dream_ir::Inst::Load(t, ..) if t.is_vector()));
        let stores = count(|i| matches!(i, dream_ir::Inst::Store(_, _, _, m) if m.align_log2 == 2)) - 3;
        assert!(loads > 0 && loads == stores, "{loads} loads and {stores} stores for {cpu}:\n{}", print::function(Some(&m), "turned", &f));
    }
}

#[test]
fn a_small_dividend_needs_one_product_and_a_mask_stays_a_mask() {
    use dream_ir::{BinOp, CastOp, Inst};
    let m = parse::parse_module(include_str!("loops/thirds.ir")).unwrap();
    let lanes = |name: &str, cpu: &str, what: fn(&Inst) -> bool| {
        let mut f = m.bodies[m.find(name).unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        f.insts.iter().filter(|i| i.first.is_some() && f.ty(i.first).is_vector() && what(&i.op)).count()
    };
    for cpu in ["x86-64-v3", "znver5"] {
        assert!(lanes("third_of_three", cpu, |i| matches!(i, Inst::Bin(BinOp::UMulHi, ..))) > 0, "{cpu}");
        assert_eq!(lanes("third_of_three", cpu, |i| matches!(i, Inst::Bin(BinOp::LShr, ..))), 0, "{cpu}");
    }
    assert_eq!(lanes("order_of_two", "znver5", |i| matches!(i, Inst::Cast(CastOp::Bitcast, ..))), 0);
}

#[test]
fn a_loop_of_few_turns_stays_as_it_is() {
    let m = parse::parse_module(include_str!("loops/few.ir")).unwrap();
    for cpu in ["x86-64-v3", "znver5"] {
        let mut f = m.bodies[m.find("what_is_left_of_eight").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        assert!(!f.values.iter().any(|v| v.ty.is_vector()), "{cpu}:\n{}", print::function(Some(&m), "what_is_left_of_eight", &f));
    }
}

#[test]
fn a_place_becomes_a_number_without_a_narrower_counter_where_the_machine_can() {
    use dream_ir::{CastOp, Inst, Type};
    let m = parse::parse_module(include_str!("loops/few.ir")).unwrap();
    let sources = |cpu: &str| {
        let mut f = m.bodies[m.find("places_times_k").unwrap()].clone().unwrap();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
        f.compact();
        let found: Vec<Type> = f.insts.iter().filter_map(|i| if let Inst::Cast(CastOp::UiToFp | CastOp::SiToFp, to, x) = i.op { to.is_vector().then(|| f.ty(x).scalar()) } else { None }).collect();
        found
    };
    let (narrow, wide) = (sources("x86-64-v3"), sources("znver5"));
    assert!(narrow.contains(&Type::I32), "{narrow:?}");
    assert!(!wide.is_empty() && wide.iter().all(|t| *t == Type::I64), "{wide:?}");
}

#[test]
fn arms_of_a_match_are_computed_side_by_side() {
    let m = parse::parse_module(include_str!("loops/arms.ir")).unwrap();
    for cpu in ["x86-64-v3", "znver5"] {
        for id in m.bodies.ids() {
            let name = &m.decls[id].name;
            let mut f = m.bodies[id].clone().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
            f.compact();
            let chosen = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Select(c, ..) if f.ty(c).is_vector()));
            assert!(chosen, "@{name} for {cpu}:\n{}", print::function(Some(&m), name, &f));
        }
    }
}

#[test]
fn a_field_is_read_with_its_word_only_where_the_whole_word_is_readable() {
    let text = |readable: u32| format!("func @f(v0: ptr readonly nonnull deref {readable}) -> i32 {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 64
  v4 = iconst.i32 0
  jump b1(v1, v4)
b1(v5: i64, v6: i32):
  v7 = addr v0 + v5 * 12 + 0
  v8 = load.i8 v7 + 0 align 1
  v9 = zext.i32 v8
  v10 = xor v6, v9
  v11 = add v5, v2
  v12 = cmp.ult v11, v3
  br v12, b1(v11, v10), b2
b2:
  ret v10
}}
");
    for (readable, whole) in [(12 * 63 + 1, false), (12 * 63 + 3, false), (12 * 63 + 4, true)] {
        let m = parse::parse_module(&text(readable)).unwrap();
        let mut f = m.bodies.iter().flatten().next().unwrap().clone();
        dream_opt::loops::optimize_for(&mut f, &m, Cpu::named("znver5").unwrap());
        f.compact();
        let words = f.insts.iter().any(|i| matches!(i.op, dream_ir::Inst::Load(ty, ..) if ty.scalar_bytes() == 4));
        assert_eq!(words, whole, "{readable} bytes are readable:\n{}", print::function(Some(&m), "f", &f));
    }
}

#[test]
fn a_place_that_moves_by_a_rate_is_checked_once_before_the_loop() {
    use dream_ir::{Inst, Term};
    let m = parse::parse_module(include_str!("loops/fixed.ir")).unwrap();
    for cpu in ["x86-64-v3", "znver5"] {
        for id in m.bodies.ids() {
            let name = &m.decls[id].name;
            let mut f = m.bodies[id].clone().unwrap();
            dream_opt::loops::optimize_for(&mut f, &m, Cpu::named(cpu).unwrap());
            f.compact();
            let shown = || print::function(Some(&m), name, &f);
            let vectors = f.insts.iter().any(|i| matches!(i.op, Inst::Store(..)) && f.values.iter().any(|v| v.ty.is_vector()));
            let quick = f.blocks.iter().filter(|b| !b.cold && matches!(b.term, Term::Br { .. })).any(|b| b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Load(..))) && !b.insts.iter().any(|i| matches!(f.insts[*i].op, Inst::Check(..))));
            assert!(quick, "@{name} for {cpu}:\n{}", shown());
            assert!(vectors || cpu == "x86-64-v3", "@{name} for {cpu}:\n{}", shown());
        }
    }
}

#[test]
fn a_step_known_at_run_time_is_looked_at_once_before_the_loop() {
    use dream_ir::cfg::{Cfg, Loops};
    use dream_ir::{BinOp, Inst};
    let m = parse::parse_module(include_str!("loops/climbs.ir")).unwrap();
    for id in m.bodies.ids() {
        let name = &m.decls[id].name;
        let mut f = m.bodies[id].clone().unwrap();
        dream_opt::loops::optimize(&mut f, &m);
        f.compact();
        let loops = Loops::compute(&f, &Cfg::compute(&f));
        let reads = |l: &dream_ir::cfg::Loop| l.blocks.iter().flat_map(|b| &f.blocks[*b].insts).any(|i| matches!(f.insts[*i].op, Inst::Load(..)));
        let laid_out = !loops.loops.iter().any(reads) && f.insts.iter().filter(|i| matches!(i.op, Inst::Check(..) | Inst::Ck(..))).count() == 1;
        let quick = |spoils: fn(&Inst) -> bool| {
            laid_out || loops.loops.iter().any(|l| {
                let ops = || l.blocks.iter().flat_map(|b| &f.blocks[*b].insts).map(|i| &f.insts[*i].op);
                ops().any(|op| matches!(op, Inst::Load(..))) && !ops().any(spoils)
            })
        };
        let shown = || print::function(Some(&m), name, &f);
        assert!(quick(|op| matches!(op, Inst::Check(..) | Inst::Ck(..))), "@{name} looks at each place:\n{}", shown());
        let multiplies = ["three_products", "two_places_a_turn_of_known_number"].contains(&name.as_str());
        assert!(multiplies || quick(|op| matches!(op, Inst::Check(..) | Inst::Bin(BinOp::Mul, ..))), "@{name} multiplies in each turn:\n{}", shown());
    }
}

#[test]
fn a_check_that_several_ways_through_a_loop_make_is_asked_once_before_it() {
    use dream_ir::{BinOp, Inst};
    let m = parse::parse_module(
        "\
declare @note(i64)
func @sum(v0: ptr readonly nonnull, v1: ptr readonly nonnull, v2: ptr readonly nonnull, v3: i64, v4: i64, v5: i64) -> i64 {
b0:
  v6 = iconst.i64 0
  v7 = iconst.i64 1
  jump b1(v6, v6)
b1(v10: i64, v11: i64):
  v12 = cmp.ult v10, v3
  br v12, b2, b9
b2:
  v13 = addr v0 + v10 * 1 + 0
  v14 = load.i8 v13 + 0 align 1
  switch v14 [0: b3, 1: b4, 2: b5, else b6]
b3:
  v20 = cmp.ult v5, v4
  check.bounds v20
  v21 = addr v1 + v5 * 8 + 0
  v22 = load.i64 v21 + 0 align 8
  jump b8(v22)
b4:
  v30 = cmp.ult v5, v4
  check.bounds v30
  v31 = addr v2 + v5 * 8 + 0
  v32 = load.i64 v31 + 0 align 8
  jump b8(v32)
b5:
  v40 = cmp.ult v5, v4
  check.bounds v40
  v41 = addr v1 + v5 * 8 + 8
  v42 = load.i64 v41 + 0 align 8
  jump b8(v42)
b6:
  call @note(v10)
  jump b8(v6)
b8(v50: i64):
  v51 = add v11, v50
  v52 = add v10, v7
  jump b1(v52, v51)
b9:
  ret v11
}
",
    )
    .unwrap();
    let mut f = m.bodies.iter().flatten().next().unwrap().clone();
    dream_opt::loops::optimize(&mut f, &m);
    f.compact();
    let shown = || print::function(Some(&m), "sum", &f);
    let checks = f.insts.iter().filter(|i| matches!(i.op, Inst::Check(..))).count();
    assert_eq!(checks, 3, "the loop is there once with its checks and once without:\n{}", shown());
    let joined = f.insts.iter().filter(|i| matches!(i.op, Inst::Bin(BinOp::And, ..))).count();
    assert_eq!(joined, 1, "how many turns and one place are asked for before the loop:\n{}", shown());
}

#[test]
fn what_every_arm_stores_is_stored_by_lanes() {
    let text = |other: &str| {
        format!(
            "func @main(v0: ptr) -> i64 export {{
b0:
  v1 = iconst.i64 0
  v2 = iconst.i64 1
  v3 = iconst.i64 100
  v4 = fconst.f32 0x43a00000
  v5 = fconst.f32 0x41100000
  jump b1(v1)
b1(v6: i64):
  v7 = addr v0 + v6 * 4 + 0
  v8 = load.f32 v7 + 0 align 4
  v9 = load.f32 v7 + 400 align 4
  v10 = fmul v8, v9
  v11 = fcmp.olt v10, v5
  br v11, b2, b3
b2:
  v12 = fsub v4, v8
  store v12, v7 + 0 align 4
  v13 = load.f32 v7 + 400 align 4
  v14 = fsub v4, v13
  jump b4(v14)
b3:
{other}  v15 = load.f32 v7 + 400 align 4
  jump b4(v15)
b4(v16: f32):
  store v16, v7 + 400 align 4
  v17 = add v6, v2
  v18 = cmp.ult v17, v3
  br v18, b1(v17), b5
b5:
  ret v1
}}
"
        )
    };
    for (other, wanted) in [("  store v8, v7 + 0 align 4\n", true), ("  store v10, v7 + 0 align 4\n", true), ("", false)] {
        let module = parse::parse_module(&text(other)).unwrap();
        assert_eq!(most_lanes(&module, "main").is_some(), wanted, "{other}");
        let mem = (0..1024u32).flat_map(|k| ((k * 37 % 23) as f32 * 0.75 - 4.0).to_le_bytes()).collect();
        let case = Case { entry: module.find("main").unwrap(), module, mem };
        check_transform(&case, &|m| {
            let before = m.clone();
            m.bodies.iter_mut().flatten().for_each(|f| _ = dream_opt::loops::optimize(f, &before));
        })
        .unwrap();
    }
}

#[test]
fn a_long_turn_is_not_written_twice() {
    let text = |steps: usize| {
        let steps: String = (0..steps).map(|k| format!("  v{} = fmul v{}, v{}\n  v{} = fadd v{}, v8\n", 2 * k + 11, 2 * k + 10, 2 * k + 10, 2 * k + 12, 2 * k + 11)).collect();
        let last = steps.matches(" = ").count() + 10;
        format!(
            "func @f(v0: ptr nonnull noalias, v1: i64) {{
b0:
  v2 = iconst.i64 0
  v3 = iconst.i64 1
  valid v0, v1 * 4
  v4 = cmp.ne v1, v2
  br v4, b1(v2), b2
b1(v6: i64):
  v7 = addr v0 + v6 * 4 + 0
  v8 = load.f32 v7 + 0 align 4
  v10 = fsqrt v8
{steps}  store v{last}, v7 + 0 align 4
  v{} = add v6, v3
  v{} = cmp.ult v{}, v1
  br v{}, b1(v{}), b2
b2:
  ret
}}
",
            last + 1,
            last + 2,
            last + 1,
            last + 2,
            last + 1
        )
    };
    let copies = |steps: usize| {
        let m = parse::parse_module(&text(steps)).unwrap();
        let f = optimized(&m, "f");
        let roots = f.insts.iter().filter_map(|i| match i.op {
            dream_ir::Inst::Un(dream_ir::UnOp::FSqrt, x) if f.ty(x).is_vector() => Some(f.ty(x).lanes()),
            _ => None,
        });
        let roots: Vec<u32> = roots.collect();
        roots.iter().filter(|n| Some(*n) == roots.iter().max()).count()
    };
    assert_eq!([18, 24].map(copies), [1; 2]);
}
