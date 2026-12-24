mod common;
use common::slices::{Said, generate, strictly};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const MOST_FAILURES: usize = 5;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

#[test]
fn kernels_over_slices_stay_inside_and_leave_nothing_open() {
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 3000));
    let (next, ran) = (AtomicU64::new(first), AtomicU64::new(0));
    let failed: Mutex<Vec<String>> = Mutex::new(vec![]);
    let skipped: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(s, || {
                    loop {
                        let seed = next.fetch_add(1, Relaxed);
                        if seed >= first + count || failed.lock().unwrap().len() >= MOST_FAILURES {
                            return;
                        }
                        let k = generate(seed);
                        match std::panic::catch_unwind(|| strictly(&k)).unwrap_or_else(|_| Err("panics".into())) {
                            Ok(Said::Same) => _ = ran.fetch_add(1, Relaxed),
                            Ok(Said::Skipped(why)) => *skipped.lock().unwrap().entry(why.chars().take(70).collect()).or_default() += 1,
                            Err(e) => failed.lock().unwrap().push(format!("seed {seed}: {e}")),
                        }
                    }
                })
                .unwrap();
        }
    });
    let (failed, ran) = (failed.into_inner().unwrap(), ran.into_inner());
    println!("{ran} of {count} ran; left out: {:#?}", skipped.into_inner().unwrap());
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran * 2 > count, "only {ran} of {count} kernels were run");
}

#[test]
#[ignore]
fn one_kernel_over_slices() {
    let k = generate(setting("FUZZ_FIRST", 0));
    println!("count {} group {} given {:?}\n{:#?}", k.count, k.group, k.given.chunks(4).map(|c| i32::from_le_bytes(c.try_into().unwrap())).collect::<Vec<_>>(), k.slices.iter().map(|s| (s.how, s.size, s.fields.clone(), s.len)).collect::<Vec<_>>());
    println!("{}", k.module);
    if let Ok(s) = common::slices::shader(&k) {
        println!("{}", s.ready.module);
        std::fs::write("/tmp/one.spv", s.words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()).unwrap();
    }
    match strictly(&k) {
        Ok(Said::Same) => println!("the same"),
        Ok(Said::Skipped(why)) => println!("left out: {why}"),
        Err(e) => println!("FAILS: {e}"),
    }
}

fn stays_inside(k: common::slices::Kernel) {
    match strictly(&k) {
        Ok(Said::Same) => {}
        Ok(Said::Skipped(why)) => panic!("left out: {why}"),
        Err(e) => panic!("{e}\n{}", common::slices::shader(&k).map(|s| s.ready.module.to_string()).unwrap_or_default()),
    }
}

#[test]
fn a_loop_whose_end_compares_nothing_stands_behind_a_choice() {
    use common::slices::{Use, kernel};
    let text = "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b2
b1:
  v6 = load.i32 v1 + 8 align 4
  v7 = zext.i64 v6
  v8 = load.i32 v1 + 12 align 4
  v9 = load.i32 v1 + 16 align 4
  v10 = zext.i64 v0
  v11 = addr v2 + v10 * 4 + 0
  v12 = iconst.i32 0
  v13 = iconst.i32 1
  v14 = iconst.i32 2
  jump b3(v12, v12)
b2:
  ret
b3(v15: i32, v16: i32):
  v17 = cmp.slt v15, v8
  br v17, b4, b8
b4:
  v18 = cmp.sge v9, v14
  br v18, b5(v12, v16), b7(v16)
b5(v19: i32, v20: i32):
  v21 = zext.i64 v9
  v22 = cmp.ult v21, v7
  check.bounds v22
  v23 = addr v3 + v21 * 4 + 0
  v24 = load.i32 v23 + 0 align 4
  v25 = add v20, v24
  v26 = add v19, v13
  v27 = cmp.slt v26, v14
  v28 = cmp.uge v25, v15
  v29 = and v27, v28
  br v29, b5(v26, v25), b7(v25)
b7(v30: i32):
  v31 = add v15, v13
  jump b3(v31, v30)
b8:
  store v16, v11 + 0 align 4
  ret
}
";
    let (own, all) = ([0u8; 16], [3u8; 16]);
    for turns in [0, 1, 3] {
        for place in [0, 2, 3, 4, u32::MAX] {
            stays_inside(kernel(text, 4, 4, &[(Use::Own, 4, &own), (Use::Read, 4, &all)], &[turns, place]));
        }
    }
}

fn behind(comparison: &str) -> String {
    format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b2
b1:
  v6 = load.i32 v1 + 8 align 4
  v7 = zext.i64 v6
  v8 = load.i32 v1 + 12 align 4
  v9 = load.i32 v1 + 16 align 4
  v21 = iconst.i32 7
  v22 = and v0, v21
  v10 = sub v22, v8
  v11 = zext.i64 v10
  v12 = sext.i64 v10
  v13 = zext.i64 v9
  v14 = sext.i64 v9
  v15 = {comparison}
  br v15, b3, b2
b2:
  ret
b3:
  v16 = cmp.ult v12, v7
  check.bounds v16
  v17 = addr v3 + v12 * 4 + 0
  v18 = load.i32 v17 + 0 align 4
  v19 = zext.i64 v0
  v20 = addr v2 + v19 * 4 + 0
  store v18, v20 + 0 align 4
  jump b2
}}
"
    )
}

#[test]
fn what_is_known_of_a_widened_number_is_known_of_that_widening_only() {
    use common::slices::{Use, kernel};
    let own = [0u8; 32];
    let all: Vec<u8> = (0..48).collect();
    for wide in ["v11", "v12"] {
        for other in ["v13", "v14"] {
            for cc in ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"] {
                for (from, to) in [(wide, other), (other, wide)] {
                    let text = behind(&format!("cmp.{cc} {from}, {to}"));
                    for by in [0, 4, u32::MAX - 3, 1 << 31] {
                        for limit in [0, 1, 3, 12, u32::MAX, u32::MAX - 3, i32::MAX as u32] {
                            stays_inside(kernel(&text, 8, 4, &[(Use::Own, 4, &own), (Use::Read, 4, &all)], &[by, limit]));
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn a_known_place_is_read_behind_the_test_of_the_length() {
    use common::slices::{Use, kernel};
    let own = [0u8; 32];
    for place in [0u32, 1, 3] {
        let text = format!(
            "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b2
b1:
  v6 = load.i32 v1 + 8 align 4
  v7 = zext.i64 v6
  v8 = iconst.i64 {place}
  v9 = cmp.ult v8, v7
  check.bounds v9
  v10 = load.i32 v3 + {} align 4
  v11 = zext.i64 v0
  v12 = addr v2 + v11 * 4 + 0
  store v10, v12 + 0 align 4
  jump b2
b2:
  ret
}}
",
            place * 4
        );
        for len in 0..5usize {
            stays_inside(kernel(&text, 8, 4, &[(Use::Own, 4, &own), (Use::Read, 4, &[7u8; 16][..len.min(4) * 4])], &[]));
        }
    }
}

#[test]
fn a_number_below_a_sum_that_wraps_is_not_known_to_be_small() {
    use common::slices::{Use, kernel};
    let (own, all) = ([0u8; 32], [5u8; 48]);
    for cc in ["eq", "ne", "slt", "sle", "sgt", "sge", "ult", "ule", "ugt", "uge"] {
        for (from, to) in [("v13", "v15"), ("v15", "v13")] {
            let text = format!(
                "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b2
b1:
  v6 = load.i32 v1 + 8 align 4
  v7 = zext.i64 v6
  v8 = load.i32 v1 + 12 align 4
  v9 = load.i32 v1 + 16 align 4
  v10 = iconst.i32 3
  v11 = iconst.i32 7
  v12 = and v0, v10
  v13 = add v12, v8
  v14 = and v0, v11
  v15 = add v14, v9
  v16 = cmp.{cc} {from}, {to}
  br v16, b3, b2
b2:
  ret
b3:
  v17 = zext.i64 v13
  v18 = cmp.ult v17, v7
  check.bounds v18
  v19 = addr v3 + v17 * 4 + 0
  v20 = load.i32 v19 + 0 align 4
  v21 = zext.i64 v0
  v22 = addr v2 + v21 * 4 + 0
  store v20, v22 + 0 align 4
  jump b2
}}
"
            );
            for x in [0, 1, 8, 9, 12, 100, u32::MAX - 1, 1 << 31, (1 << 31) - 2] {
                for y in [0, 2, 5, 9, 200, u32::MAX, u32::MAX - 2, u32::MAX - 6, 1 << 31, (1 << 31) - 3] {
                    stays_inside(kernel(&text, 8, 4, &[(Use::Own, 4, &own), (Use::Read, 4, &all)], &[x, y]));
                }
            }
        }
    }
}
