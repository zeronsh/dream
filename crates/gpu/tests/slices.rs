mod common;
use common::slices::{Said, Whole, generate, strictly};
use dream_gpu::{Target, Vulkan};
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
    if let Ok(w) = whole(&k)
        && let Ok((s, _)) = w.given(&k.given)
    {
        println!("{}", s.ready.module);
        std::fs::write("/tmp/one.spv", s.words.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()).unwrap();
    }
    match strictly(&k) {
        Ok(Said::Same) => println!("the same"),
        Ok(Said::Skipped(why)) => println!("left out: {why}"),
        Err(e) => println!("FAILS: {e}"),
    }
}

fn whole(k: &common::slices::Kernel) -> Result<Whole, String> {
    Whole::of(k, &Target::Vulkan(Vulkan::default()))
}

fn stays_inside(k: common::slices::Kernel) {
    match strictly(&k) {
        Ok(Said::Same) => {}
        Ok(Said::Skipped(why)) => panic!("left out: {why}"),
        Err(e) => panic!("{e}\n{}", whole(&k).and_then(|w| Ok(w.given(&k.given)?.0.ready.module.to_string())).unwrap_or_default()),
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
fn a_place_that_another_test_makes_sure_is_read_behind_that_test() {
    use common::slices::{Use, kernel};
    let own: Vec<u8> = (0..8u32).flat_map(|k| (k * 0x2000_0001).to_le_bytes()).collect();
    for (first, sure) in [("v12 = iconst.i64 3", "and v11, v13"), ("v12 = iconst.i64 9", "and v11, v13"), ("v12 = iconst.i64 4294967290", "and v11, v13"), ("v12 = zext.i64 v11", "lshr v11, v13")] {
        for asks in ["v20 = iconst.i32 0\n  v21 = cmp.ne v19, v20\n  check.divzero v21\n  v22 = udiv v0, v19", "v21 = cmp.ne v19, v0\n  check.assert v21\n  v22 = add v0, v19", "v22 = ck.uadd v0, v19"] {
            let text = format!(
                "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b2
b1:
  v6 = load.i32 v1 + 8 align 4
  v7 = zext.i64 v6
  v9 = zext.i64 v0
  v10 = addr v2 + v9 * 4 + 0
  v11 = load.i32 v10 + 0 align 4
  {first}
  v13 = iconst.i32 3
  v14 = cmp.ult v12, v7
  check.bounds v14
  v15 = {sure}
  v16 = zext.i64 v15
  v17 = cmp.ult v16, v7
  check.bounds v17
  v18 = addr v3 + v16 * 4 + 0
  v19 = load.i32 v18 + 0 align 4
  {asks}
  store v22, v10 + 0 align 4
  jump b2
b2:
  ret
}}
"
            );
            for len in 0..12usize {
                stays_inside(kernel(&text, 8, 4, &[(Use::Own, 4, &own), (Use::Read, 4, &[7u8; 48][..len * 4])], &[]));
            }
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

#[test]
fn what_is_asked_ahead_is_as_strict_as_what_it_replaces() {
    use common::slices::{Use, kernel};
    let some = "  v20 = iconst.i32 3\n  v21 = and v0, v20\n  v22 = add v21, v8\n";
    let bodies = [
        "  v23 = cmp.ult v22, v20\n  v24 = iconst.i32 0\n  br v23, b9(v22), b9(v24)\nb9(v60: i32):\n",
        "  v23 = cmp.ult v22, v20\n  v24 = iconst.i32 0\n  br v23, b9(v22), b8\nb8:\n  store v9, v11 + 0 align 4\n  jump b9(v24)\nb9(v60: i32):\n",
        "  v23 = cmp.uge v22, v20\n  v24 = iconst.i32 0\n  br v23, b9(v22), b8\nb8:\n  store v9, v11 + 0 align 4\n  jump b9(v24)\nb9(v60: i32):\n",
        "  v23 = cmp.uge v22, v20\n  v24 = iconst.i32 0\n  br v23, b8, b9(v22)\nb8:\n  store v9, v11 + 0 align 4\n  jump b9(v24)\nb9(v60: i32):\n",
        "  v23 = cmp.ult v22, v20\n  v24 = iconst.i32 0\n  br v23, b8, b9(v22)\nb8:\n  store v9, v11 + 0 align 4\n  jump b9(v24)\nb9(v60: i32):\n",
        "  v23 = iconst.i32 1\n  v24 = and v0, v23\n  v25 = add v24, v9\n  v26 = cmp.ne v22, v25\n  br v26, b9(v22), b2\nb9(v60: i32):\n",
        "  v23 = cmp.uge v22, v20\n  v24 = iconst.i32 0\n  br v23, b9(v24), b9(v22)\nb9(v60: i32):\n",
        "  v23 = cmp.uge v22, v9\n  br v23, b9(v21), b9(v22)\nb9(v60: i32):\n",
        "  v23 = cmp.ult v22, v9\n  br v23, b9(v21), b9(v22)\nb9(v60: i32):\n",
        "  v23 = iconst.i32 0\n  v24 = cmp.ne v22, v23\n  check.divzero v24\n  v60 = urem v9, v22\n",
        "  v23 = iconst.i32 7\n  v60 = urem v22, v23\n",
        "  v23 = iconst.i32 5\n  v60 = srem v22, v23\n",
        "  v23 = iconst.i32 5\n  v60 = sdiv v22, v23\n",
        "  v23 = iconst.i32 2\n  v60 = ashr v22, v23\n",
        "  v60 = mul v22, v9\n",
        "  v60 = ck.smul v22, v9\n",
        "  v60 = ck.smul v9, v22\n",
        "  v60 = ck.umul v22, v9\n",
        "  v60 = ck.sadd v22, v9\n",
        "  v60 = ck.ssub v22, v9\n",
        "  v60 = ck.usub v22, v9\n",
        "  v23 = iconst.i32 7\n  v24 = and v0, v23\n  v25 = cmp.ne v22, v24\n  br v25, b9, b2\nb9:\n  v60 = add v22, v23\n",
        "  v23 = iconst.i32 7\n  v24 = and v0, v23\n  v25 = cmp.ne v22, v24\n  br v25, b9(v22), b2\nb9(v60: i32):\n",
        "  v23 = iconst.i32 32\n  v24 = cmp.ult v9, v23\n  check.shift v24\n  v60 = shl v8, v9\n",
        "  v23 = iconst.i32 0\n  v24 = cmp.ne v9, v23\n  check.divzero v24\n  v25 = iconst.i32 -1\n  v26 = cmp.ne v9, v25\n  check.overflow v26\n  v60 = sdiv v22, v9\n",
        "  v23 = iconst.i32 0\n  v24 = cmp.ne v9, v23\n  check.divzero v24\n  v60 = udiv v22, v9\n",
        "  v60 = smin v22, v9\n",
        "  v60 = smax v22, v9\n",
        "  v60 = umin v22, v9\n",
        "  v60 = umax v22, v9\n",
        "  v23 = cmp.ne v22, v9\n  check.assert v23\n  v60 = iconst.i32 0\n",
        "  v23 = iconst.i32 1\n  v24 = and v0, v23\n  v25 = add v24, v9\n  v26 = cmp.ne v22, v25\n  check.assert v26\n  v60 = iconst.i32 0\n",
        "  v23 = iconst.i32 1\n  v24 = and v0, v23\n  v25 = add v24, v9\n  v26 = cmp.ne v25, v22\n  check.assert v26\n  v60 = iconst.i32 0\n",
        "  v23 = cmp.slt v22, v9\n  check.assert v23\n  v60 = iconst.i32 0\n",
        "  v23 = cmp.ule v9, v22\n  check.assert v23\n  v60 = iconst.i32 0\n",
    ];
    let loops = |index: &str, cc: &str, up: &str, start: &str| {
        format!(
            "  v23 = iconst.i32 1
  v30 = iconst.i32 -3
  v31 = iconst.i32 2147483645
  v32 = iconst.i32 -1
  jump b9({start})
b9(v24: i32):
  v25 = iconst.i32 3
{index}  v61 = zext.i64 v60
  v62 = cmp.ult v61, v7
  check.bounds v62
  v63 = addr v3 + v61 * 4 + 0
  v64 = load.i32 v63 + 0 align 4
  store v64, v11 + 0 align 4
  v26 = {up} v24, v23
  v27 = cmp.{cc} v26, v9
  br v27, b9(v26), b2
"
        )
    };
    let mut all: Vec<(String, bool)> = bodies.iter().map(|b| (b.to_string(), false)).collect();
    for index in ["  v60 = add v24, v23\n", "  v60 = add v24, v25\n", "  v28 = iconst.i32 30\n  v29 = lshr v24, v28\n  v60 = sub v25, v29\n", "  v28 = iconst.i32 31\n  v60 = lshr v24, v28\n"] {
        for cc in ["ne", "ult", "ule", "slt", "sle"] {
            for up in ["add", "ck.uadd", "ck.sadd"] {
                for start in ["v8", "v22", "v30", "v31", "v32"] {
                    all.push((loops(index, cc, up, start), true));
                }
            }
        }
    }
    let least = [0, 1, 3, 7, 100, 1 << 31, (1 << 31) - 1, (1 << 31) - 3, u32::MAX, u32::MAX - 1, u32::MAX - 2, u32::MAX - 5];
    let next = AtomicU64::new(0);
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            s.spawn(|| {
                while let Some((body, turns)) = all.get(next.fetch_add(1, Relaxed) as usize) {
                    for widen in if *turns { &["zext"][..] } else { &["zext", "sext"] } {
                        let end = "  v61 = WIDEN.i64 v60\n  v62 = cmp.ult v61, v7\n  check.bounds v62\n  v63 = addr v3 + v61 * 4 + 0\n  v64 = load.i32 v63 + 0 align 4\n  store v64, v11 + 0 align 4\n  jump b2\n".replace("WIDEN", widen);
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
  v10 = zext.i64 v0
  v11 = addr v2 + v10 * 4 + 0
{some}{body}{}b2:
  ret
}}
",
                            if *turns { "" } else { &end }
                        );
                        let of = |x: u32, y: u32, len: usize, count: u32| kernel(&text, count, 4, &[(Use::Own, 4, &[0; 16][..count as usize * 4]), (Use::Read, 4, &[9; 20][..len * 4])], &[x, y]);
                        let made = whole(&of(0, 0, 1, 1)).unwrap();
                        for k in 0..least.len() * least.len() * 6 {
                            let (x, y, len, count) = (least[k / 6 % least.len()], least[k / 6 / least.len()], [1, 3, 5][k % 3], [1, 4][k / 3 % 2]);
                            match made.strictly(&of(x, y, len, count)) {
                                Ok(Said::Same) => {}
                                Ok(Said::Skipped(why)) if *turns && why == "OutOfFuel" => {}
                                Ok(Said::Skipped(why)) => panic!("left out: {why}\n{text}"),
                                Err(e) => panic!("{x} {y} {len} {count}: {e}\n{text}"),
                            }
                        }
                    }
                }
            });
        }
    });
}

const TWO_PLACES: [(&str, bool); 5] = [
    ("v30 = load.i32 v20 + 0 align 4\n  store v0, v21 + 4 align 4\n  v31 = load.i32 v20 + 4 align 4\n  v32 = load.i32 v20 + 8 align 4\n  v33 = load.i32 v20 + 12 align 4", false),
    ("v30 = load.i32 v20 + 0 align 4\n  v31 = load.i32 v20 + 4 align 4\n  v32 = load.i32 v20 + 8 align 4\n  store v0, v21 + 12 align 4\n  v33 = load.i32 v20 + 12 align 4", false),
    ("v30 = load.i32 v21 + 0 align 4\n  v31 = load.i32 v21 + 12 align 4\n  store v30, v20 + 0 align 4\n  store v31, v20 + 4 align 4\n  store v0, v21 + 4 align 4\n  store v31, v20 + 8 align 4\n  store v30, v20 + 12 align 4\n  v32 = add v30, v31\n  v33 = add v30, v0", true),
    ("v30 = iconst.i32 71\n  v31 = iconst.i32 72\n  store v30, v20 + 0 align 4\n  store v31, v20 + 4 align 4\n  v32 = load.i32 v21 + 4 align 4\n  store v30, v20 + 8 align 4\n  store v31, v20 + 12 align 4\n  v33 = load.i32 v21 + 12 align 4", true),
    ("v30 = iconst.i32 71\n  v31 = iconst.i32 72\n  store v30, v20 + 0 align 4\n  v32 = load.i32 v21 + 0 align 4\n  store v31, v20 + 4 align 4\n  store v30, v20 + 8 align 4\n  store v31, v20 + 12 align 4\n  v33 = load.i32 v21 + 4 align 4", true),
];

#[test]
fn an_element_is_not_read_or_written_as_a_whole_across_a_place_that_may_be_in_it() {
    for (body, _) in TWO_PLACES {
        for (i, j) in (0..3).flat_map(|i| (0..3).map(move |j| (i, j))) {
            stays_inside(common::slices::two_places(body, "v2", i, j));
            stays_inside(common::slices::two_places(body, "v3", i, j));
        }
    }
}

#[test]
fn an_element_is_read_and_written_as_a_whole_across_another_buffer() {
    const LOAD: u32 = 61;
    const STORE: u32 = 62;
    let count = |body: &str, other: &str, wanted: u32| {
        let k = common::slices::two_places(body, other, 0, 0);
        let w = whole(&k).unwrap();
        let (s, _) = w.given(&k.given).unwrap();
        let (mut at, mut all) = (5, 0);
        while at < s.words.len() {
            all += (s.words[at] & 0xffff == wanted) as u32;
            at += (s.words[at] >> 16) as usize;
        }
        all
    };
    for (body, stores) in TWO_PLACES {
        let of = if stores { STORE } else { LOAD };
        let (same, another) = (count(body, "v2", of), count(body, "v3", of));
        assert!(another + 3 <= same, "{another} and {same} in\n{body}");
    }
}
