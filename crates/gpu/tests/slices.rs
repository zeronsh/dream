mod common;
use common::slices::{Chosen, Said, Whole, chosen, generate, strictly};
use common::Engine;
use common::slices::{Kernel, Use, kernel, on_a_card, strictly_as, strictly_by_direct};
use dream_gpu::{Target, Tongue, Vulkan};
use dream_interp::rng::Rng;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

const MOST_FAILURES: usize = 5;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

fn end_as_defined(make: fn(u64) -> Kernel) {
    all_end_as_defined(3000, &|seed| strictly(&make(seed)));
}

fn all_end_as_defined(count: u64, ask: &(dyn Fn(u64) -> Result<Said, String> + Sync)) {
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", count));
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
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ask(seed))).unwrap_or_else(|_| Err("panics".into())) {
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
fn kernels_over_slices_stay_inside_and_leave_nothing_open() {
    end_as_defined(generate);
}

fn at_the_ends(seed: u64) -> (Kernel, Kernel) {
    let before = common::ends::generate(seed);
    let mut k = before.clone();
    if seed % 4 != 0 {
        dream_gpu::simplified(&mut k.module);
    }
    (before, k)
}

fn of_any_kind(seed: u64) -> (Kernel, Kernel) {
    let kinds = [common::corners::generate, common::clamped::generate, common::rows::generate, common::last::generate, generate];
    if seed % 2 == 0 {
        return at_the_ends(seed);
    }
    let before = kinds[(seed / 2) as usize % kinds.len()](seed);
    let mut k = before.clone();
    if seed % 4 != 1 {
        dream_gpu::simplified(&mut k.module);
    }
    (before, k)
}

#[test]
fn kernels_at_the_ends_of_what_they_read_do_what_is_defined() {
    let (stops, all) = (AtomicU64::new(0), AtomicU64::new(0));
    all_end_as_defined(3000, &|seed| {
        let (before, k) = at_the_ends(seed);
        all.fetch_add(1, Relaxed);
        stops.fetch_add(common::slices::expected(&before).is_ok_and(|e| !e.traps.is_empty()) as u64, Relaxed);
        strictly_as(&before, &k)
    });
    let (stops, all) = (stops.into_inner(), all.into_inner());
    println!("{stops} of {all} stop");
    assert!(all < 100 || stops * 4 > all && stops * 4 < all * 3, "{stops} of {all} stop");
}

#[test]
fn kernels_do_what_is_defined_by_vulkan() {
    if common::has_card(Engine::Vulkan) {
        all_end_as_defined(1000, &|seed| {
            let (before, k) = of_any_kind(seed);
            on_a_card(Engine::Vulkan, &before, &k)
        });
    }
}

#[test]
fn kernels_do_what_is_defined_by_direct() {
    if common::has_card(Engine::Direct) {
        all_end_as_defined(500, &|seed| {
            let (before, k) = of_any_kind(seed);
            on_a_card(Engine::Direct, &before, &k)
        });
    }
}

#[test]
fn a_text_for_direct_reads_and_writes_nothing_outside() {
    if common::has_card(Engine::Direct) {
        all_end_as_defined(500, &|seed| {
            let (before, k) = of_any_kind(seed);
            strictly_by_direct(&before, &k)
        });
    }
}

#[test]
fn what_one_question_covers_is_read_inside_on_every_card() {
    end_as_defined(|seed| {
        let mut k = common::corners::generate(seed);
        if seed % 4 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        k
    });
}

const ALL_IS_SETTLED_BEFORE_THE_START: &str = "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr noalias nonnull align 4) {
b0:
  v5 = load.i32 v1 + 0 align 4
  v6 = cmp.ult v0, v5
  br v6, b1, b2
b1:
  v7 = load.i32 v1 + 4 align 4
  v8 = zext.i64 v7
  v9 = load.i32 v1 + 8 align 4
  v10 = zext.i64 v9
  v11 = load.i32 v1 + 12 align 4
  v12 = zext.i64 v11
  v13 = load.i32 v1 + 16 align 4
  v14 = ck.uadd v0, v13
  v15 = zext.i64 v14
  v16 = cmp.ult v15, v12
  check.bounds v16
  v17 = addr v4 + v15 * 4 + 0
  v18 = load.i32 v17 + 0 align 4
  v19 = iconst.i32 7
  v20 = and v0, v19
  v21 = iconst.i32 2
  v22 = mul v20, v21
  v23 = zext.i64 v22
  v24 = cmp.ult v23, v10
  check.bounds v24
  v25 = addr v3 + v23 * 4 + 0
  v26 = load.i32 v25 + 0 align 4
  v27 = add v18, v26
  v28 = zext.i64 v0
  v29 = cmp.ult v28, v8
  check.bounds v29
  v30 = addr v2 + v28 * 4 + 0
  store v27, v30 + 0 align 4
  jump b2
b2:
  ret
}
";

#[test]
fn a_table_or_a_target_too_short_takes_the_text_with_checks_on_every_card() {
    let bytes = vec![1u8; 100 * 4];
    let cards = [Target::Text(Tongue::Metal), Target::Vulkan(Vulkan::default()), Target::Direct { exact: true }, Target::Text(Tongue::Wgsl)];
    for (name, to) in ["Metal", "Vulkan", "Direct3D", "the browser"].into_iter().zip(&cards) {
        for (own, table, from, away, fits) in [(64, 15, 64, 0, true), (64, 15, 69, 5, true), (63, 15, 64, 0, false), (64, 14, 64, 0, false), (64, 0, 64, 0, false), (64, 15, 63, 0, false), (64, 15, 68, 5, false), (64, 15, 100, u32::MAX, false), (0, 0, 0, 0, false)] {
            let k = kernel(ALL_IS_SETTLED_BEFORE_THE_START, 64, 8, &[(Use::Own, 4, &bytes[..own * 4]), (Use::Read, 4, &bytes[..table * 4]), (Use::Read, 4, &bytes[..from * 4])], &[away]);
            let got = chosen(&k, to).unwrap_or_else(|e| panic!("{name}, {own} {table} {from} {away}: {e}"));
            assert!(if fits { matches!(got, Chosen::Unchecked) } else { matches!(got, Chosen::Checked { splits: true }) }, "{name}, {own} {table} {from} {away}: {got:?}");
        }
    }
}

#[test]
fn what_would_stop_takes_the_text_with_checks_on_every_card() {
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", 1000));
    let cards = [Target::Text(Tongue::Metal), Target::Vulkan(Vulkan::default()), Target::Direct { exact: true }, Target::Text(Tongue::Wgsl)];
    for (name, to) in ["Metal", "Vulkan", "Direct3D", "the browser"].into_iter().zip(&cards) {
        let (next, split, unchecked) = (AtomicU64::new(first), AtomicU64::new(0), AtomicU64::new(0));
        let failed: Mutex<Vec<String>> = Mutex::new(vec![]);
        std::thread::scope(|s| {
            for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
                let run = || {
                    while let seed = next.fetch_add(1, Relaxed)
                        && seed < first + count
                    {
                        match chosen(&generate(seed), to) {
                            Ok(Chosen::Checked { splits }) => _ = split.fetch_add(splits as u64, Relaxed),
                            Ok(Chosen::Unchecked) => _ = unchecked.fetch_add(1, Relaxed),
                            Ok(Chosen::Nothing) => {}
                            Err(e) => failed.lock().unwrap().push(format!("seed {seed}: {e}")),
                        }
                    }
                };
                std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(s, run).unwrap();
            }
        });
        let (failed, split, unchecked) = (failed.into_inner().unwrap(), split.into_inner(), unchecked.into_inner());
        println!("{name}: {split} that stop could have taken another text, {unchecked} run without a check");
        assert!(failed.is_empty(), "{name}: {}", failed.join("\n"));
        assert!(split > 0 && unchecked > 0, "{name}: {split} and {unchecked}");
    }
}

#[test]
#[ignore = "a tool that shows something"]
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
        "  v23 = cmp.ult v22, v9\n  v24 = iconst.i32 1\n  v25 = iconst.i32 2\n  v26 = select v23, v24, v25\n  v27 = iconst.i32 2\n  v60 = add v26, v27\n",
        "  v23 = cmp.ult v22, v9\n  v24 = iconst.i32 -1\n  v25 = iconst.i32 0\n  v26 = select v23, v24, v25\n  v27 = iconst.i32 1\n  v60 = add v26, v27\n",
        "  v23 = cmp.ult v22, v9\n  v24 = iconst.i32 2147483647\n  v25 = iconst.i32 1\n  v26 = select v23, v24, v25\n  v27 = iconst.i32 1\n  v60 = add v26, v27\n",
        "  v23 = cmp.ult v22, v9\n  v24 = iconst.i32 -2\n  v25 = iconst.i32 -1\n  v26 = select v23, v24, v25\n  v27 = iconst.i32 3\n  v60 = add v26, v27\n",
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
                            let k = of(x, y, len, count);
                            match made.strictly(&k, &k) {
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

#[test]
fn a_sum_that_fits_a_word_becomes_a_float_as_a_word() {
    let made = |past: i64| {
        let text = format!("func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4) {{
b0:
  v3 = load.i32 v1 + 0 align 4
  v4 = cmp.ult v0, v3
  br v4, b1, b2
b1:
  v5 = load.i32 v1 + 8 align 4
  v6 = iconst.i32 1
  v7 = or v5, v6
  v8 = urem v0, v7
  v9 = zext.i64 v8
  v10 = iconst.i64 {past}
  v11 = add v9, v10
  v12 = sitofp.f32 v11
  v13 = zext.i64 v0
  v14 = addr v2 + v13 * 4 + 0
  store v12, v14 + 0 align 4
  jump b2
b2:
  ret
}}
");
        kernel(&text, 5, 2, &[(Use::Own, 4, &[0; 20])], &[u32::MAX])
    };
    let leading = |past: i64| {
        let k = made(past);
        let w = Whole::of(&k, &Target::Text(Tongue::Wgsl)).unwrap();
        w.given(&k.given).unwrap().0.text.matches("countLeadingZeros").count()
    };
    for past in [1, 2, 200, (1 << 32) - 1, 1 << 32, -1, -7] {
        stays_inside(made(past));
    }
    assert_eq!([leading(1), leading(2), leading(-1)].map(|n| n > 0), [false, true, true]);
}

fn own_element(size: u32, body: &str) -> Kernel {
    let text = format!("func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b9
b1:
  v6 = zext.i64 v0
  v7 = addr v2 + v6 * {size} + 0
  v8 = load.i32 v1 + 12 align 4
  v9 = iconst.i32 3
{body}
b9:
  ret
}}
");
    let count = 40;
    let own: Vec<u8> = (0..count * size / 4).flat_map(|k| (((k * 5 + k / 7) % 11) as f32 * 0.5 - 2.0).to_bits().to_le_bytes()).collect();
    let other: Vec<u8> = (0..30u32).flat_map(|k| (k % 5).to_le_bytes()).collect();
    kernel(&text, count, 8, &[(Use::Own, size, &own), (Use::Read, 4, &other)], &[7])
}

fn loads_and_stores(k: &Kernel) -> (usize, usize) {
    const BUFFER: u32 = 12;
    let w = whole(k).unwrap();
    let (s, _) = w.given(&k.given).unwrap();
    let mut orders = vec![];
    let mut at = 5;
    while at < s.words.len() {
        let n = (s.words[at] >> 16) as usize;
        orders.push((s.words[at] & 0xffff, &s.words[at + 1..at + n]));
        at += n;
    }
    let place = |id: u32| orders.iter().any(|(op, w)| *op == 71 && w[0] == id && w[1..] == [33, 0]);
    let own: Vec<u32> = orders.iter().filter(|(op, w)| *op == 65 && place(w[2])).map(|(_, w)| w[1]).collect();
    assert!(orders.iter().any(|(op, w)| *op == 59 && w[2] == BUFFER && place(w[1])));
    let of = |wanted: u32, k: usize| orders.iter().filter(|(op, w)| *op == wanted && own.contains(&w[k])).count();
    (of(61, 2), of(62, 0))
}

const TURNS: &str = "  v10 = load.f32 v7 + 12 align 4
  v11 = fconst.f32 0x3f800000
  v12 = fadd v10, v11
  store v12, v7 + 12 align 4
  v13 = fconst.f32 0x40000000
  v14 = fcmp.olt v13, v12
  br v14, b2, b3
b2:
  v20 = load.i32 v7 + 28 align 4
  v21 = add v20, v9
  store v21, v7 + 28 align 4
  v22 = fconst.f32 0x0
  store v22, v7 + 12 align 4
  jump b9
b3:
  v30 = load.f32 v7 + 0 align 4
  v31 = load.f32 v7 + 4 align 4
  v32 = load.f32 v7 + 8 align 4
  v33 = load.f32 v7 + 16 align 4
  v34 = load.f32 v7 + 20 align 4
  v35 = load.f32 v7 + 24 align 4
  v36 = fadd v30, v33
  v37 = fadd v31, v34
  v38 = fadd v32, v35
  store v36, v7 + 0 align 4
  store v37, v7 + 4 align 4
  store v38, v7 + 8 align 4
  v39 = fcmp.olt v37, v11
  br v39, b4, b9
b4:
  v40 = fsub v11, v37
  store v40, v7 + 4 align 4
  store v36, v7 + 16 align 4
  store v32, v7 + 20 align 4
  jump b9";

#[test]
fn a_lane_loads_its_element_once_and_stores_it_once_on_every_way_out() {
    let k = own_element(32, TURNS);
    let made = loads_and_stores(&k);
    stays_inside(k);
    assert_eq!(made, (2, 5), "two parts are loaded, one or both are stored on three ways out");
}

#[test]
fn an_element_stays_in_memory_where_another_lane_or_no_lane_may_have_it() {
    let next = TURNS.replace("  v20 = load.i32 v7 + 28 align 4", "  v23 = iconst.i32 1\n  v24 = xor v0, v23\n  v25 = zext.i64 v24\n  v26 = addr v2 + v25 * 32 + 0\n  v20 = load.i32 v26 + 28 align 4");
    let held = |body: &str| loads_and_stores(&own_element(32, body));
    assert!(held(&next).1 > held(TURNS).1, "another lane reads it");
    let maybe = "  v10 = cmp.ult v8, v0
  br v10, b2, b3
b2:
  v11 = load.f32 v7 + 0 align 4
  v12 = fadd v11, v11
  store v12, v7 + 0 align 4
  v13 = fcmp.olt v12, v11
  br v13, b4, b3
b4:
  store v11, v7 + 4 align 4
  store v12, v7 + 8 align 4
  jump b3
b3:
  v14 = iconst.i32 20
  v15 = cmp.ult v0, v14
  br v15, b5, b9
b5:
  v16 = load.f32 v7 + 8 align 4
  v17 = fadd v16, v16
  store v17, v7 + 4 align 4
  jump b9";
    let k = own_element(16, maybe);
    let made = loads_and_stores(&k);
    stays_inside(k);
    assert_eq!(made.0, 2, "no lane loads before it is known that it loads or stores");
}

#[test]
fn a_piece_is_whole_only_where_it_is_read_anyway() {
    let one = "  v10 = load.f32 v7 + 4 align 4
  v11 = fadd v10, v10
  store v11, v7 + 4 align 4
  jump b9";
    let only_put = "  v10 = xor v0, v9
  store v10, v7 + 0 align 4
  store v9, v7 + 4 align 4
  jump b9";
    let leaves = "  v10 = load.i32 v7 + 12 align 4
  v11 = cmp.eq v10, v9
  br v11, b9, b2
b2:
  v12 = load.i32 v7 + 20 align 4
  v13 = add v12, v10
  store v13, v7 + 20 align 4
  store v9, v7 + 12 align 4
  jump b9";
    let stops = "  v10 = load.i32 v7 + 12 align 4
  v11 = zext.i64 v0
  v12 = load.i32 v1 + 8 align 4
  v13 = zext.i64 v12
  v14 = cmp.ult v11, v13
  check.bounds v14
  v15 = addr v3 + v11 * 4 + 0
  v16 = load.i32 v15 + 0 align 4
  v17 = add v16, v10
  store v17, v7 + 12 align 4
  jump b9";
    let on_some_ways = "  v10 = load.i32 v7 + 12 align 4
  v11 = cmp.ult v10, v9
  br v11, b2, b3
b2:
  store v9, v7 + 0 align 4
  jump b3
b3:
  jump b9";
    let whole_on_some_ways = "  v10 = load.f32 v7 + 12 align 4
  v11 = fadd v10, v10
  v12 = fcmp.olt v11, v10
  br v12, b2, b3
b2:
  v13 = load.f32 v7 + 0 align 4
  v14 = load.f32 v7 + 4 align 4
  v15 = load.f32 v7 + 8 align 4
  store v14, v7 + 0 align 4
  store v15, v7 + 4 align 4
  store v13, v7 + 8 align 4
  store v11, v7 + 12 align 4
  jump b3
b3:
  jump b9";
    let more_behind = whole_on_some_ways.replace("b3:\n  jump b9", "b3:\n  v17 = load.i32 v7 + 28 align 4\n  v18 = cmp.ult v17, v9\n  br v18, b4, b9\nb4:\n  store v9, v7 + 28 align 4\n  jump b9");
    let whole_twice = whole_on_some_ways.replace("b3:\n  jump b9", "b3:\n  v16 = cmp.ult v0, v8\n  br v16, b4, b9\nb4:\n  store v10, v7 + 0 align 4\n  store v11, v7 + 4 align 4\n  store v10, v7 + 8 align 4\n  store v10, v7 + 12 align 4\n  jump b9");
    let once_more = on_some_ways.replace("b3:\n", "b3:\n  store v10, v7 + 4 align 4\n");
    let on_some_ways_again = on_some_ways.replace("b3:\n  jump b9", "b3:\n  v12 = cmp.ult v0, v8\n  br v12, b4, b9\nb4:\n  store v10, v7 + 4 align 4\n  jump b9");
    let read_on_one_way = "  v10 = cmp.ult v8, v0
  br v10, b2, b3
b2:
  v11 = load.i32 v7 + 12 align 4
  store v11, v7 + 0 align 4
  jump b9
b3:
  store v9, v7 + 4 align 4
  jump b9";
    for (body, size, wanted) in [(whole_on_some_ways, 16, (1, 1)), (&more_behind, 32, (2, 2)), (&whole_twice, 16, (4, 2)), (on_some_ways, 16, (3, 1)), (&once_more, 16, (3, 1)), (&on_some_ways_again, 16, (1, 2)), (read_on_one_way, 16, (1, 2)), (one, 16, (1, 1)), (one, 20, (1, 1)), (only_put, 16, (0, 1)), (leaves, 32, (2, 2)), (stops, 16, (1, 1))] {
        let k = own_element(size, body);
        assert_eq!(loads_and_stores(&k), wanted, "{size} bytes\n{body}");
        stays_inside(k);
    }
    let whole_ones = |size: u32, body: &str| common::slices::stores_of_four(&whole(&own_element(size, body)).unwrap());
    let all = [whole_ones(16, one), whole_ones(20, one), whole_ones(16, only_put), whole_ones(32, leaves), whole_ones(16, stops)];
    assert_eq!(all, [1, 0, 0, 2, 1]);
    assert_eq!([on_some_ways, &once_more, &on_some_ways_again, read_on_one_way].map(|body| whole_ones(16, body)), [1, 1, 0, 0]);
}

#[test]
fn an_element_that_a_loop_changes_ends_as_it_should_and_a_stop_is_named() {
    let body = "  v10 = iconst.i32 0
  v11 = iconst.i32 1
  v12 = load.i32 v7 + 0 align 4
  jump b2(v10)
b2(v13: i32):
  v14 = zext.i64 v13
  v15 = load.i32 v1 + 8 align 4
  v16 = zext.i64 v15
  v25 = cmp.ult v14, v16
  check.bounds v25
  v17 = addr v3 + v14 * 4 + 0
  v18 = load.i32 v17 + 0 align 4
  store v18, v7 + 4 align 4
  v19 = load.i32 v7 + 8 align 4
  v20 = add v19, v18
  store v20, v7 + 8 align 4
  v21 = cmp.eq v18, v9
  br v21, b3, b4
b3:
  store v20, v7 + 0 align 4
  jump b4
b4:
  v22 = add v13, v11
  v23 = and v0, v8
  v24 = cmp.ult v22, v23
  br v24, b2(v22), b9";
    let mut k = own_element(16, body);
    k.turns = false;
    for (places, stops) in [(30u32, false), (4, true)] {
        k.slices[1].len = places;
        k.slices[1].bytes.truncate(places as usize * 4);
        k.given[8..12].copy_from_slice(&places.to_le_bytes());
        assert_eq!(common::slices::expected(&k).unwrap().traps.is_empty(), !stops);
        stays_inside(k.clone());
    }
}

struct OwnBody {
    r: Rng,
    text: String,
    next: u32,
    blocks: u32,
    size: u32,
    known: Vec<String>,
}

impl OwnBody {
    fn value(&mut self, op: &str) -> String {
        self.next += 1;
        let v = format!("v{}", self.next);
        self.text += &format!("  {v} = {op}\n");
        v
    }
    fn block(&mut self) -> u32 {
        self.blocks += 1;
        self.blocks
    }
    fn some(&mut self) -> String {
        let n = self.known.len();
        self.known[self.r.below(n)].clone()
    }
    fn place(&mut self) -> String {
        let far = self.r.below(self.size as usize / 4) as u32 * 4;
        format!("v7 + {far}")
    }
    fn step(&mut self) {
        let of = self.place();
        match self.r.below(6) {
            5 => {
                let first = self.r.below(self.size as usize / 16) as u32 * 16;
                for far in (first..first + 16).step_by(4) {
                    let v = self.some();
                    self.text += &format!("  store {v}, v7 + {far} align 4\n");
                }
            }
            0 => {
                let v = self.value(&format!("load.i32 {of} align 4"));
                self.known.push(v);
            }
            1 => {
                let f = self.value(&format!("load.f32 {of} align 4"));
                let f = self.value(&format!("fadd {f}, {f}"));
                let to = self.place();
                self.text += &format!("  store {f}, {to} align 4\n");
            }
            2 => {
                let (a, b) = (self.some(), self.some());
                let op = self.r.pick(&["add", "xor", "and", "mul"]);
                let v = self.value(&format!("{op} {a}, {b}"));
                self.known.push(v);
            }
            _ => {
                let v = self.some();
                self.text += &format!("  store {v}, {of} align 4\n");
            }
        }
    }
    fn condition(&mut self) -> String {
        let (a, b) = (self.some(), self.some());
        let a = self.value(&format!("and {a}, v9"));
        let b = self.value(&format!("and {b}, v8"));
        let cc = self.r.pick(&["ult", "eq", "slt", "ne"]);
        self.value(&format!("cmp.{cc} {a}, {b}"))
    }
    fn part(&mut self, depth: u32) {
        for _ in 0..self.r.range(1, 4) {
            let held = self.known.len();
            match self.r.below(if depth < 3 { 9 } else { 6 }) {
                0..=5 => self.step(),
                6 => {
                    let (go, on, c) = (self.block(), self.block(), self.condition());
                    self.text += &format!("  br {c}, b{go}, b{on}\nb{go}:\n");
                    self.part(depth + 1);
                    let to = if self.r.chance(30) { 9 } else { on };
                    self.text += &format!("  jump b{to}\nb{on}:\n");
                    self.known.truncate(held);
                }
                7 => {
                    let (a, b, on, c) = (self.block(), self.block(), self.block(), self.condition());
                    self.text += &format!("  br {c}, b{a}, b{b}\nb{a}:\n");
                    self.part(depth + 1);
                    self.known.truncate(held);
                    self.text += &format!("  jump b{on}\nb{b}:\n");
                    self.part(depth + 1);
                    self.text += &format!("  jump b{on}\nb{on}:\n");
                    self.known.truncate(held);
                }
                _ => {
                    let (again, on) = (self.block(), self.block());
                    self.next += 1;
                    let k = format!("v{}", self.next);
                    self.text += &format!("  jump b{again}(v80)\nb{again}({k}: i32):\n");
                    self.known.push(k.clone());
                    self.part(depth + 1);
                    let more = self.value(&format!("add {k}, v81"));
                    let c = self.value(&format!("cmp.ult {more}, v9"));
                    self.text += &format!("  br {c}, b{again}({more}), b{on}\nb{on}:\n");
                    self.known.truncate(held);
                }
            }
        }
    }
}

fn random_own_element(seed: u64) -> Kernel {
    let mut r = Rng::new(seed ^ 0x0e1e_3e47);
    let size = r.pick(&[16, 16, 32, 32, 48, 20]);
    let mut x = OwnBody { r, text: String::new(), next: 100, blocks: 20, size, known: ["v0", "v8", "v9", "v80", "v81"].map(String::from).to_vec() };
    x.text = "  v80 = iconst.i32 0\n  v81 = iconst.i32 1\n".into();
    x.part(0);
    x.text += "  jump b9";
    own_element(size, &x.text)
}

#[test]
fn random_elements_end_as_the_reference_says() {
    let (first, count) = (setting("OWN_FIRST", 0), setting("OWN_COUNT", 4000));
    let (next, whole_ones) = (AtomicU64::new(first), AtomicU64::new(0));
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            s.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    let k = random_own_element(seed);
                    assert!(matches!(strictly(&k), Ok(Said::Same)), "seed {seed}: {:?}\n{}", strictly(&k), k.module);
                    whole_ones.fetch_add((common::slices::stores_of_four(&whole(&k).unwrap()) > 0) as u64, Relaxed);
                }
            });
        }
    });
    let whole_ones = whole_ones.into_inner();
    println!("{whole_ones} of {count} store a piece as a whole");
    assert!(whole_ones * 5 > count, "only {whole_ones} of {count} kernels store a piece as a whole");
}

const EDGES: [i32; 16] = [i32::MIN, i32::MIN + 1, -128, -2, -1, 0, 1, 2, 63, 64, 126, 127, 128, 255, i32::MAX - 1, i32::MAX];

fn asks_ranges(body: &str) -> Kernel {
    let text = format!("func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b9
b1:
  v6 = zext.i64 v0
  v7 = addr v2 + v6 * 4 + 0
  v8 = iconst.i32 15
  v9 = iconst.i32 4
  v10 = lshr v0, v9
  v11 = lshr v10, v9
  v12 = and v0, v8
  v13 = and v10, v8
  v14 = and v11, v8
  v15 = zext.i64 v12
  v16 = zext.i64 v13
  v17 = zext.i64 v14
  v18 = addr v3 + v15 * 4 + 0
  v19 = addr v3 + v16 * 4 + 0
  v20 = addr v3 + v17 * 4 + 0
  v21 = load.i32 v18 + 0 align 4
  v22 = load.i32 v19 + 0 align 4
  v23 = load.i32 v20 + 0 align 4
  v24 = iconst.i32 1
  v25 = iconst.i32 2
{body}
b8:
  store v24, v7 + 0 align 4
  jump b9
b7:
  store v25, v7 + 0 align 4
  jump b9
b9:
  ret
}}
");
    let edges: Vec<u8> = EDGES.iter().flat_map(|k| k.to_le_bytes()).collect();
    kernel(&text, 4096, 8, &[(Use::Own, 4, &[0; 4 * 4096]), (Use::Read, 4, &edges)], &[])
}

fn compares(k: &Kernel) -> usize {
    let w = whole(k).unwrap();
    let (s, _) = w.given(&k.given).unwrap();
    common::orders(&s.words).filter(|o| (170..=179).contains(o)).count()
}

#[test]
fn a_cell_is_asked_once_whether_it_lies_in_the_grid() {
    let grid = |low: &str, high: i32, meet: &str, out: &str, on: &str| {
        format!("  v30 = iconst.i32 0
  v31 = iconst.i32 {high}
  v32 = cmp.{low} v21, v30
  v33 = cmp.{low} v22, v30
  v34 = cmp.{low} v23, v30
  v35 = {meet} v32, v33
  v36 = {meet} v35, v34
  br v36, {out}
b2:
  v37 = cmp.{on} v21, v31
  v38 = cmp.{on} v22, v31
  v39 = cmp.{on} v23, v31
  v40 = {meet} v37, v38
  v41 = {meet} v40, v39
  br v41, {}", if meet == "or" { "b7, b8" } else { "b8, b7" })
    };
    let outside = |high: i32| asks_ranges(&grid("slt", high, "or", "b7, b2", "sge"));
    let inside = |high: i32| asks_ranges(&grid("sge", high, "and", "b2, b7", "slt"));
    for high in [1, 2, 64, 100, 128, i32::MAX] {
        stays_inside(outside(high));
        stays_inside(inside(high));
    }
    assert_eq!([compares(&outside(128)), compares(&inside(128)), compares(&outside(100)), compares(&inside(100))], [2, 2, 4, 4], "one of them counts the runs");
}

#[test]
fn random_ranges_are_asked_as_the_reference_says() {
    fn tree(r: &mut Rng, text: &mut String, next: &mut u32, op: &str, depth: u32) -> String {
        *next += 2;
        let v = format!("v{next}");
        if depth == 0 || r.chance(20) {
            let near = EDGES[r.below(EDGES.len())].wrapping_add(r.below(3) as i32 - 1);
            let k = r.pick(&[0, 0, 0, -1, 63, 127, 127, 127, 128, 1, near]);
            let x = r.pick(&["v21", "v22", "v23"]);
            let cc = r.pick(&["slt", "slt", "sle", "sgt", "sge", "sge", "ult", "ule", "ugt", "uge", "eq"]);
            *text += &format!("  v{} = iconst.i32 {k}\n  {v} = cmp.{cc} {x}, v{}\n", *next + 1, *next + 1);
        } else {
            let own = if r.chance(85) { op } else { r.pick(&["or", "and"]) };
            let (a, b) = (tree(r, text, next, own, depth - 1), tree(r, text, next, own, depth - 1));
            *text += &format!("  v{} = {own} {a}, {b}\n", *next + 2);
            *next += 2;
            return format!("v{next}");
        }
        v
    }
    let (first, count) = (setting("OWN_FIRST", 0), setting("OWN_COUNT", 1500));
    let next_seed = AtomicU64::new(first);
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            s.spawn(|| {
                loop {
                    let seed = next_seed.fetch_add(1, Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    let mut r = Rng::new(seed ^ 0x7a9e_0001);
                    let (mut text, mut next) = (String::new(), 100);
                    let op = r.pick(&["or", "and"]);
                    let depth = r.range(1, 3) as u32;
                    let one = tree(&mut r, &mut text, &mut next, op, depth);
                    if r.chance(50) {
                        text += &format!("  br {one}, {}\nb2:\n", r.pick(&["b7, b2", "b2, b7", "b8, b2", "b2, b8"]));
                        let two = tree(&mut r, &mut text, &mut next, op, depth);
                        text += &format!("  br {two}, {}", r.pick(&["b7, b8", "b8, b7"]));
                    } else {
                        text += &format!("  br {one}, b7, b8");
                    }
                    let mut k = asks_ranges(&text);
                    let from = r.below(16) as u32 * 256;
                    k.count = 256;
                    k.given[..4].copy_from_slice(&256u32.to_le_bytes());
                    k.slices[1].bytes.rotate_left((from as usize / 256 * 4) % 64);
                    assert!(matches!(strictly(&k), Ok(Said::Same)), "seed {seed}: {:?}\n{}", strictly(&k), k.module);
                }
            });
        }
    });
}

#[test]
fn a_loop_adds_once_what_it_never_changes() {
    const LOOP_MERGE: u32 = 246;
    const ADD: u32 = 128;
    let body = "  v30 = iconst.i32 0
  v31 = iconst.i32 -1
  v32 = iconst.i32 384
  v33 = iconst.i32 127
  v34 = shl v13, v24
  jump b2(v30, v12, v13)
b2(v40: i32, v41: i32, v42: i32):
  v43 = cmp.ult v40, v32
  br v43, b3, b10
b3:
  v44 = cmp.ugt v41, v33
  br v44, b10, b4
b4:
  v45 = and v41, v8
  v46 = zext.i64 v45
  v47 = addr v3 + v46 * 4 + 0
  v48 = load.i32 v47 + 0 align 4
  v49 = cmp.eq v48, v42
  br v49, b5, b6
b5:
  v50 = add v40, v24
  jump b11(v50)
b6:
  v51 = add v41, v34
  v52 = add v51, v31
  v53 = add v42, v41
  v54 = add v53, v14
  v55 = add v54, v13
  v56 = add v40, v24
  jump b2(v56, v52, v55)
b10:
  jump b11(v30)
b11(v60: i32):
  store v60, v7 + 0 align 4
  jump b9";
    let k = asks_ranges(body);
    let w = whole(&k).unwrap();
    let (s, _) = w.given(&k.given).unwrap();
    let sums = common::orders(&s.words).skip_while(|o| *o != LOOP_MERGE).filter(|o| *o == ADD).count();
    stays_inside(k);
    assert_eq!(sums, 4);
}

fn passes_over(order: &str, step: i32, off: i32, asks: [&str; 2], pairs: &[i32; 16], lens: [u32; 2]) -> Kernel {
    let text = format!("func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v80: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b9
b1:
  v6 = zext.i64 v0
  v7 = addr v2 + v6 * 4 + 0
  v10 = load.i32 v1 + 16 align 4
  v11 = load.i32 v1 + 20 align 4
  v12 = zext.i64 v10
  v13 = zext.i64 v11
  v14 = iconst.i32 7
  v15 = and v0, v14
  v16 = zext.i64 v15
  v17 = addr v3 + v16 * 8 + 0
  v18 = load.i32 v17 + 0 align 4
  v19 = load.i32 v17 + 4 align 4
  v20 = iconst.i32 0
  v21 = iconst.i32 1
  v22 = iconst.i32 {step}
  v23 = iconst.i32 {off}
  v24 = iconst.i32 3
  v25 = lshr v0, v24
  jump b2(v18, v20)
b2(v40: i32, v41: i32):
  v42 = cmp.{order} v40, v19
  br v42, b3, b8
b3:
  v43 = {}
  br v43, b4, b7(v41)
b4:
  v44 = add v40, v23
  v45 = zext.i64 v44
  v46 = cmp.ult v45, v12
  check.bounds v46
  v47 = addr v80 + v45 * 4 + 0
  v48 = load.i32 v47 + 0 align 4
  v49 = add v41, v48
  v50 = {}
  br v50, b5, b7(v49)
b5:
  v51 = zext.i64 v40
  v52 = cmp.ult v51, v13
  check.bounds v52
  v53 = addr v80 + v51 * 4 + 0
  v54 = load.i32 v53 + 0 align 4
  v55 = mul v49, v54
  jump b7(v55)
b7(v56: i32):
  v57 = add v40, v22
  jump b2(v57, v56)
b8:
  store v41, v7 + 0 align 4
  jump b9
b9:
  ret
}}
", asks[0], asks[1]);
    let pairs: Vec<u8> = pairs.iter().flat_map(|k| k.to_le_bytes()).collect();
    let all: Vec<u8> = (0..16u32).flat_map(|k| (k * 3 + 1).to_le_bytes()).collect();
    kernel(&text, 32, 8, &[(Use::Own, 4, &[0; 128]), (Use::Read, 4, &pairs), (Use::Read, 4, &all)], &lens)
}

fn checks_in_the_warm_loop(k: &Kernel) -> (usize, usize) {
    let w = whole(k).unwrap();
    let (s, _) = w.given(&k.given).unwrap();
    let f = s.ready.module.bodies[dream_ir::FuncId(0)].as_ref().unwrap();
    let cfg = dream_ir::cfg::Cfg::compute(f);
    let loops = dream_ir::cfg::Loops::compute(f, &cfg);
    let leaves = |l: &dream_ir::cfg::Loop| {
        let mut all = 0;
        l.blocks.iter().for_each(|b| f.successors(*b, |t| all += !l.blocks.contains(&t.block) as usize));
        all
    };
    (loops.loops.iter().count(), loops.loops.iter().map(leaves).min().unwrap())
}

#[test]
fn a_loop_that_passes_over_some_asks_for_the_rest_before_it() {
    let pairs = [0, 4, 4, 9, 9, 9, 9, 16, 3, 5, 0, 16, 15, 16, 16, 16];
    let of = |first: &str| passes_over("ult", 1, 0, [first, "cmp.slt v48, v24"], &pairs, [16, 16]);
    assert_eq!(checks_in_the_warm_loop(&of("cmp.ne v40, v25")), (2, 1));
    assert_eq!(checks_in_the_warm_loop(&of("cmp.ult v40, v24")).0, 1, "what is asked of the count itself keeps a place inside");
    assert_eq!(checks_in_the_warm_loop(&of("cmp.ne v40, v20")).0, 1);
}

#[test]
fn random_loops_that_pass_over_some_end_as_the_reference_says() {
    let (first, count) = (setting("OWN_FIRST", 0), setting("OWN_COUNT", 1500));
    let next_seed = AtomicU64::new(first);
    let ran = AtomicU64::new(0);
    std::thread::scope(|s| {
        for _ in 0..setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) {
            s.spawn(|| {
                loop {
                    let seed = next_seed.fetch_add(1, Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    let mut r = Rng::new(seed ^ 0x10ad_0e5f);
                    let mut pairs = [0i32; 16];
                    for p in pairs.chunks_mut(2) {
                        let start = r.pick(&[0, 0, 0, 1, 2, 5, 9, 12, 14, 15, 16, -1, -2, -5, i32::MAX - 3, i32::MAX, i32::MIN, i32::MIN + 2]);
                        let more = r.pick(&[-1, 0, 0, 1, 1, 2, 3, 4, 5, 7, 11]);
                        let end = if more < 0 { start } else { start.wrapping_add(more) };
                        *p.first_mut().unwrap() = start;
                        p[1] = if r.chance(94) || !(-20..20).contains(&start) { end } else { r.pick(&[0, 3, 16]) };
                    }
                    let order = r.pick(&["ult", "ult", "ult", "slt", "ule", "sle"]);
                    let lens = [0; 2].map(|_| r.pick(&[16, 16, 16, 15, 10, 9, 1, 0]));
                    let asks = [0; 2].map(|_| r.pick(&["cmp.ne v40, v25", "cmp.ne v40, v25", "cmp.slt v41, v24", "cmp.ult v40, v24", "cmp.ne v40, v20", "cmp.ne v25, v20", "cmp.eq v40, v25", "cmp.ult v40, v11", "iconst.b1 1"]));
                    let k = passes_over(order, r.pick(&[1, 1, 1, 2, 3]), r.pick(&[0, 0, 0, 1, -1, 2]), asks, &pairs, lens);
                    match strictly(&k) {
                        Ok(Said::Same) => _ = ran.fetch_add(1, Relaxed),
                        Ok(Said::Skipped(_)) => {}
                        Err(e) => panic!("seed {seed}: {e}\n{}", k.module),
                    }
                }
            });
        }
    });
    println!("{} of {count} ran", ran.load(Relaxed));
    assert!(ran.into_inner() * 2 > count);
}

fn reads_of_an_element(first: i32, second: [i32; 2]) -> Kernel {
    let text = format!("func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4) {{
b0:
  v4 = load.i32 v1 + 0 align 4
  v5 = cmp.ult v0, v4
  br v5, b1, b9
b1:
  v6 = zext.i64 v0
  v7 = addr v2 + v6 * 4 + 0
  v10 = load.i32 v1 + 8 align 4
  v12 = zext.i64 v10
  v20 = iconst.i32 0
  v21 = iconst.i32 1
  v22 = iconst.i32 40
  jump b2(v20, v0)
b2(v40: i32, v41: i32):
  v42 = cmp.ult v40, v10
  br v42, b3, b8
b3:
  v45 = zext.i64 v40
  v46 = cmp.ult v45, v12
  check.bounds v46
  v47 = addr v3 + v45 * 32 + {first}
  v48 = load.i32 v47 + 0 align 4
  v49 = add v41, v48
  v50 = cmp.ult v48, v22
  br v50, b4, b7(v49)
b4:
  v51 = zext.i64 v40
  v53 = addr v3 + v51 * 32 + {}
  v54 = load.i32 v53 + 0 align 4
  v55 = addr v3 + v51 * 32 + {}
  v56 = load.i32 v55 + 0 align 4
  v58 = mul v49, v54
  v59 = add v58, v56
  jump b7(v59)
b7(v60: i32):
  v61 = add v40, v21
  jump b2(v61, v60)
b8:
  store v41, v7 + 0 align 4
  jump b9
b9:
  ret
}}
", second[0], second[1]);
    let all: Vec<u8> = (0..32u32).flat_map(|k| (k * 7 % 61).to_le_bytes()).collect();
    kernel(&text, 8, 8, &[(Use::Own, 4, &[0; 32]), (Use::Read, 32, &all)], &[])
}

#[test]
fn an_element_is_read_at_once_where_its_first_part_is_read() {
    const LOAD: u32 = 61;
    let loads = |k: &Kernel| {
        let w = whole(k).unwrap();
        let (s, _) = w.given(&k.given).unwrap();
        common::orders(&s.words).filter(|o| *o == LOAD).count()
    };
    let far = reads_of_an_element(8, [20, 24]);
    let near = reads_of_an_element(8, [0, 4]);
    let same = reads_of_an_element(8, [8, 8]);
    assert_eq!([loads(&far), loads(&near)], [loads(&same) + 2, loads(&same)]);
    for (first, second) in [(8, [0, 4]), (0, [12, 0]), (16, [20, 28]), (28, [16, 28]), (12, [16, 0]), (4, [24, 8])] {
        stays_inside(reads_of_an_element(first, second));
    }
}

#[test]
#[ignore = "a tool that shows something"]
fn one_kernel_of_any_kind() {
    let (before, k) = of_any_kind(setting("FUZZ_FIRST", 0));
    println!("count {} group {} given {:?}\n{}", k.count, k.group, k.given.chunks(4).map(|c| i32::from_le_bytes(c.try_into().unwrap())).collect::<Vec<_>>(), before.module);
    if let Ok(w) = Whole::of(&k, &Target::Direct { exact: false })
        && let Ok((s, _)) = w.given(&k.given)
    {
        println!("{}", s.ready.module);
        std::fs::write("/tmp/one.dxil", &s.bytes).unwrap();
    }
    println!("{:?}", on_a_card(Engine::Direct, &before, &k).map(|_| ()));
}
