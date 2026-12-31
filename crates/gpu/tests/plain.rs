mod common;
use common::{functions, strict};
use common::slices::{Said, Use, generate, kernel, made_plainly, plainly, two_places};
use common::{Programs, Engine, Way, can_run, elements_fill_words, plain, run_on, singled, tamed};
use dream_interp::diff::{Campaign, check_native};
use dream_interp::fuzz::Case;
use dream_interp::rng::Rng;
use dream_gpu::{Target, Tongue, Vulkan};
use dream_ir::cfg::{Cfg, LoopId, Loops};
use dream_ir::parse::parse_module;
use dream_ir::{FuncId, Term, verify};
use std::path::Path;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

static ALONE: Mutex<()> = Mutex::new(());

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}

const HERE: bool = cfg!(all(target_os = "linux", target_arch = "x86_64"));

fn compiler() -> Option<&'static str> {
    ["clang++", "g++"].into_iter().filter(|_| HERE).find(|c| Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success()))
}

fn failures(name: &str, seeds: u64, each: usize, check: &(dyn Fn(u64) -> Result<bool, String> + Sync)) -> (u64, Vec<String>) {
    let Some(compiler) = compiler() else {
        common::skipped("the text for Metal as a plain program", if HERE { "there is no C++ compiler on this system" } else { "it is built and run on x86-64 Linux only" });
        return (0, vec![]);
    };
    let _alone = ALONE.lock().unwrap_or_else(|e| e.into_inner());
    let jobs = setting("FUZZ_THREADS", std::thread::available_parallelism().map_or(4, |n| n.get() as u64)) as usize;
    let (first, count) = (setting("FUZZ_FIRST", 0), setting("FUZZ_COUNT", seeds));
    let over = |f: &(dyn Fn(u64) + Sync)| {
        let next = AtomicU64::new(first);
        std::thread::scope(|s| {
            for _ in 0..jobs {
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(s, || {
                        loop {
                            let seed = next.fetch_add(1, Relaxed);
                            if seed >= first + count {
                                return;
                            }
                            f(seed);
                        }
                    })
                    .unwrap();
            }
        });
    };
    over(&|seed| _ = check(seed));
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("plain-{name}-{}", std::process::id()));
    plain::run_all_asked(&dir, compiler, jobs, each);
    let (ran, failed) = (AtomicU64::new(0), Mutex::new(vec![]));
    over(&|seed| match check(seed) {
        Ok(true) => _ = ran.fetch_add(1, Relaxed),
        Ok(false) => {}
        Err(e) if e.contains(plain::TOO_LONG) => {}
        Err(e) => failed.lock().unwrap().push(format!("{name} {seed}: {e}")),
    });
    let mut failed = failed.into_inner().unwrap();
    failed.sort_by_key(|f| f.len());
    failed.truncate(5);
    if failed.is_empty() {
        _ = std::fs::remove_dir_all(dir);
    }
    println!("{name}: {} of {count} ran", ran.load(Relaxed));
    (ran.into_inner(), failed)
}

fn fitted(c: Case, seed: u64) -> Option<(Case, Way)> {
    let mut c = c;
    let way = if seed % 2 == 0 { Way::Plain } else { Way::Optimized };
    singled(&mut c.module);
    tamed(&mut c.module, Engine::Plain);
    let fill = c.module.bodies[c.entry].as_ref().is_some_and(|f| f.insts.len() % 4 != 0);
    elements_fill_words(&mut c.module, c.entry, fill);
    (verify::module(&c.module).is_ok() && can_run(&c, way)).then_some((c, way))
}

fn campaign(name: &str, c: Campaign) {
    let (_, failed) = failures(name, 200, 50, &|seed| {
        let Some((c, way)) = fitted(c.case(seed), seed) else { return Ok(false) };
        check_native(&c, &|m, f, mem| run_on(Engine::Plain, m, f, mem, way)).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

fn part_of_a_list(seed: u64) -> String {
    let mut r = Rng::new(seed ^ 0x7061_7274);
    let mut t = String::from("
func @main(v0: ptr) -> i64 export {
b0:
  v1 = load.i32 v0 + 192 align 4
  v2 = load.i32 v0 + 196 align 4
  v3 = iconst.i32 15
  v4 = and v1, v3
  v5 = and v2, v3
  v6 = iconst.i32 0
  v7 = iconst.i32 1
  v8 = iconst.i32 255
  v9 = fconst.f32 0x437f0000
  v10 = fconst.f32 0x0
");
    let starts_apart = r.chance(20);
    if r.chance(80) {
        t += "  v11 = cmp.ne v5, v6\n  br v11, b1, b3(v6, v10)\nb1:\n";
    }
    t += if starts_apart { "  jump b2(v7, v6, v10)\n" } else { "  jump b2(v6, v6, v10)\n" };
    let place = if r.chance(50) { "add v4, v20" } else { "add v20, v4" };
    t += &format!("b2(v20: i32, v21: i32, v22: f32):\n  v23 = {place}\n  v24 = zext.i64 v23\n  v25 = addr v0 + v24 * 4 + {}\n  v26 = load.i32 v25 + 0 align 4\n", 4 * r.below(20));
    let mut sum = String::from("v22");
    let mut v = 30;
    for k in 0..4 {
        if r.chance(85) {
            let (at, all) = (r.pick(&[k * 8, k * 8, k * 8, 4]), if r.chance(90) { "v9" } else { "v27" });
            if all == "v27" {
                t += &format!("  v{v} = fconst.f32 0x43800000\n");
            }
            let by = if all == "v27" { format!("v{v}") } else { "v9".into() };
            v += 1;
            t += &format!("  v{v} = iconst.i32 {at}\n  v{} = lshr v26, v{v}\n  v{} = and v{}, v8\n  v{} = uitofp.f32 v{}\n  v{} = fdiv v{}, {by}\n  v{} = fadd {sum}, v{}\n", v + 1, v + 2, v + 1, v + 3, v + 2, v + 4, v + 3, v + 5, v + 4);
            sum = format!("v{}", v + 5);
            v += 6;
        }
    }
    let mixed = r.pick(&["v26", "v26", "v23", "v20"]);
    let (one, other) = r.pick(&[("ult v90, v5", true), ("ult v90, v5", true), ("ne v90, v5", true), ("uge v90, v5", false), ("ult v5, v90", false), ("ult v20, v5", true)]);
    let ways = if other { format!("b2(v90, v91, {sum}), b3(v91, {sum})") } else { format!("b3(v91, {sum}), b2(v90, v91, {sum})") };
    t += &format!("  v90 = add v20, v7\n  v91 = xor v21, {mixed}\n  v93 = iconst.i32 20\n  v94 = cmp.ult v20, v93\n  br v94, b4, b3(v91, {sum})\nb4:\n  v92 = cmp.{one}\n  br v92, {ways}\n");
    t + "b3(v95: i32, v96: f32):\n  store v95, v0 + 200 align 4\n  store v96, v0 + 204 align 4\n  v97 = iconst.i64 0\n  ret v97\n}\n"
}

#[test]
fn parts_of_lists_and_shares_of_a_word_as_metal_do_what_is_defined() {
    let (at_once, places) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("parts", 600, 80, &|seed| {
        let mut r = Rng::new(seed);
        let module = parse_module(&part_of_a_list(seed)).unwrap();
        let mem = (0..256).map(|_| r.below(256) as u8).collect();
        let mut c = Case { module, entry: FuncId(0), mem };
        let way = if seed % 2 == 0 { Way::Plain } else { Way::Optimized };
        elements_fill_words(&mut c.module, c.entry, true);
        if !can_run(&c, way) {
            return Ok(false);
        }
        let dream_gpu::Code::Text(text) = common::written(&c.module.to_string(), &Target::Text(Tongue::Metal), way) else { unreachable!() };
        at_once.fetch_add(text.contains("unpack_unorm4x8_to_float(") as u64, Relaxed);
        places.fetch_add(!text.lines().any(|l| l.trim_start().starts_with('v') && l.contains(" = v") && l.matches(" + v").count() == 1 && l.ends_with(';') && !l.contains("0f")) as u64, Relaxed);
        check_native(&c, &|m, f, mem| run_on(Engine::Plain, m, f, mem, way)).map(|_| true)
    });
    println!("{} words taken apart at once, {} without a sum of place and number", at_once.load(Relaxed) / 2, places.load(Relaxed) / 2);
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || at_once.load(Relaxed) > 100 && places.load(Relaxed) > 100);
}

#[test]
fn numbers_of_two_bytes_as_metal_are_what_the_processor_makes_of_them() {
    let (joined, fused, held) = (AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("halves", 1200, 80, &|seed| {
        let mut r = Rng::new(seed);
        let mut called = parse_module(&common::half::generate(seed)).unwrap();
        elements_fill_words(&mut called, FuncId(0), true);
        let mut module = called.clone();
        dream_gpu::half::write_out(&mut module);
        dream_gpu::half::stay(&mut called);
        verify::module(&module).unwrap();
        let c = Case { module, entry: FuncId(0), mem: (0..256).map(|_| r.below(256) as u8).collect() };
        let way = if seed % 2 == 0 { Way::Plain } else { Way::Optimized };
        let dream_gpu::Code::Text(text) = common::written(&called.to_string(), &Target::Text(Tongue::Metal), way) else { unreachable!() };
        joined.fetch_add(text.lines().any(|l| l.matches("half(").count() > 1 && !l.contains("fma(")) as u64, Relaxed);
        fused.fetch_add(text.contains("fma(") as u64, Relaxed);
        held.fetch_add(text.contains(" saturate(") as u64 | text.contains("(saturate(") as u64, Relaxed);
        check_native(&c, &|_, f, mem| run_on(Engine::Plain, &called, f, mem, way)).map(|_| true)
    });
    let [joined, fused, held] = [joined, fused, held].map(|n| n.into_inner() / 2);
    println!("{joined} with steps of `half`, {fused} with a product and a sum at once, {held} held from 0 to 1");
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || ran > 1000 && joined > 300 && fused > 100 && held > 50);
}

#[test]
fn parts_that_go_round_past_the_last_number_end_at_their_end_as_metal() {
    let programs = common::around::programs();
    let parts = common::around::PARTS;
    for (name, text) in programs.iter().filter(|p| !p.0.contains("of places")) {
        let dream_gpu::Code::Text(made) = common::written(text, &Target::Text(Tongue::Metal), Way::Optimized) else { unreachable!() };
        let turns = &made[made.rfind("while (true)").unwrap()..];
        let loops = if name.ends_with("asked for") { 2 } else { 1 };
        assert_eq!((turns.matches(" + ").count(), made.matches("while (true)").count()), (2, loops), "{name}: {made}");
    }
    let (ran, failed) = failures("around", (programs.len() * parts.len() * 2) as u64, 80, &|seed| {
        let (way, rest) = (if seed % 2 == 0 { Way::Plain } else { Way::Optimized }, seed as usize / 2);
        let mut module = parse_module(&programs[rest / parts.len() % programs.len()].1).unwrap();
        elements_fill_words(&mut module, FuncId(0), true);
        let c = Case { module, entry: FuncId(0), mem: common::around::memory(parts[rest % parts.len()]) };
        check_native(&c, &|m, f, mem| run_on(Engine::Plain, m, f, mem, way)).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn kernels_over_slices_as_metal_do_what_is_defined() {
    let (ran, failed) = failures("slices", 600, 80, &|seed| {
        plainly(&generate(seed)).map(|s| matches!(s, Said::Same))
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn a_turn_over_a_part_that_is_told_behind_the_loop_does_what_is_defined() {
    let (told, halves) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("turns", 800, 80, &|seed| {
        let before = common::turns::generate(seed);
        let mut k = before.clone();
        if seed % 4 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        if let dream_gpu::Code::Text(text) = common::slices::text_of(&k)? {
            let lines: Vec<&str> = text.lines().collect();
            let deep = |l: &str| l.len() - l.trim_start().len();
            let is_told_behind = lines.iter().position(|l| l.trim() == "while (true) {").is_some_and(|at| {
                let end = at + lines[at..].iter().position(|l| l.trim() == "}" && deep(l) == deep(lines[at])).unwrap();
                let (turn, rest) = (lines[at + 1..end].join("\n"), &lines[end + 1..]);
                turn.contains("while (true)") && !turn.contains("atomic_store") && rest.len() > 1 && rest[0].contains("if (v") && rest[1].contains("atomic_store")
            });
            told.fetch_add(is_told_behind as u64, Relaxed);
            halves.fetch_add(text.contains("uint(ushort(") as u64, Relaxed);
        }
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} told behind the loop, {} divide halves", told.load(Relaxed), halves.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || told.load(Relaxed) > 600 && halves.load(Relaxed) > 100);
}

#[test]
fn what_one_question_covers_is_read_at_once_and_nothing_else() {
    let (at_once, many) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("corners", 800, 80, &|seed| {
        let before = common::corners::generate(seed);
        let mut k = before.clone();
        if seed % 4 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        if let dream_gpu::Code::Text(text) = common::slices::text_of(&k)? {
            let reads = |t: &str| t.matches(" = b1[").count();
            if let Some((ahead, _)) = text.split_once("atomic_store").filter(|_| reads(&text) > 1) {
                many.fetch_add(1, Relaxed);
                at_once.fetch_add((reads(ahead) == reads(&text)) as u64, Relaxed);
            }
        }
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} of {} read all at once", at_once.load(Relaxed), many.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || at_once.load(Relaxed) * 10 > many.load(Relaxed) * 8);
}

fn asked_after(first: &str, rest: &str) -> String {
    format!(
        "func @shader(v0: i32, v1: ptr noalias nonnull, v2: ptr noalias nonnull align 4, v3: ptr noalias nonnull align 4, v4: ptr nonnull align 4) {{
b0:
  v5 = load.i32 v1 + 0 align 4
  v6 = cmp.ult v0, v5
  br v6, b1, b5
b1:
  v7 = load.i32 v1 + 8 align 4
  v8 = load.i32 v1 + 16 align 4
  v9 = zext.i64 v0
  v10 = addr v2 + v9 * 4 + 0
  v11 = iconst.i32 1
  v12 = iconst.i32 2
{first}  br v13, b3, b2
b2:
{rest}  br v20, b3, b4
b3:
  store v11, v10 + 0 align 4
  jump b5
b4:
  store v12, v10 + 0 align 4
  jump b5
b5:
  ret
}}
"
    )
}

#[test]
fn a_part_of_a_question_that_must_wait_is_asked_after_the_part_before_it() {
    let reads = "  v14 = addr v3 + v9 * 4 + 0\n  v15 = load.i32 v14 + 0 align 4\n  v20 = cmp.ult v15, v8\n";
    let divides = "  v14 = udiv v8, v23\n  v20 = cmp.ult v14, v12\n";
    let adds = "  v14 = armw.add v4, v11 relaxed\n  v20 = cmp.ult v14, v8\n";
    let sums = "  v14 = add v0, v8\n  v15 = mul v14, v12\n  v16 = xor v15, v7\n  v17 = add v16, v11\n  v18 = xor v17, v8\n  v19 = add v18, v0\n  v20 = cmp.ult v19, v8\n";
    let behind_the_end = "  v13 = cmp.ule v7, v0\n";
    let where_nothing_is = "  v21 = iconst.i32 0\n  v22 = iconst.i32 3\n  v23 = and v0, v22\n  v13 = cmp.eq v23, v21\n";
    let all = [(behind_the_end, reads, Some("b1[")), (where_nothing_is, divides, Some(" / ")), (behind_the_end, adds, Some("atomic_fetch_add")), (behind_the_end, sums, None)];
    let lists = [(0usize, 5u32), (1, 5), (3, 5), (8, 0), (8, 9), (8, u32::MAX)];
    let (_, failed) = failures("asked", 24, 24, &|seed| {
        let ((first, rest, what), (len, limit)) = (all[seed as usize % 4], lists[seed as usize / 4 % 6]);
        let list: Vec<u8> = (0..len as u32).flat_map(|k| (k * 3 % 7).to_le_bytes()).collect();
        let k = kernel(&asked_after(first, rest), 8, 4, &[(Use::Own, 4, &[0; 32]), (Use::Read, 4, &list), (Use::Adds, 4, &[0; 4])], &[limit]);
        let dream_gpu::Code::Text(text) = common::slices::text_of(&k)? else { unreachable!() };
        let body = &text[text.find("kernel void").unwrap()..];
        let deep = |l: &str| l.len() - l.trim_start().len();
        if let Some(what) = what {
            let at = body.find(what).ok_or_else(|| format!("no {what} in\n{text}"))?;
            let own = deep(body[body[..at].rfind('\n').unwrap() + 1..].lines().next().unwrap());
            if !body[..at].lines().any(|l| l.trim_start().starts_with("if (") && !l.contains("(true)") && deep(l) < own) {
                return Err(format!("{what} waits for no question:\n{text}"));
            }
        } else if body.replace("if (true)", "").matches("if (").count() != 1 {
            return Err(format!("more than one question:\n{text}"));
        }
        common::slices::strictly(&k)?;
        made_plainly(&k, &k).map(|s| matches!(s, Said::Same))
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn kernels_at_the_ends_of_what_they_read_as_metal_do_what_is_defined() {
    let stopped = AtomicU64::new(0);
    let (ran, failed) = failures("ends", 800, 80, &|seed| {
        let before = common::ends::generate(seed);
        let mut k = before.clone();
        if seed % 4 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        stopped.fetch_add(common::slices::expected(&before).is_ok_and(|e| !e.traps.is_empty()) as u64, Relaxed);
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} of {ran} stop", stopped.load(Relaxed) / 2);
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

#[test]
fn a_question_that_nothing_rests_on_is_asked_at_the_end() {
    let (at_the_end, free, told) = (AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("last", 1600, 100, &|seed| {
        let before = common::last::generate(seed);
        let mut k = before.clone();
        if seed % 5 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        if let dream_gpu::Code::Text(text) = common::slices::text_of(&k)?
            && common::last::is_free(seed)
            && let Some(asked) = text.rfind("atomic_store")
        {
            free.fetch_add(1, Relaxed);
            at_the_end.fetch_add(text.rfind("b0[").is_some_and(|p| p < asked) as u64, Relaxed);
        }
        told.fetch_add(common::slices::expected(&before).is_ok_and(|e| !e.traps.is_empty()) as u64, Relaxed);
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} of {} ask at the end, {} fail", at_the_end.load(Relaxed), free.load(Relaxed), told.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || at_the_end.load(Relaxed) * 10 > free.load(Relaxed) * 7);
}

fn never_read(text: &str) -> Vec<String> {
    let words = |t: &str| t.split(|c: char| !c.is_ascii_alphanumeric() && c != '_').map(String::from).collect::<Vec<_>>();
    let is_name = |w: &str| w.strip_prefix('v').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
    let (mut named, mut read) = (vec![], std::collections::HashSet::new());
    for line in text.lines() {
        let does = line.contains('(') || line.contains("return ");
        let (to, from) = line.split_once(" = ").unwrap_or(if does { ("", line) } else { (line, "") });
        named.extend(words(to).into_iter().filter(|w| is_name(w)));
        read.extend(words(from));
        if to.contains(['[', '(']) {
            read.extend(words(to));
        }
    }
    named.sort();
    named.dedup();
    named.retain(|n| !read.contains(n));
    named
}

#[test]
fn nothing_is_written_that_nobody_reads() {
    for is_picture in [true, false] {
        for seed in 0..setting("FUZZ_COUNT", 2000) {
            let text = functions::written(&functions::generate(seed, is_picture), Tongue::Metal).unwrap().text;
            let left = never_read(&text);
            assert!(left.is_empty(), "seed {seed}: {left:?}\n{text}");
        }
    }
}

#[test]
fn a_place_held_between_two_ends_is_worked_out_in_two_steps_and_a_sum() {
    let (short, plain) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("clamped", 1600, 100, &|seed| {
        let before = common::clamped::generate(seed);
        let mut k = before.clone();
        if seed % 5 != 4 {
            dream_gpu::simplified(&mut k.module);
        }
        if let dream_gpu::Code::Text(text) = common::slices::text_of(&k)?
            && common::clamped::is_plain(seed)
            && text.contains("while (true)")
        {
            plain.fetch_add(1, Relaxed);
            short.fetch_add(text.lines().all(|l| !l.contains("min(") || !l.contains(" - ") && !l.contains("+ 429496729")) as u64, Relaxed);
        }
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} of {} take nothing away in the loop, {ran} ran", short.load(Relaxed), plain.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || short.load(Relaxed) * 10 > plain.load(Relaxed) * 7);
}

#[test]
fn what_a_run_that_failed_left_is_no_place_to_read_from() {
    let left = |seed: u64| -> Result<(common::slices::Kernel, Vec<u8>, bool), String> {
        let k = common::last::generate(seed * 2);
        let (slices, trouble) = common::slices::left_by(&k)?;
        Ok((k, slices[0].clone(), trouble != 0))
    };
    let (first, failed) = failures("left", 400, 100, &|seed| left(seed).map(|_| true));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let stopped = AtomicU64::new(0);
    let (ran, failed) = failures("next", 400, 100, &|seed| {
        let (k, list, fails) = left(seed)?;
        let next = common::last::reads_what_is_left(&k, list);
        let stops = common::slices::expected(&next)?.traps.len() as u64;
        stopped.fetch_add(stops.min(fails as u64), Relaxed);
        made_plainly(&next, &next).map(|s| matches!(s, Said::Same))
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    println!("{first} and {ran} ran, the second stopped {} times behind one that failed", stopped.load(Relaxed));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || first == 0 || ran == 0 || stopped.load(Relaxed) > 20);
}

#[test]
fn the_furthest_of_a_row_is_asked_for_alone() {
    let (alone, all) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures("rows", 1200, 120, &|seed| {
        let before = common::rows::generate(seed);
        let mut k = before.clone();
        if seed % 3 != 0 {
            dream_gpu::simplified(&mut k.module);
        }
        if let dream_gpu::Code::Text(text) = common::slices::text_of(&k)? {
            all.fetch_add(text.contains("atomic_store") as u64, Relaxed);
            alone.fetch_add((text.contains("atomic_store") && !text.contains("max(")) as u64, Relaxed);
        }
        made_plainly(&before, &k).map(|s| matches!(s, Said::Same))
    });
    println!("{} of {} ask for one place alone", alone.load(Relaxed), all.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(std::env::var_os("FUZZ_COUNT").is_some() || ran == 0 || alone.load(Relaxed) * 2 > all.load(Relaxed));
}

const CALLED_ONLY_FOR_ITS_CHECKS: [u64; 2] = [1196, 1675];
const WOVEN_OF_THE_SAME_VALUES: [u64; 2] = [1229278, 1241555];
const TELLS_THE_FIRST_OF_TWO_ASSERTIONS: [u64; 1] = [1443340];
const LOOPS_FOR_ALL_LANES_ONLY_WHEN_IT_DROPS: [u64; 1] = [4759];

fn functions_do_what_is_defined(name: &str, is_picture: bool) {
    let (own, go_on) = (AtomicU64::new(0), AtomicU64::new(0));
    let (ran, failed) = failures(name, 600, 60, &|seed| {
        let seed = CALLED_ONLY_FOR_ITS_CHECKS.iter().chain(&WOVEN_OF_THE_SAME_VALUES).chain(&TELLS_THE_FIRST_OF_TWO_ASSERTIONS).chain(&LOOPS_FOR_ALL_LANES_ONLY_WHEN_IT_DROPS).nth(seed as usize).copied().unwrap_or(seed);
        let got = std::panic::catch_unwind(|| functions::plainly(seed, is_picture)).unwrap_or_else(|_| Err("the compiler fails".into()))?;
        if let Some((many, goes_on)) = got {
            own.fetch_add(many as u64, Relaxed);
            go_on.fetch_add(goes_on as u64, Relaxed);
        }
        Ok(got.is_some())
    });
    println!("{name}: {} functions, {} go on after a trouble", own.load(Relaxed), go_on.load(Relaxed));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn functions_of_kernels_as_metal_do_what_is_defined() {
    functions_do_what_is_defined("functions", false);
}

#[test]
fn functions_of_pictures_as_metal_do_what_is_defined() {
    functions_do_what_is_defined("pictures", true);
}

#[test]
fn programs_as_metal_do_what_is_defined() {
    campaign("programs", Programs::new(0, 0));
}

#[test]
fn kernels_as_metal_do_what_is_defined() {
    campaign("kernels", Programs::kernels(0, 0));
}

#[test]
fn edges_as_metal_do_what_is_defined() {
    campaign("edges", Programs::edges(0, 0));
}

#[test]
fn natives_as_metal_do_what_is_defined() {
    campaign("natives", Programs::native(0, 0));
}

#[test]
fn places_counted_from_below_nothing_as_metal_do_what_is_defined() {
    let (ran, failed) = failures("places", 200, 50, &|seed| {
        let mut c = common::signs::generate(seed);
        elements_fill_words(&mut c.module, c.entry, seed % 4 != 0);
        let way = if seed % 2 == 0 { Way::Plain } else { Way::Optimized };
        if !can_run(&c, way) {
            return Ok(false);
        }
        check_native(&c, &|m, f, mem| run_on(Engine::Plain, m, f, mem, way)).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn an_element_is_read_again_after_a_byte_of_it_is_written() {
    let (_, failed) = failures("bytes", 192, 80, &|seed| {
        let (byte, before, twice) = (seed % 16, (seed / 16 % 4) as usize, seed / 64 % 3);
        let loads: Vec<String> = (0..4).map(|k| format!("v3{k} = load.i32 v20 + {} align 4\n  ", k * 4)).collect();
        let body = format!("{}v34 = iconst.i8 9\n  store v34, v21 + {byte}\n  {}", loads[..before].concat(), loads[before..].concat());
        let (other, j) = [("v2", 1), ("v2", 2), ("v3", 1)][twice as usize];
        match plainly(&two_places(body.trim_end(), other, 1, j))? {
            Said::Same => Ok(true),
            Said::Skipped(why) => Err(format!("left out: {why}")),
        }
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

const CALLED_IN_SOME_TURNS: &str = "
func @narrowed(v0: i32) -> i32 noinline {
b0:
  v1 = iconst.i32 5
  v2 = cmp.ne v0, v1
  check.assert v2
  v3 = mul v0, v0
  v4 = xor v3, v1
  ret v4
}

func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = iconst.i32 7
  v8 = and v3, v7
  v15 = load.i32 v2 + 8 align 4
  jump b1(v5, v5)
b1(v9: i32, v10: i32):
  v11 = cmp.ult v9, v8
  br v11, b2, b3
b2:
  v16 = cmp.ne v9, v15
  check.bounds v16
  v12 = call @narrowed(v4)
  v13 = add v10, v12
  v14 = add v9, v6
  jump b1(v14, v13)
b3:
  store v10, v0 + 0 align 4
  store v8, v0 + 4 align 4
  store v5, v0 + 8 align 4
  store v5, v0 + 12 align 4
  ret
}
";

#[test]
fn a_function_stops_only_where_it_is_called() {
    let (_, failed) = failures("called", 1, 1, &|_| {
        let p = functions::kernel_of(CALLED_IN_SOME_TURNS, &[[0, 5, 0, 0, 0, 0], [3, 5, 0, 0, 0, 0], [3, 5, 1, 0, 0, 0], [3, 4, 1, 0, 0, 0], [3, 4, 9, 0, 0, 0]]);
        functions::plainly_of(&p).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
}

const ASKED_BESIDE_THE_END: &str = "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = iconst.i32 15
  v8 = and v3, v7
  v15 = load.i32 v2 + 8 align 4
  jump b1(v5, v5)
b1(v9: i32, v10: i32):
  v16 = cmp.ne v10, v4
  check.bounds v16
  v11 = cmp.ult v9, v8
  br v11, b2, b3
b2:
  v17 = xor v10, v9
  v18 = cmp.ne v17, v15
  check.assert v18
  v13 = add v10, v9
  v14 = add v9, v6
  jump b1(v14, v13)
b3:
  store v10, v0 + 0 align 4
  store v8, v0 + 4 align 4
  store v5, v0 + 8 align 4
  store v5, v0 + 12 align 4
  ret
}
";

#[test]
fn metal_and_direct_ask_a_check_with_the_end_of_the_loop() {
    let p = functions::kernel_of(ASKED_BESIDE_THE_END, &[]);
    let cards = [Target::Text(Tongue::Metal), Target::Direct { exact: true }, Target::Vulkan(Vulkan::default()), Target::Text(Tongue::Wgsl)];
    let asked = cards.map(|to| {
        let ready = functions::made_ready(&p, &to).unwrap();
        let f = ready.function();
        let cfg = Cfg::compute(f);
        let loops = Loops::compute(f, &cfg);
        loops.loops[LoopId(0)].blocks.iter().filter(|b| matches!(f.blocks[**b].term, Term::Br { .. })).count()
    });
    assert_eq!(asked, [1, 1, 2, 2], "questions within the loop, by Metal, Direct3D, Vulkan and the browser");
}

#[test]
fn a_check_beside_the_end_of_a_loop_tells_what_came_first() {
    let given = [[0, 9, 9], [0, 0, 9], [0, 9, 0], [5, 99, 99], [5, 10, 99], [5, 6, 99], [5, 99, 2], [5, 99, 5], [5, 3, 1], [15, 105, 99], [15, 99, 77]];
    let (ran, failed) = failures("beside", 1, 1, &|_| {
        let p = functions::kernel_of(ASKED_BESIDE_THE_END, &given.map(|g| [g[0], g[1], g[2], 0, 0, 0]));
        functions::plainly_of(&p).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn a_name_is_not_given_to_another_value_while_the_next_turn_reads_it() {
    let (ran, failed) = failures("names", 2, 1, &|seed| functions::plainly_of(&common::names::read_behind(seed % 2)).map(|got| got.is_some()));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

#[test]
fn what_a_loop_carries_on_unchanged_keeps_its_name() {
    let module = parse_module(common::names::GIVEN_ITSELF).unwrap();
    let given = Case { module, entry: FuncId(0), mem: (0..128u8).map(|k| k.wrapping_mul(37)).collect() };
    let (_, failed) = failures("itself", 1, 1, &|_| check_native(&given, &|m, f, mem| run_on(Engine::Plain, m, f, mem, Way::Plain)).map(|_| true));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let (ran, failed) = failures("carried", 600, 60, &|seed| {
        let (c, way) = (common::names::carried(seed), if seed % 2 == 0 { Way::Plain } else { Way::Optimized });
        check_native(&c, &|m, f, mem| run_on(Engine::Plain, m, f, mem, way)).map(|_| true)
    });
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 500 || compiler().is_none() || std::env::var_os("FUZZ_COUNT").is_some(), "only {ran} ran");
}

const LISTED: &str = "
func @shader(v0: ptr noalias nonnull align 4, v1: ptr noalias readonly nonnull align 4, v2: ptr noalias nonnull deref 24 align 16) {
b0:
  v3 = load.i32 v2 + 0 align 4
  v4 = load.i32 v2 + 4 align 4
  v5 = iconst.i32 0
  v6 = iconst.i32 1
  v7 = iconst.i32 15
  v8 = and v3, v7
  v9 = addr v1 + 128
  jump b1(v5, v5)
b1(v10: i32, v11: i32):
  v12 = cmp.ult v10, v8
  br v12, b2, b3
b2:
  v13 = zext.i64 v10
  v14 = addr v9 + v13 * 4 + 0
  v15 = load.i32 v14 + 0 align 4
  v16 = cmp.ult v15, v4
  check.bounds v16
  v17 = zext.i64 v15
  v18 = addr v1 + v17 * 8 + 0
  v19 = load.i32 v18 + 4 align 4
  v20 = xor v11, v19
  v21 = add v20, v15
  v22 = add v10, v6
  jump b1(v22, v21)
b3:
  store v11, v0 + 0 align 4
  store v8, v0 + 4 align 4
  store v5, v0 + 8 align 4
  store v5, v0 + 12 align 4
  ret
}
";

#[test]
fn a_loop_over_a_list_ends_at_its_end_and_tells_behind_it() {
    let given = [[0, 16], [0, 0], [1, 0], [9, 0], [15, 16], [15, 15], [15, 14], [15, 6], [15, 5], [5, 6], [4, 5], [3, 1], [1, 5], [1, 6]];
    let mut p = functions::kernel_of(LISTED, &given.map(|g| [g[0], g[1], 0, 0, 0, 0]));
    let places = [5u32, 0, 3, 5, 15, 2, 9, 14, 1, 6, 0, 13, 7, 4, 15, u32::MAX];
    p.cells = (0..32).map(|k| k * 0x0101_6f35).chain(places).chain([0; 16]).flat_map(u32::to_le_bytes).collect();
    let text = functions::written(&p, Tongue::Metal).unwrap().text;
    let (within, behind) = text[text.find("while (true)").unwrap()..].split_once("break;").unwrap();
    let turn = &behind[..behind.find("\n  }\n").unwrap()];
    assert!(within.contains(" | ") && turn.contains("min(") && !turn.contains("return;"), "{text}");
    assert!(text.contains("\n  while (true) {\n"), "the loop is asked for before it: {text}");
    let (ran, failed) = failures("listed", 1, 1, &|_| functions::plainly_of(&p).map(|_| true));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
}

fn written_as(count: u64, generate: fn(u64) -> functions::Program, is_so: fn(&str) -> bool) -> u64 {
    (0..count).filter(|seed| is_so(&functions::written(&generate(*seed), Tongue::Metal).unwrap().text)).count() as u64
}

fn ends_at_its_end(text: &str) -> bool {
    text.split_once("while (true) {").is_some_and(|(before, rest)| {
        let deep = before.len() - before.rfind('\n').unwrap() - 1;
        let within = &rest[..rest.find(&format!("\n{}}}\n", " ".repeat(deep))).unwrap()];
        within.contains(" | ") && within.contains("min(") && !within.contains("return;")
    })
}

#[test]
fn loops_over_lists_tell_what_is_defined() {
    const COUNT: u64 = 300;
    let behind = written_as(COUNT, common::lists::generate, ends_at_its_end);
    let first = written_as(COUNT, common::lists::generate, |text| text.contains("\n  while (true) {\n"));
    let loops = written_as(COUNT, common::lists::generate, |text| text.contains("while (true) {"));
    println!("lists: {behind} of {COUNT} end at their end, {first} of {loops} loops ask first");
    assert!(behind * 10 > COUNT, "too few loops of lists end at their end");
    let (ran, failed) = failures("lists", COUNT, 60, &|seed| functions::plainly_of(&common::lists::generate(seed)).map(|got| got.is_some()));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
    assert!(first * 100 > loops * 65 && first < loops, "{first} of {loops} loops ask first");
}

fn does_turns_again(text: &str) -> bool {
    text.matches("while (true) {").count() > 1 && text.contains("min(") && text.contains(" << ") && text.contains(" + 4294967295u))")
}

fn leaves_without_a_trouble(text: &str) -> bool {
    let all: Vec<&str> = text.lines().collect();
    let deep = |l: &str| l.len() - l.trim_start().len();
    all.iter().enumerate().filter(|(_, l)| l.trim() == "while (true) {").any(|(at, l)| {
        let end = at + all[at..].iter().position(|e| e.trim() == "}" && deep(e) == deep(l)).unwrap();
        let turn = all[at..end].join("\n");
        turn.contains("(uint(true) << ") && !turn.contains("atomic_store")
    })
}

#[test]
fn walks_through_trees_tell_what_is_defined() {
    const COUNT: u64 = 300;
    let again = written_as(COUNT, common::trees::generate, does_turns_again);
    let leaves = written_as(COUNT, common::trees::generate, leaves_without_a_trouble);
    println!("trees: {again} of {COUNT} do a turn again, {leaves} for what a leaf says");
    assert!(again * 10 > COUNT, "too few walks do a turn again");
    let (ran, failed) = failures("trees", COUNT, 60, &|seed| functions::plainly_of(&common::trees::generate(seed)).map(|got| got.is_some()));
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    assert!(ran > 0 || compiler().is_none());
    assert!(leaves * 25 > COUNT, "too few walks do a turn again for what a leaf says");
}

#[test]
fn the_strict_card_settles_special_constants() {
    const TOLD: u32 = 71 | 4 << 16;
    let code = [&[0x0723_0203, 0x1_0600, 0, 9, 0][..], &[TOLD, 5, 1, 0], &[TOLD, 6, 1, 3], &[TOLD, 7, 1, 4], &[3 << 16 | 48, 1, 5], &[3 << 16 | 49, 1, 6], &[4 << 16 | 50, 2, 7, 11]].concat();
    let ops = |given: &[(u32, u32)]| {
        let now = strict::settled(&code, given).unwrap();
        [now[17] & 0xffff, now[20] & 0xffff, now[23] & 0xffff, now[26]]
    };
    assert_eq!(ops(&[]), [41, 42, 43, 11]);
    assert_eq!(ops(&[(0, 0), (3, 1), (4, 12)]), [42, 41, 43, 12]);
    let mut twice = code.clone();
    twice[12] = 0;
    assert!(strict::settled(&twice, &[]).unwrap_err().contains("have the number 0"));
}
