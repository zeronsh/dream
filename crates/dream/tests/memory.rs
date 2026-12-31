#![cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]

use dream_base::par::par_for;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "common/instructions.rs"]
mod instructions;

const ADDRESS_SPACE: i32 = if cfg!(target_os = "freebsd") { 10 } else { 9 };
const ROOM: u64 = 64 << 20;

unsafe extern "C" {
    fn setrlimit(resource: i32, limits: *const [u64; 2]) -> i32;
}

fn built(name: &str, mode: &str) -> PathBuf {
    static BUILT: AtomicUsize = AtomicUsize::new(0);
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join(format!("{name}{mode}-{}", BUILT.fetch_add(1, Ordering::Relaxed)));
    std::fs::create_dir_all(&folder).unwrap();
    let (source, program) = (folder.join(format!("{name}.dream")), folder.join(name));
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(format!("{name}.dream")), &source).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--accept-assume", "--no-cache"]).arg(&source).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    program
}

fn ran_in(room: u64, program: &Path, args: &[&str]) -> Output {
    let mut run = Command::new(program);
    run.args(args);
    unsafe {
        run.pre_exec(move || if setrlimit(ADDRESS_SPACE, &[room, room]) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    loop {
        match run.output() {
            Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => std::thread::yield_now(),
            r => break r.unwrap(),
        }
    }
}

#[test]
fn what_dies_gives_its_memory_back() {
    for mode in ["--debug", "--release"] {
        let program = built("memory", mode);
        for case in ["lists", "words", "texts", "viewed", "unnamed", "read_once", "large", "structs", "walked", "grown", "own_arena"].iter().flat_map(|c| if *c == "grown" { vec![vec![*c]] } else { vec![vec![*c], vec![*c, "heap"]] }) {
            let ran = ran_in(ROOM, &program, &case);
            assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case:?}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[test]
fn what_dies_inside_of_something_goes_back_at_the_end_of_a_turn() {
    let cases = ["map", "list", "lists", "aligned", "shapes", "boxes", "json", "recursion", "deep", "alternation", "generators", "tasks", "failing", "beside_a_look", "beside_a_list", "beside_a_type"];
    for mode in ["--debug", "--release"] {
        let program = built("turns", mode);
        par_for(cases.len(), 1, |i| {
            let ran = ran_in(8 << 20, &program, &[cases[i], "300000"]);
            assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {}: {} {}", cases[i], ran.status, String::from_utf8_lossy(&ran.stderr));
        });
    }
}

#[test]
fn a_list_collected_below_a_shared_arena_lies_where_the_one_it_came_from_lay() {
    let forms = [("collected", "575850000"), ("mapped", "1727550000"), ("filtered", "383922000"), ("handed_on", "575850000"), ("in_a_function", "1727550000"), ("looped", "575850000"), ("left_early", "2500000"), ("summed", "1727550000"), ("narrowed", "7425000"), ("widened", "7425000")];
    for mode in ["--debug", "--release"] {
        let program = built("collected_below_a_shared_arena", mode);
        par_for(forms.len(), 1, |i| {
            let ran = ran_in(8 << 20, &program, &[forms[i].0]);
            assert!(ran.status.success() && ran.stdout == format!("{}\n", forms[i].1).as_bytes(), "{mode} {}: {} {}{}", forms[i].0, ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        });
    }
}

#[test]
fn what_a_closure_took_below_a_shared_arena_goes_back_at_the_end_of_a_turn() {
    let forms = [("counted", "1259614000"), ("shown", "629807000"), ("called", "629807000"), ("numbers", "22010000"), ("a_struct", "651797000"), ("two", "651797000"), ("on_a_way", "315096000"), ("stays", "3339140")];
    for mode in ["--debug", "--release"] {
        let program = built("taken_below_a_shared_arena", mode);
        par_for(forms.len(), 1, |i| {
            let ran = ran_in(32 << 20, &program, &[forms[i].0]);
            assert!(ran.status.success() && ran.stdout == format!("{}\n", forms[i].1).as_bytes(), "{mode} {}: {} {}{}", forms[i].0, ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        });
    }
}

#[test]
fn an_error_that_is_caught_and_a_list_that_is_replaced_go_back() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/dies_in_a_call.dream")).unwrap();
    let main = "    needs Out, Alloc\n{\n    let turns";
    let given = |alloc: &str| text.replace(main, &format!("    needs Out\n{{\n    provide Alloc = {alloc} {{}}\n    let turns"));
    let texts = [("of_its_own", text.clone()), ("arena", format!("use std.alloc.Arena\n{}", given("Arena"))), ("heap", format!("use std.alloc.Heap\n{}", given("Heap")))];
    let cases = ["caught", "dropped", "replaced", "replaced_in_a_loop", "half_made", "left_by_an_error", "of_an_open_type"];
    par_for(cases.len() * texts.len() * 2, 1, |i| {
        let (case, (alloc, text), mode) = (cases[i % cases.len()], &texts[i / cases.len() % texts.len()], ["--debug", "--release"][i / cases.len() / texts.len()]);
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join(format!("dies-{case}-{alloc}{mode}"));
        std::fs::create_dir_all(&folder).unwrap();
        let (source, program) = (folder.join("main.dream"), folder.join("program"));
        std::fs::write(&source, text.replace("sum +%= caught(i)", &format!("sum +%= {case}(i)"))).unwrap();
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache"]).arg(&source).arg("-o").arg(&program).output().unwrap();
        assert!(built.status.success(), "{case} {alloc}: {}", String::from_utf8_lossy(&built.stderr));
        let ran = ran_in(8 << 20, &program, &["500000"]);
        assert!(ran.status.success() && ran.stdout != b"0\n", "{case} {alloc} {mode}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

const KEPT_BESIDE: [&str; 10] = ["unnamed", "named", "replaced", "map_replaced", "grown", "called", "closure", "queue", "lines", "seen"];

fn built_with(case: &str, folder: &str, args: &[&str]) -> PathBuf {
    built_changed(case, folder, args, &|text| text)
}

fn built_changed(case: &str, folder: &str, args: &[&str], changed: &dyn Fn(String) -> String) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join(format!("{folder}-{case}"));
    std::fs::create_dir_all(&folder).unwrap();
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/kept_beside.dream")).unwrap();
    let (source, program) = (folder.join("main.dream"), folder.join("program"));
    std::fs::write(&source, changed(text.replace("{unnamed(args", &format!("{{{case}(args")))).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache"]).args(args).arg(&source).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success() && built.stderr.is_empty(), "{case} {args:?}: {}", String::from_utf8_lossy(&built.stderr));
    program
}

#[test]
fn a_loop_that_keeps_little_gives_back_the_rest_without_being_asked() {
    par_for(2 * KEPT_BESIDE.len(), 1, |i| {
        let (case, mode) = (KEPT_BESIDE[i / 2], ["--debug", "--release"][i % 2]);
        let program = built_with(case, &format!("beside{mode}"), &[mode]);
        let ran = ran_in(8 << 20, &program, &["100000"]);
        assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

#[test]
fn a_loop_that_keeps_little_gives_back_the_rest_where_threads_share_the_memory() {
    par_for(2 * KEPT_BESIDE.len(), 1, |i| {
        let (case, mode) = (KEPT_BESIDE[i / 2], ["--debug", "--release"][i % 2]);
        let program = built_changed(case, &format!("shared{mode}"), &[mode], &|text| text.replace("needs Alloc", "needs shared Alloc"));
        let ran = ran_in(8 << 20, &program, &["100000"]);
        assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

#[test]
fn what_one_thread_makes_and_another_drops_goes_back() {
    for mode in ["--debug", "--release"] {
        let program = built("dropped_by_threads", mode);
        for case in ["pages", "answers", "rounds"] {
            let ran = ran_in(1 << 30, &program, &[case, "1600"]);
            assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[test]
fn a_loop_that_keeps_little_stays_small_in_a_page() {
    const PAGES: &str = "--wasm-max-mem-pages=300";
    let node = include_str!("../src/engine/node.mjs");
    par_for(KEPT_BESIDE.len(), 1, |i| {
        let case = KEPT_BESIDE[i];
        let program = built_with(case, "beside-wasm", &["--release", "--target=wasm32-wasi"]);
        let ran = Command::new("node").args([PAGES, "--no-warnings", "--input-type=module", "-e", node, "--"]).arg(&program).arg("100000").output().unwrap();
        assert!(ran.status.success() && ran.stdout != b"0\n", "{case}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

const BESIDE_C: [&str; 8] = ["listed", "called", "outside", "mapped", "structs", "by_trait", "given", "given_back"];
const SIZES_AND_TURNS: [[&str; 2]; 3] = [["100", "100000"], ["10_000", "3000"], ["100_000", "300"]];

fn built_beside_c(data: &str, name: &str, mode: &str, changed: &dyn Fn(String) -> String) -> (PathBuf, String) {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data").join(data);
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join(format!("{data}{mode}-{name}"));
    std::fs::create_dir_all(&folder).unwrap();
    for file in std::fs::read_dir(from).unwrap() {
        let file = file.unwrap();
        std::fs::write(folder.join(file.file_name()), changed(std::fs::read_to_string(file.path()).unwrap())).unwrap();
    }
    let program = folder.join("program");
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "--accept-assume", "--diagnostics=text"]).arg(folder.join("main.dream")).arg("-o").arg(&program).output().unwrap();
    let told = String::from_utf8(built.stderr).unwrap();
    assert!(built.status.success(), "{mode} {name}: {told}");
    (program, told)
}

#[test]
fn a_turn_beside_c_gives_back_what_c_cannot_keep() {
    par_for(6 * BESIDE_C.len(), 1, |i| {
        let (case, mode, [size, turns]) = (BESIDE_C[i / 6], ["--debug", "--release"][i % 2], SIZES_AND_TURNS[i / 2 % 3]);
        let changed = |text: String| text.replace("{listed(args", &format!("{{{case}(args")).replace("SIZE: usize = 10_000", &format!("SIZE: usize = {size}"));
        let (program, told) = built_beside_c("beside_c", &format!("{case}-{size}"), mode, &changed);
        assert!(told.is_empty(), "{mode} {case}: {told}");
        let ran = ran_in(12 << 20, &program, &[turns]);
        assert!(ran.status.success() && ran.stdout != b"0\n", "{mode} {case} {size}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    });
}

#[test]
fn what_c_keeps_stays() {
    for mode in ["--debug", "--release"] {
        let (program, told) = built_beside_c("kept_by_c", "all", mode, &|text| text);
        assert!(told.matches("W0524").count() == 1 && told.contains("`address.set` hands on an address") && told.contains("more loops of this program do the same"), "{mode}: {told}");
        let ran = Command::new(program).output().unwrap();
        assert!(ran.status.success() && ran.stdout == b"0\n", "{mode}: {} {}", ran.status, String::from_utf8_lossy(&ran.stdout));
    }
}

#[test]
fn a_zeroed_block_that_nobody_touches_costs_no_memory_in_any_round() {
    let program = built("zeroed", "--release");
    let peak = |args: &[&str]| -> u64 {
        let ran = Command::new(&program).args(args).output().unwrap();
        assert!(ran.status.success(), "{args:?}: {}", String::from_utf8_lossy(&ran.stderr));
        String::from_utf8(ran.stdout).unwrap().trim().parse().unwrap()
    };
    for (size, count) in [("1048576", "1"), ("3200000", "4"), ("48000000", "1")] {
        for how in ["heap", "arena", "shared", "kept", "first"] {
            for rounds in ["1", "2", "100"] {
                let used = peak(&[how, size, count, rounds]);
                assert!(used < 8 << 20, "{how}: {count} of {size} bytes, {rounds} rounds: {used} bytes");
            }
        }
        let used = peak(&["filled", size, count, "2000"]);
        assert!(used < 8 << 20, "{count} of {size} bytes, filled in the first rounds only: {used} bytes at the end");
    }
}

#[test]
fn a_list_of_zeros_costs_the_same_whichever_way_its_element_is_written() {
    const MOST_BYTES: u64 = 4 << 20;
    const MOST_INSTRUCTIONS: u64 = 60_000;
    for mode in ["--release", "--small", "--debug"] {
        let program = built("lists_of_defaults", mode);
        for size in ["24", "28", "56", "nested", "own", "const"] {
            for how in ["written", "generic", "named", "resized"] {
                let (ran, instructions) = instructions::counted(|| Command::new(&program).args([size, how]).output().unwrap());
                assert!(ran.status.success(), "{mode} {size} {how}: {}", String::from_utf8_lossy(&ran.stderr));
                let used: u64 = String::from_utf8(ran.stdout).unwrap().trim().parse().unwrap();
                assert!(used < MOST_BYTES, "{mode} {size} {how}: {used} bytes for a list that nobody touched");
                assert!(instructions.is_none_or(|n| n < MOST_INSTRUCTIONS), "{mode} {size} {how}: {instructions:?} instructions for a list that nobody touched");
            }
        }
        let filled = Command::new(&program).args(["28", "marked"]).output().unwrap();
        let used: u64 = String::from_utf8(filled.stdout).unwrap().trim().parse().unwrap();
        assert!(used > 50 << 20, "{mode}: a list of ones took {used} bytes only: this test measures nothing");
    }
}

#[test]
fn a_heap_gets_back_all_of_a_value() {
    let cases = [
        "local", "enum", "temporary", "moved", "index", "assigned", "element", "through", "variable", "ignored", "keys", "same", "pop", "loop", "field", "clear", "truncate", "retain", "clearmap", "compare", "nested", "server", "recursion",
        "names", "deque", "callbacks", "front", "deep", "wide", "perhaps",
    ];
    for mode in ["--debug", "--release"] {
        let program = built("held", mode);
        par_for(cases.len(), 1, |i| {
            let ran = ran_in(8 << 20, &program, &[cases[i], "300000"]);
            assert!(ran.status.success() && !ran.stdout.is_empty(), "{mode} {}: {} {}", cases[i], ran.status, String::from_utf8_lossy(&ran.stderr));
        });
    }
}

#[test]
fn what_runs_in_little_room_runs_in_more() {
    let rooms = [2, 5, 9, 15, 17, 24, 31, 33, 48, 63, 65, 68, 79, 97, 127, 129, 200, 255, 257, 400, 700, 1025, 3000, 5000, 17_000, 40_000, 65_000, 66_000, 131_073, 1_100_000];
    let cases = [("text", "20000", 5), ("text", "900000", 65), ("text", "5000000", 400), ("block", "1000000", 15), ("block", "15000000", 48), ("block", "120000000", 200), ("threads", "20000", 48), ("nested", "100000", 65), ("nested", "1000000", 700)];
    for mode in ["--debug", "--release"] {
        let program = built("room", mode);
        par_for(cases.len(), 1, |i| {
            let (case, size, enough) = cases[i];
            let mut answer = None;
            for room in rooms {
                let ran = ran_in(room << 20, &program, &[case, size]);
                if ran.status.success() {
                    let first = answer.get_or_insert(ran.stdout.clone());
                    assert!(*first == ran.stdout, "{mode} {case} {size} in {room} MB");
                } else {
                    let said = String::from_utf8_lossy(&ran.stderr);
                    assert!(answer.is_none() && room < enough, "{mode} {case} {size} in {room} MB: {} {said}", ran.status);
                }
            }
        });
    }
}

#[test]
fn a_text_without_room_ends_the_program_before_it_reaches_another() {
    for mode in ["--debug", "--release"] {
        let program = built("room", mode);
        par_for(24, 1, |i| {
            let size = (100_000 + i * 97_001).to_string();
            for case in ["text", "nested"] {
                let ran = ran_in(ROOM, &program, &[case, &size]);
                let wanted: &[u8] = if case == "text" { b"1\n" } else { b"0\n" };
                let says = String::from_utf8_lossy(&ran.stderr);
                let is_right = if ran.status.success() { ran.stdout == wanted } else { ran.status.code() == Some(101) && says.starts_with("panic: out of memory: ") };
                assert!(is_right, "{mode} {case} {size}: {} {}{says}", ran.status, String::from_utf8_lossy(&ran.stdout));
            }
            if i >= 12 {
                let ran = ran_in(ROOM, &program, &["nested", &size]);
                assert!(String::from_utf8_lossy(&ran.stderr).contains("a text is longer than the room for texts"), "{mode} {size}");
            }
        });
    }
}

#[cfg(target_os = "linux")]
#[test]
fn lists_of_every_length_that_come_and_go_keep_no_more_after_many_rounds() {
    for mode in ["--debug", "--release", "--small"] {
        let program = built("lists_that_come_and_go", mode);
        for heap in ["heap", "shared_arena", "shared_heap"] {
            let ran = ran_in(u64::MAX, &program, &[heap]);
            let said = String::from_utf8_lossy(&ran.stdout);
            let held: Vec<u64> = said.split_whitespace().filter_map(|n| n.parse().ok()).collect();
            assert!(ran.status.success() && held.len() == 2 && held[0] == 1700 && held[1] <= 12, "{mode} {heap}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn lists_beside_each_other_in_a_chunk_that_a_longer_one_left_stay_what_they_are() {
    for mode in ["-O", "--release", "--small"] {
        let ran = ran_in(u64::MAX, &built("lists_in_a_larger_chunk", mode), &[]);
        assert!(ran.status.success() && ran.stdout == b"0 bytes wrong\n", "{mode}: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_chunk_in_parts_that_the_system_does_not_move_is_copied() {
    for mode in ["--debug", "--release", "--small"] {
        let ran = ran_in(u64::MAX, &built("chunks_in_parts", mode), &[]);
        assert!(ran.status.success() && ran.stdout == b"0\n", "{mode}: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_heap_gives_back_what_a_peak_left_while_the_program_works_on() {
    let program = built("heap_after_a_peak", "--release");
    for largest in ["100", "1000", "16000"] {
        let ran = ran_in(u64::MAX, &program, &[largest]);
        let said = String::from_utf8_lossy(&ran.stdout);
        let held: Vec<u64> = said.split_whitespace().filter_map(|n| n.parse().ok()).collect();
        assert!(ran.status.success() && held.len() == 2 && held[0] >= 95 && held[1] <= 45, "{largest}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn heaps_of_threads_that_end_leave_no_more_after_many_rounds() {
    for (mode, most) in [("--debug", 24), ("--release", 80), ("--small", 24)] {
        let ran = ran_in(u64::MAX, &built("heaps_of_threads_that_end", mode), &[]);
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(ran.status.success() && said.trim().parse::<u64>().is_ok_and(|held| held <= most), "{mode}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn chunks_that_grow_come_from_those_that_wait() {
    for mode in ["--debug", "--release", "--small"] {
        let program = built("chunks_that_grow", mode);
        for (case, most) in [("tasks", 80), ("each", 200), ("threads", 80), ("shared", 320)] {
            let ran = ran_in(u64::MAX, &program, &[case]);
            let said = String::from_utf8_lossy(&ran.stdout);
            assert!(ran.status.success() && said.trim().parse::<u64>().is_ok_and(|held| held <= most), "{mode} {case}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn lists_that_threads_hand_to_each_other_keep_no_more_after_many_rounds() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("handed_over_and_over");
    std::fs::create_dir_all(&folder).unwrap();
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../dreamfuzz/large");
    for file in std::fs::read_dir(from).unwrap().map(|f| f.unwrap().path()).filter(|f| f.is_file()) {
        std::fs::copy(&file, folder.join(file.file_name().unwrap())).unwrap();
    }
    let program = folder.join("large");
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--debug", "--accept-assume", "--no-cache"]).arg(folder.join("large.dream")).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    const ROUNDS: usize = 36;
    const HELD_BY_034: u64 = 238 + 171 + 195;
    let held = std::sync::Mutex::new(Vec::new());
    let seeds = ["9005", "9006", "9007"];
    par_for(seeds.len(), 1, |i| {
        let ran = ran_in(u64::MAX, &program, &["over handed", seeds[i], "60", "3000000", "16"]);
        let said = String::from_utf8_lossy(&ran.stdout);
        let mb: Vec<u64> = said.split_whitespace().filter_map(|n| n.parse::<u64>().ok()).map(|kb| kb / 1024).collect();
        assert!(ran.status.success() && mb.len() == ROUNDS, "{}: {} {said}{}", seeds[i], ran.status, String::from_utf8_lossy(&ran.stderr));
        held.lock().unwrap().push((seeds[i], mb));
    });
    let held = held.into_inner().unwrap();
    let later: u64 = held.iter().map(|(_, mb)| mb[ROUNDS / 2..].iter().sum::<u64>() / (ROUNDS / 2) as u64).sum();
    assert!(later <= HELD_BY_034 * 5 / 4, "{later} MB {held:?}");
}

#[cfg(target_os = "linux")]
#[test]
fn large_lists_of_tasks_on_cores_leave_chunks_that_serve_other_sizes() {
    for mode in ["--debug", "--release", "--small"] {
        let ran = ran_in(u64::MAX, &built("lists_on_cores", mode), &["20"]);
        let said = String::from_utf8_lossy(&ran.stdout);
        assert!(ran.status.success() && said.trim().parse::<u64>().is_ok_and(|held| held <= 150), "{mode}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn threads_and_ended_heaps_keep_little_of_what_was_freed() {
    for mode in ["--debug", "--release"] {
        let program = built("chunks", mode);
        for (case, most) in [("workers", 48), ("large", 8)] {
            let ran = ran_in(u64::MAX, &program, &[case]);
            let said = String::from_utf8_lossy(&ran.stdout);
            let held: Vec<u64> = said.split_whitespace().filter_map(|n| n.parse().ok()).collect();
            assert!(ran.status.success() && held.len() == 2 && held[0] == 35 && held[1] <= most, "{mode} {case}: {} {said}{}", ran.status, String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[test]
fn what_nobody_named_goes_back_at_the_end_of_each_turn() {
    for mode in ["--debug", "--release"] {
        let program = built("unnamed_turns", mode);
        for case in ["kept", "named", "quiet", "arena", "main"] {
            let [few, many] = ["10", "100"].map(|turns| {
                let ran = ran_in(1 << 30, &program, &[case, turns]);
                let said = String::from_utf8_lossy(&ran.stdout).into_owned();
                assert!(ran.status.success(), "{mode} {case}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
                said.split_whitespace().map(|n| n.parse().unwrap()).collect::<Vec<u64>>()
            });
            assert!(few[0] == many[0] && many[1] <= few[1] + 1000, "{mode} {case}: {few:?} KB after 10 turns, {many:?} KB after 100");
        }
    }
}

#[test]
fn what_a_closure_shows_goes_back_in_each_turn() {
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/shown_by_closures.dream")).unwrap();
    let forms: Vec<&str> = text.lines().filter_map(|l| Some(l.trim().strip_prefix('"')?.split_once("\" => ")?.0)).collect();
    assert!(forms.len() == 35, "{forms:?}");
    for mode in ["--debug", "--release"] {
        let program = built("shown_by_closures", mode);
        let peaks = |form: &str| {
            ["1000", "4000"].map(|turns| {
                let ran = ran_in(1 << 30, &program, &[form, turns]);
                assert!(ran.status.success(), "{mode} {form}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
                String::from_utf8_lossy(&ran.stdout).split_whitespace().nth(1).unwrap().parse::<u64>().unwrap()
            })
        };
        let [few, many] = peaks("all");
        assert!(many > few + 40_000, "{mode}: texts that are kept take {few} KB after 1,000 turns, {many} KB after 4,000");
        par_for(forms.len(), 1, |i| {
            let [few, many] = peaks(forms[i]);
            assert!(many <= few + 1000, "{mode} {}: {few} KB after 1,000 turns, {many} KB after 4,000", forms[i]);
        });
    }
}

#[test]
fn a_sort_that_does_not_fit_beside_the_texts_has_room_of_its_own() {
    for mode in ["--debug", "--release"] {
        let program = built("sorted", mode);
        par_for(6, 1, |i| {
            let (room, size) = ([1 << 30, 4 << 30][i % 2], [2000, 200_000, 1_500_000][i / 2].to_string());
            let ran = ran_in(room, &program, &[&size]);
            assert!(ran.status.success() && ran.stdout == b"0\n", "{mode} {size} in {room}: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        });
    }
}

#[test]
fn a_text_that_a_call_made_changes_where_it_is() {
    for mode in ["--debug", "--release"] {
        let program = built("made_for_one_call", mode);
        for case in ["lower", "upper", "list", "may_fail"].iter().flat_map(|c| [vec![*c], vec![*c, "heap"]]) {
            let ran = ran_in(ROOM, &program, &case);
            assert!(ran.status.success() && ran.stdout == b"30000000\n", "{mode} {case:?}: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[test]
fn a_stable_sort_has_room_aside_for_half_of_the_values() {
    for mode in ["--debug", "--release"] {
        let program = built("rows", mode);
        for case in ["order", "turned", "key"] {
            let ran = ran_in(46 << 20, &program, &[case]);
            assert!(ran.status.success() && ran.stdout == b"262143\n", "{mode} {case}: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        }
    }
}

#[test]
fn a_checked_program_reserves_much_and_keeps_little() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("reserved");
    std::fs::create_dir_all(&folder).unwrap();
    let (source, program) = (folder.join("reserved.dream"), folder.join("reserved"));
    std::fs::copy(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data/reserved.dream"), &source).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--debug", "--accept-assume", "--no-cache"]).arg(&source).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let ran = ran_in(8 << 30, &program, &[]);
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    let most: u64 = String::from_utf8_lossy(&ran.stdout).trim().parse().unwrap();
    assert!(most < 40_000, "{most} KB");
}

#[test]
fn a_value_that_is_shown_where_it_lies_is_looked_at_like_one_that_is_loaded() {
    let program = built("shown_where_it_lies", "--debug");
    let source = program.with_extension("dream");
    let ways = ["field", "argument", "view", "pattern", "number", "text", "load"];
    let states = [("nothing", ""), ("freed", "bytes that were freed"), ("never written", "bytes that nothing was written to"), ("past the end", "bytes past the end of their object")];
    par_for(2 * ways.len() * states.len(), 1, |i| {
        let (way, (state, told)) = (ways[i / 2 % ways.len()], states[i / 2 / ways.len()]);
        let ran = match i % 2 {
            0 => Command::new(&program).args([state, way]).output().unwrap(),
            _ => Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "--interp", "--accept-assume", "--no-cache"]).arg(&source).args([state, way]).output().unwrap(),
        };
        let said = String::from_utf8_lossy(&ran.stderr);
        assert!(ran.status.success() == told.is_empty() && said.contains(told), "{state} {way} {}: {} {said}", ["built", "interp"][i % 2], ran.status);
    });
}

#[test]
fn a_checked_program_may_hold_more_than_can_be_watched() {
    let ran = Command::new(built("vast", "--debug")).output().unwrap();
    assert!(ran.status.success() && ran.stdout == b"8\n", "{} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
}

#[test]
fn of_two_threads_that_give_a_block_back_at_the_same_moment_the_second_is_told() {
    const TIMES: usize = 24;
    let program = built("given_back_by_two_threads", "--debug");
    for i in 0..TIMES {
        let ran = Command::new(&program).output().unwrap();
        let told = String::from_utf8_lossy(&ran.stderr);
        assert!(!ran.status.success() && told.contains("freeing 64 bytes a second time"), "run {i}: {} {}{told}", ran.status, String::from_utf8_lossy(&ran.stdout));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_thread_that_rests_gives_back_what_its_heap_does_not_use() {
    let program = built("rests", "--release");
    let ways = ["pause", "short_pauses", "call", "child", "read", "threads", "lock", "none"];
    par_for(ways.len(), 1, |i| {
        let how = ways[i];
        let mut run = Command::new(&program).arg(how).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn().unwrap();
        let mut typed = run.stdin.take().unwrap();
        if how == "read" {
            std::thread::sleep(std::time::Duration::from_millis(1600));
        }
        let _ = std::io::Write::write_all(&mut typed, b"a line\n");
        drop(typed);
        let ran = run.wait_with_output().unwrap();
        let said = String::from_utf8(ran.stdout).unwrap();
        let told: Vec<&str> = said.split_whitespace().collect();
        let kilobytes = |k: usize| told[k].parse::<usize>().unwrap();
        assert!(ran.status.success() && told.len() == 4 && told[3] == "true", "{how}: {} {said}", ran.status);
        assert!(kilobytes(0) > 50_000 && (kilobytes(1) < kilobytes(0) / 3) == (how != "none"), "{how}: {said}");
    });
}

#[cfg(target_os = "linux")]
#[test]
fn what_waits_under_cores_gives_back_what_its_heap_does_not_use() {
    let program = built("rests_on_cores", "--release");
    let ways = ["sleep", "call", "wait", "task_sleeps", "task_calls", "none"];
    par_for(ways.len(), 1, |i| {
        let how = ways[i];
        let ran = Command::new(&program).arg(how).output().unwrap();
        let said = String::from_utf8(ran.stdout).unwrap();
        let told: Vec<&str> = said.split_whitespace().collect();
        let kilobytes = |k: usize| told[k].parse::<usize>().unwrap();
        assert!(ran.status.success() && told.len() == 4 && told[3] == "true", "{how}: {} {said}", ran.status);
        assert!(kilobytes(0) > 50_000 && (kilobytes(1) < kilobytes(0) / 3) == (how != "none"), "{how}: {said}");
    });
}

#[cfg(target_os = "linux")]
#[test]
fn a_checked_program_watches_all_it_holds_and_keeps_nothing_of_what_it_gave_back() {
    const MOST_MEGABYTES: usize = 64;
    let program = built("watched_far", "--debug");
    let ran = |how: &str, what: &str| Command::new(&program).args([how, what]).output().unwrap();
    let rest = ran("rest", "");
    let used: usize = String::from_utf8_lossy(&rest.stdout).trim().parse().unwrap();
    assert!(rest.status.success() && used > 0 && used <= MOST_MEGABYTES, "{used} MB after all was given back");
    for how in ["again", "far"] {
        let right = ran(how, "nothing");
        assert!(right.status.success() && right.stdout == b"1\n", "{how}: {} {}", right.status, String::from_utf8_lossy(&right.stderr));
        for (what, told) in [
            ("never written", "reading 1 bytes that nothing was written to"),
            ("past the end", "past the end of their object"),
            ("freed", "bytes that were freed"),
            ("freed twice", "freeing 1000000 bytes a second time"),
        ] {
            let ran = ran(how, what);
            let said = String::from_utf8_lossy(&ran.stderr);
            assert!(!ran.status.success() && said.contains(told), "{how}, {what}: {} {said}", ran.status);
        }
    }
}

#[test]
fn many_threads_meet_memory_that_was_never_watched() {
    let program = built("pieces_met_by_many_threads", "--debug");
    let wrong = dream_base::par::par_map(16, 1, |_| {
        let ran = Command::new(&program).output().unwrap();
        (!ran.status.success() || ran.stdout != b"1400000\n").then(|| format!("{} {}", ran.status, String::from_utf8_lossy(&ran.stderr)))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn what_a_check_costs_does_not_depend_on_how_wide_earlier_slices_were() {
    const GB: u64 = 1 << 30;
    const MOST_TO_MAKE_A_GB: u64 = 40_000_000;
    let program = built("wide_slices", "--debug");
    let ran = |kind: &str, width: u64, count: u64, back: &str, tasks: u64| {
        let (ran, instructions) = instructions::counted(|| Command::new(&program).args([kind, &width.to_string(), &count.to_string(), back, &tasks.to_string()]).output().unwrap());
        let told = String::from_utf8_lossy(&ran.stderr);
        assert!(ran.status.success() || told.contains("out of memory"), "{kind} {width} {count} {back} {tasks}: {} {told}", ran.status);
        instructions.filter(|_| ran.status.success())
    };
    let rest = ran("slice", 4096, 0, "back", 0);
    let cases = [("slice", 4096, 1000), ("slice", 1 << 20, 100), ("slice", GB, 1), ("slice", GB, 20), ("slice", 12 * GB, 1), ("block", 1 << 20, 100), ("block", GB, 1), ("block", GB, 6), ("block", 6 * GB, 1)];
    for (kind, width, count) in cases {
        for (back, tasks) in [("back", 0), ("kept", 0), ("back", 3)] {
            let took = ran(kind, width, count, back, tasks);
            println!("{kind} {width} {count} {back} {tasks}: {took:?} instructions, {rest:?} without");
            let made = if kind == "block" { width * count * tasks.max(1) / GB * MOST_TO_MAKE_A_GB } else { 0 };
            assert!(took.zip(rest).is_none_or(|(took, rest)| took < rest / 4 * 5 + made), "{kind} of {width} bytes, {count} times, {back}, {tasks} threads: {took:?} instructions, {rest:?} without");
        }
    }
}

#[test]
fn wrong_accesses_are_told_wherever_blocks_lie() {
    let program = built("wrong_accesses", "--debug");
    let cases = [
        ("right", &["done"][..]),
        ("unwritten", &["bytes that nothing was written to"]),
        ("past", &["bytes past the end of their object"]),
        ("over", &["bytes past the end of their object"]),
        ("small freed", &["bytes that were freed"]),
        ("small written", &["bytes that were freed"]),
        ("small twice", &["a second time"]),
    ];
    let wrong = dream_base::par::par_map(20 * cases.len(), 1, |i| {
        let ((what, told), seed) = (cases[i % cases.len()], i / cases.len() + 1);
        let ran = Command::new(&program).args([seed.to_string(), [20, 150, 600][seed % 3].to_string(), (seed % 2 * 3).to_string(), what.to_string()]).output().unwrap();
        let said = format!("{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        let is_told = ran.status.success() == (what == "right") && told.iter().any(|t| said.contains(t));
        (!is_told && !said.contains("out of memory")).then(|| format!("{what}, seed {seed}: {} {said}", ran.status))
    });
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_checked_program_holds_back_no_more_than_a_share_of_its_room() {
    let program = built("freed", "--debug");
    for room in [32, 64, 128, 1024] {
        let ran = ran_in(room << 20, &program, &[]);
        assert!(ran.status.success() && ran.stdout != b"0\n", "{room} MB: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_server_of_the_package_http_stays_small() {
    use std::io::{Read, Write};
    use std::net::{TcpListener, TcpStream};
    const MOST_KILOBYTES: usize = 2_300;
    const REQUEST: &[u8] = b"GET /plaintext HTTP/1.1\r\nHost: a\r\n\r\n";
    const ANSWER: &[u8] = b"Hello, World!";
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited");
    std::fs::create_dir_all(&folder).unwrap();
    let program = folder.join("server");
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../bench/versus/server/server.dream");
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--release"]).arg(source).arg("-o").arg(&program).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let port = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let mut server = Command::new(&program).args([port.to_string(), "1".into()]).spawn().unwrap();
    let connected = || {
        for _ in 0..1000 {
            match TcpStream::connect(("127.0.0.1", port)) {
                Ok(stream) => {
                    stream.set_read_timeout(Some(std::time::Duration::from_secs(300))).unwrap();
                    return stream;
                }
                Err(_) => std::thread::sleep(std::time::Duration::from_millis(5)),
            }
        }
        panic!("the server does not answer");
    };
    let peak = |id: u32| -> usize {
        let status = std::fs::read_to_string(format!("/proc/{id}/status")).unwrap();
        let line = status.lines().find(|l| l.starts_with("VmHWM")).unwrap();
        line.split_whitespace().nth(1).unwrap().parse().unwrap()
    };
    let mut peaks = [0; 3];
    for seen in &mut peaks {
        let mut streams: Vec<TcpStream> = (0..64).map(|_| connected()).collect();
        for _ in 0..50 {
            for stream in &mut streams {
                stream.write_all(&REQUEST.repeat(16)).unwrap();
            }
            for stream in &mut streams {
                let (mut got, mut part) = (vec![], [0; 4096]);
                while got.windows(ANSWER.len()).filter(|w| *w == ANSWER).count() < 16 {
                    let n = stream.read(&mut part).unwrap();
                    assert!(n > 0, "the server hung up");
                    got.extend_from_slice(&part[..n]);
                }
            }
        }
        *seen = peak(server.id());
        for stream in &streams {
            stream.shutdown(std::net::Shutdown::Write).unwrap();
        }
        for stream in &mut streams {
            let left = stream.read(&mut [0; 64]).unwrap();
            assert_eq!(left, 0, "the server sent more than was asked for");
        }
    }
    server.kill().unwrap();
    server.wait().unwrap();
    assert!(peaks[2] <= MOST_KILOBYTES, "{peaks:?} KB");
    assert!(peaks[2] <= peaks[0] + 100, "{peaks:?} KB: it grows with every connection");
}

#[test]
fn what_is_expected_to_grow_is_looked_at_before_main_gets_a_heap() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join("expected_to_grow");
    std::fs::create_dir_all(&folder).unwrap();
    let cases = [
        ("reached", "fill(mut kept, args.len)", true),
        ("generic", "filled(mut kept, args.len, 3u8)", true),
        ("closure", "handed(args.len, |n| fill(mut kept, n))", true),
        ("never_run", "kept.push(line(2))\n    if false { fill(mut kept, args.len) }", false),
        ("neither", "kept.push(line(2))", false),
        ("apart", "kept.push(line(apart(args.len)))", false),
        ("apart_and_reached", "kept.push(line(apart(args.len)))\n    fill(mut kept, args.len)", true),
        ("apart_and_never_run", "kept.push(line(apart(args.len)))\n    if false { fill(mut kept, args.len) }", false),
        ("in_a_closure_of_one_apart", "kept.push(line(lent(args.len, |n| {\n        var own: Vec<String> = []\n        fill(mut own, n)\n        own.len\n    })))", true),
    ];
    let line = "use std.alloc.Heap\n\nfn line(n: usize) -> String\n    needs Alloc\n{\n    var parts: Vec<String> = []\n    for i in 0..n + 1 { parts.push(\"part {i}\") }\n    let last = parts.len - 1\n    parts[last].clone()\n}\n\n";
    let filled = "fn fill(mut kept: Vec<String>, n: usize)\n    needs Alloc\n{\n    for i in 0..n { kept.push(line(i)) }\n}\n\nfn filled<T>(mut kept: Vec<String>, n: usize, of: T)\n    needs Alloc\n{\n    for i in 0..n { kept.push(line(i)) }\n}\n\nfn handed(n: usize, f: fn(usize)) { f(n) }\n\n";
    let apart = "fn apart(n: usize) -> usize {\n    provide Alloc = Heap {}\n    var kept: Vec<String> = []\n    fill(mut kept, n)\n    kept.len\n}\n\nfn lent(n: usize, f: fn(usize) -> usize) -> usize {\n    provide Alloc = Heap {}\n    let own = line(n)\n    f(own.len)\n}\n\n";
    let main = "fn main(args: [str])\n    needs Alloc, Out\n{\n    var kept: Vec<String> = []\n    BODY\n    Out.println(\"{kept.len} {args.len}\")\n}\n";
    par_for(cases.len(), 1, |i| {
        let (name, body, has_a_heap) = cases[i];
        let (source, program) = (folder.join(format!("{name}.dream")), folder.join(name));
        let apart = if name.contains("apart") { apart } else { "" };
        std::fs::write(&source, [line, filled, apart, &main.replace("BODY", body)].concat()).unwrap();
        for threads in ["-j1", "-j4"] {
            let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--debug", "--no-cache", threads, "--diagnostics=text"]).arg(&source).arg("-o").arg(&program).output().unwrap();
            assert!(built.status.success(), "{name} {threads}: {}", String::from_utf8_lossy(&built.stderr));
            let of_an_arena = b"std.alloc.Arena.grow_slow";
            let holds = std::fs::read(&program).unwrap().windows(of_an_arena.len()).any(|w| w == of_an_arena);
            assert_eq!(holds, !has_a_heap, "{name} {threads}");
            let ran = Command::new(&program).args(["a", "b"]).output().unwrap();
            assert!(ran.status.success(), "{name} {threads}: {}", String::from_utf8_lossy(&ran.stderr));
        }
    });
}

#[test]
fn a_loop_of_a_few_fixed_turns_asks_for_no_heap() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join("few_turns");
    std::fs::create_dir_all(&folder).unwrap();
    let cases = [
        ("array", "for name in [\"a\", \"b\", \"c\"] { kept.push(line(name.len)) }", false),
        ("range", "for i in 5..=7usize { kept.push(line(i)) }", false),
        ("nested", "for i in 0..2usize { for k in 0..4usize { kept.push(line(i * k)) } }", false),
        ("constant", "for i in 0..TURNS { kept.push(line(i)) }", false),
        ("many", "for i in 0..9usize { kept.push(line(i)) }", true),
        ("nested_many", "for i in 0..3usize { for k in 0..4usize { kept.push(line(i * k)) } }", true),
        ("unknown", "for i in 0..args.len { kept.push(line(i)) }", true),
        ("around", "for i in 0..args.len { for k in 0..2usize { kept.push(line(i * k)) } }", true),
        ("while", "while kept.len < 3 { kept.push(line(kept.len)) }", true),
        ("called", "for i in 0..args.len { few(mut kept, i) }", true),
        ("called_once", "few(mut kept, 3)", false),
        ("recursion", "walk(mut kept, 3)", true),
        ("recursion_beside", "beside(mut kept, 3)", true),
    ];
    let text = "const TURNS: usize = 3\n\nfn line(n: usize) -> String\n    needs Alloc\n{\n    var parts: Vec<String> = []\n    for i in 0..n + 1 { parts.push(\"part {i}\") }\n    let last = parts.len - 1\n    parts[last].clone()\n}\n\nfn few(mut kept: Vec<String>, n: usize)\n    needs Alloc\n{\n    for i in 0..3usize { kept.push(line(i + n)) }\n}\n\nfn walk(mut kept: Vec<String>, n: usize)\n    needs Alloc\n{\n    for i in 0..4usize {\n        kept.push(line(i))\n        if n > 0 { walk(mut kept, n - 1) }\n    }\n}\n\nfn beside(mut kept: Vec<String>, n: usize)\n    needs Alloc\n{\n    few(mut kept, n)\n    for i in 0..2usize { kept.push(line(i)) }\n    if n > 0 { beside(mut kept, n - 1) }\n}\n\nfn main(args: [str])\n    needs Alloc, Out\n{\n    var kept: Vec<String> = []\n    LOOP\n    Out.println(\"{kept.len} {args.len}\")\n}\n";
    par_for(cases.len() * 2, 1, |i| {
        let ((name, what, has_a_heap), mode) = (cases[i / 2], ["--debug", "--release"][i % 2]);
        let (source, program) = (folder.join(format!("{name}{mode}.dream")), folder.join(format!("{name}{mode}")));
        std::fs::write(&source, text.replace("LOOP", what)).unwrap();
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "--diagnostics=text"]).arg(&source).arg("-o").arg(&program).output().unwrap();
        assert!(built.status.success() && built.stderr.is_empty(), "{mode} {name}: {}", String::from_utf8_lossy(&built.stderr));
        let holds = std::fs::read(&program).unwrap().windows(15).any(|w| w == b"std.alloc.Heap.");
        assert_eq!(holds, has_a_heap, "{mode} {name}");
        let ran = Command::new(&program).output().unwrap();
        assert!(ran.status.success(), "{mode} {name}: {}", String::from_utf8_lossy(&ran.stderr));
    });
}

#[test]
fn what_a_closure_took_with_it_counts_as_dropped_before_main_gets_a_heap() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("limited").join("taken_by_a_closure");
    std::fs::create_dir_all(&folder).unwrap();
    let cases = [
        ("called", "let t = line(i)\n        let f = move || t.len\n        n += f()", true),
        ("lent", "let t = line(i)\n        let f = move || t.len\n        n += by(f)", true),
        ("viewed", "let t = line(i)\n        let f = move || t[1..]\n        n += f().len", true),
        ("used_up", "let t = line(i)\n        let f = move || { let own = t; own.len }\n        n += f()", true),
        ("left_early", "let t = line(i)\n        let f = move || t.len\n        if i % 3 == 0 { continue }\n        n += f()", true),
        ("two", "let t = line(i)\n        let u = line(i + 1)\n        let f = move || t.len + u.len\n        n += f()", true),
        ("in_another", "let t = line(i)\n        let f = move || t.len\n        let g = move || f() + 1\n        n += g()", true),
        ("a_number", "let t = i + 7\n        let f = move || t\n        n += f()", false),
        ("borrowed", "let f = || i + kept.len\n        n += f()", false),
    ];
    let text = "@noinline\nfn line(n: usize) -> String needs Alloc { \"a line that is long enough to need memory of its own, {n}\" }\n\nfn by(f: fn() -> usize) -> usize { f() }\n\n@noinline\nfn turns(mut kept: Vec<usize>, mut n: usize, all: usize)\n    needs Alloc\n{\n    for i in 0..all {\n        BODY\n        kept.push(n)\n    }\n}\n\nfn main(args: [str])\n    needs Alloc, Out\n{\n    var kept: Vec<usize> = []\n    var n = 0usize\n    turns(mut kept, mut n, args.len * 100)\n    Out.println(\"{kept.len}\")\n}\n";
    par_for(cases.len() * 2, 1, |i| {
        let ((name, body, has_a_heap), mode) = (cases[i / 2], ["--debug", "--release"][i % 2]);
        let (source, program) = (folder.join(format!("{name}{mode}.dream")), folder.join(format!("{name}{mode}")));
        std::fs::write(&source, text.replace("BODY", body)).unwrap();
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "--diagnostics=text"]).arg(&source).arg("-o").arg(&program).output().unwrap();
        assert!(built.status.success(), "{mode} {name}: {}", String::from_utf8_lossy(&built.stderr));
        let holds = std::fs::read(&program).unwrap().windows(15).any(|w| w == b"std.alloc.Heap.");
        assert_eq!(holds, has_a_heap, "{mode} {name}");
        let turns: &[u8] = if name == "left_early" { b"200\n" } else { b"300\n" };
        let ran = Command::new(&program).args(["a", "b"]).output().unwrap();
        assert!(ran.status.success() && ran.stdout == turns, "{mode} {name}: {}", String::from_utf8_lossy(&ran.stderr));
    });
}

#[test]
fn lists_that_grow_until_the_system_gives_no_more_are_right_or_end() {
    const STEP: usize = 52 << 10;
    let program = built("growing_by_turns", "-O");
    for (case, most) in [(["9000", "24"], 24 << 20), (["20000", "5"], 7 << 20), (["70000", "1"], 5 << 20)] {
        let (right, ended) = (AtomicUsize::new(0), AtomicUsize::new(0));
        par_for((most - (2 << 20)) / STEP, 1, |i| {
            let room = (2 << 20) + i * STEP;
            let ran = ran_in(room as u64, &program, &case);
            let is_right = ran.status.success() && ran.stdout == b"0 wrong\n";
            let has_ended = !ran.status.success() && ran.stdout.is_empty() && String::from_utf8_lossy(&ran.stderr).contains("out of memory");
            assert!(is_right || has_ended, "{case:?} in {room} bytes: {} {}{}", ran.status, String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
            if is_right { &right } else { &ended }.fetch_add(1, Ordering::Relaxed);
        });
        let (right, ended) = (right.into_inner(), ended.into_inner());
        println!("{case:?}: {right} right, {ended} out of memory");
        assert!(right > 5 && ended > 5, "{case:?}: {right} right, {ended} out of memory");
    }
}
