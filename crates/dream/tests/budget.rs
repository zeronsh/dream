use dream_base::par::par_map;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

#[path = "common/instructions.rs"]
mod instructions;
#[path = "common/measured.rs"]
mod measured;

struct Budget {
    name: &'static str,
    visits: u64,
    size: u64,
    instructions: u64,
}

const BUDGETS: [Budget; 5] = [
    Budget { name: "word_count", visits: 510_000, size: 50_400, instructions: 550_000_000 },
    Budget { name: "sort_strings", visits: 331_000, size: 35_500, instructions: 340_000_000 },
    Budget { name: "json", visits: 1_206_000, size: 103_600, instructions: 1_165_000_000 },
    Budget { name: "matmul", visits: 276_700, size: 26_220, instructions: 490_000_000 },
    Budget { name: "many_functions", visits: 508_000, size: 47_600, instructions: 545_000_000 },
];

fn many_functions(count: usize) -> String {
    let mut text = String::new();
    for k in 0..count {
        let (a, b, c) = (k * 7 % 31 + 3, k % 5 + 1, [16, 32, 64][k % 3]);
        write!(
            text,
            "struct Point{k} {{ x: i64, y: i64, weight: u32 }}

fn area{k}(p: Point{k}, q: Point{k}) -> i64 {{
    let width = (p.x -% q.x) *% {a}
    let height = if p.y > q.y {{ p.y -% q.y }} else {{ q.y -% p.y }}
    width *% height +% p.weight as i64 *% {b}
}}

fn fill{k}(mut xs: [u32], seed: u32) {{
    var x = seed
    for mut v in mut xs {{
        x = x *% 1664525 +% {a}
        v = x >> 16
    }}
}}

fn step{k}(state: u32, input: u32) -> u32 {{
    match state % 5 {{
        0 => if input & {b} == 0 {{ 1 }} else {{ 2 }}
        1 => input % {a}
        2 | 3 => state +% input
        _ => 0
    }}
}}

fn unit{k}(seed: u32) -> u32 {{
    var xs = [0u32; {c}]
    fill{k}(mut xs, seed)
    var total = {b}u32
    for i in 1..xs.len {{
        total = step{k}(total, xs[i] ^ xs[i - 1])
    }}
    let p = Point{k} {{ x: total as i64, y: {a}, weight: seed }}
    let q = Point{k} {{ x: {b}, y: xs[{b}] as i64, weight: total }}
    total +% area{k}(p, q) as u32
}}

"
        )
        .unwrap();
    }
    let calls: String = (0..count).map(|k| format!("    x = x *% 31 +% unit{k}(x)\n")).collect();
    text + "fn main(args: [str])\n    needs Out\n{\n    var x = args.len as u32\n" + &calls + "    Out.println(\"{x}\")\n}\n"
}

fn source(name: &str, directory: &Path) -> PathBuf {
    if name != "many_functions" {
        return Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../bench/programs/{name}.dream"));
    }
    let file = directory.join("many_functions.dream");
    std::fs::write(&file, many_functions(60)).unwrap();
    file
}

struct Spent {
    visits: u64,
    size: u64,
    instructions: Option<u64>,
    passes: String,
}

fn compiler() -> &'static measured::Compiler {
    static COMPILER: OnceLock<measured::Compiler> = OnceLock::new();
    COMPILER.get_or_init(|| measured::Compiler::with_std_prepared(Path::new(env!("CARGO_BIN_EXE_dream")), &Path::new(env!("CARGO_TARGET_TMPDIR")).join("budget-compiler")))
}

fn build(name: &str) -> Spent {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("budget");
    std::fs::create_dir_all(&directory).unwrap();
    let (source, program) = (source(name, &directory), directory.join(name));
    let args = ["build", "-O", "--target=x86_64-linux", "-j1", "--no-cache", "-o", program.to_str().unwrap(), source.to_str().unwrap()];
    let listed = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).env("DREAM_VERIFY", "0").env("DREAM_TIME_PASSES", "1").output().unwrap();
    let passes = String::from_utf8(listed.stderr).unwrap();
    assert!(listed.status.success(), "{name} does not compile\n{passes}");
    let visits = passes.lines().filter_map(|l| l.split_whitespace().nth(5)?.parse::<u64>().ok()).sum();
    let (done, instructions) = compiler().run(&args);
    assert!(done.status.success());
    Spent { visits, size: std::fs::metadata(&program).unwrap().len(), instructions, passes }
}

#[test]
fn compiling_stays_within_its_budget() {
    let mut table = format!("{:<16} {:>21} {:>21} {:>23}\n", "used / allowed", "instructions visited", "bytes of program", "millions executed");
    let mut over = String::new();
    let all = par_map(BUDGETS.len(), 1, |i| build(BUDGETS[i].name));
    for (b, spent) in BUDGETS.iter().zip(all) {
        let (executed, allowed) = (spent.instructions.map_or("?".into(), |n| (n / 1_000_000).to_string()), b.instructions / 1_000_000);
        writeln!(table, "{:<16} {:>10} {:>10} {:>10} {:>10} {executed:>11} {allowed:>11}", b.name, spent.visits, b.visits, spent.size, b.size).unwrap();
        if spent.visits > b.visits || spent.size > b.size || spent.instructions.is_some_and(|n| n > b.instructions) {
            write!(over, "\n{}\n{}", b.name, spent.passes).unwrap();
        }
    }
    println!("{table}");
    if table.contains('?') {
        println!("executed instructions are only counted on Linux and x86-64");
    }
    assert!(over.is_empty(), "the compiler works more than its budget allows; make it cheaper, or raise the number in {} if the work is worth it\n{table}{over}", file!());
}

#[test]
fn what_packages_of_the_compiler_rest_on_is_not_proven_for_each_program() {
    const ALLOWED: u64 = 2_400_000_000;
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../apps/dgrep/main.dream");
    let (done, instructions) = compiler().run(&["check", "--no-cache", "-j1", "--target=x86_64-linux", program.to_str().unwrap()]);
    assert!(done.status.success());
    println!("{instructions:?} of {ALLOWED}");
    assert!(instructions.is_none_or(|n| n < ALLOWED), "a check of apps/dgrep takes {instructions:?} instructions, more than {ALLOWED}");
}

#[cfg(unix)]
fn pages_touched(compiler: &mut Command) -> u64 {
    unsafe extern "C" {
        fn wait4(process: i32, status: *mut i32, options: i32, usage: *mut [i64; 18]) -> i32;
    }
    const FAULTS: usize = 8;
    let child = compiler.spawn().unwrap();
    let (mut status, mut usage) = (0, [0i64; 18]);
    let ended = unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) };
    assert!(ended == child.id() as i32 && status == 0, "{compiler:?} ends with status {status}");
    usage[FAULTS] as u64
}

#[cfg(unix)]
#[test]
fn a_build_that_keeps_its_state_leaves_the_work_to_the_process_beside_it() {
    compiler();
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("budget-keep");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.dream"), many_functions(1500)).unwrap();
    for how in [&["check"][..], &["build", "--debug", "-o", "program"]] {
        let build = |more: &[&str]| {
            let _ = std::fs::remove_dir_all(directory.join(".dream"));
            pages_touched(Command::new(env!("CARGO_BIN_EXE_dream")).args(how).arg("main.dream").args(more).env("DREAM_VERIFY", "0").current_dir(&directory))
        };
        build(&[]);
        let (alone, keeps) = (build(&["--no-cache"]), build(&[]));
        assert!(directory.join(".dream").is_dir(), "{how:?} keeps no state");
        assert!(keeps < alone * 2, "{how:?} touches {keeps} pages when it keeps its state and {alone} when it does not");
        println!("{how:?}: {keeps} pages touched, {alone} without a state");
    }
}
