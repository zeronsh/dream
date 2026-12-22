use std::fmt::Write;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

#[path = "common/instructions.rs"]
mod instructions;
use instructions::counter;

struct Budget {
    name: &'static str,
    visits: u64,
    size: u64,
    instructions: u64,
}

const BUDGETS: [Budget; 5] = [
    Budget { name: "word_count", visits: 496_000, size: 76_600, instructions: 762_000_000 },
    Budget { name: "sort_strings", visits: 345_000, size: 70_300, instructions: 525_000_000 },
    Budget { name: "json", visits: 736_000, size: 92_600, instructions: 985_000_000 },
    Budget { name: "matmul", visits: 262_000, size: 22_600, instructions: 570_000_000 },
    Budget { name: "many_functions", visits: 465_000, size: 50_800, instructions: 616_000_000 },
];

fn many_functions() -> String {
    let mut text = String::new();
    for k in 0..60 {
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
    let calls: String = (0..60).map(|k| format!("    x = x *% 31 +% unit{k}(x)\n")).collect();
    text + "fn main(args: [str])\n    needs Out\n{\n    var x = args.len as u32\n" + &calls + "    Out.println(\"{x}\")\n}\n"
}

fn source(name: &str, directory: &Path) -> PathBuf {
    if name != "many_functions" {
        return Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("../../bench/programs/{name}.dream"));
    }
    let file = directory.join("many_functions.dream");
    std::fs::write(&file, many_functions()).unwrap();
    file
}

struct Spent {
    visits: u64,
    size: u64,
    instructions: Option<u64>,
    passes: String,
}

fn build(name: &str) -> Spent {
    let directory = Path::new(env!("CARGO_TARGET_TMPDIR")).join("budget");
    std::fs::create_dir_all(&directory).unwrap();
    let (source, program) = (source(name, &directory), directory.join(name));
    let compiler = || {
        let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
        c.args(["build", "-O", "--target=x86_64-linux", "-j1", "--no-cache", "-o"]).arg(&program).arg(&source).env("DREAM_VERIFY", "0");
        c
    };
    let listed = compiler().env("DREAM_TIME_PASSES", "1").output().unwrap();
    let passes = String::from_utf8(listed.stderr).unwrap();
    assert!(listed.status.success(), "{name} does not compile\n{passes}");
    let visits = passes.lines().filter_map(|l| l.split_whitespace().nth(5)?.parse::<u64>().ok()).sum();
    let instructions = counter().map(|mut count| {
        assert!(compiler().output().unwrap().status.success());
        let mut value = [0; 8];
        count.read_exact(&mut value).unwrap();
        u64::from_le_bytes(value)
    });
    Spent { visits, size: std::fs::metadata(&program).unwrap().len(), instructions, passes }
}

#[test]
fn compiling_stays_within_its_budget() {
    let mut table = format!("{:<16} {:>21} {:>21} {:>23}\n", "used / allowed", "instructions visited", "bytes of program", "millions executed");
    let mut over = String::new();
    for b in &BUDGETS {
        let spent = build(b.name);
        let (executed, allowed) = (spent.instructions.map_or("?".into(), |n| (n / 1_000_000).to_string()), b.instructions / 1_000_000);
        writeln!(table, "{:<16} {:>10} {:>10} {:>10} {:>10} {executed:>11} {allowed:>11}", b.name, spent.visits, b.visits, spent.size, b.size).unwrap();
        if spent.visits > b.visits || spent.size > b.size || spent.instructions.is_some_and(|n| n > b.instructions) {
            write!(over, "\n{}\n{}", b.name, spent.passes).unwrap();
        }
    }
    println!("{table}");
    if table.contains('?') {
        println!("executed instructions are not counted here: sysctl kernel.perf_event_paranoid=1 allows it");
    }
    assert!(over.is_empty(), "the compiler works more than its budget allows; make it cheaper, or raise the number in {} if the work is worth it\n{table}{over}", file!());
}
