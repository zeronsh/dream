use std::fmt::Write;
use std::fs::File;
use std::io::Read;
use std::os::fd::FromRawFd;
use std::path::{Path, PathBuf};
use std::process::Command;

const PERF_EVENT_OPEN: i64 = 298;
const INSTRUCTIONS: u64 = 1;
const DISABLED: u64 = 1;
const INHERIT: u64 = 1 << 1;
const EXCLUDE_KERNEL: u64 = 1 << 5;
const EXCLUDE_HYPERVISOR: u64 = 1 << 6;
const ENABLE_ON_EXEC: u64 = 1 << 12;
const CLOSE_ON_EXEC: u64 = 1 << 3;

unsafe extern "C" {
    fn syscall(number: i64, ...) -> i64;
}

#[repr(C)]
struct Event {
    kind: u32,
    size: u32,
    config: u64,
    period: u64,
    sample: u64,
    read: u64,
    flags: u64,
    rest: [u64; 10],
}

fn counter() -> Option<File> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let flags = DISABLED | INHERIT | EXCLUDE_KERNEL | EXCLUDE_HYPERVISOR | ENABLE_ON_EXEC;
    let event = Event { kind: 0, size: size_of::<Event>() as u32, config: INSTRUCTIONS, period: 0, sample: 0, read: 0, flags, rest: [0; 10] };
    let file = unsafe { syscall(PERF_EVENT_OPEN, &event, 0i64, -1i64, -1i64, CLOSE_ON_EXEC) };
    (file >= 0).then(|| unsafe { File::from_raw_fd(file as i32) })
}

struct Budget {
    name: &'static str,
    visits: u64,
    size: u64,
    instructions: u64,
}

const BUDGETS: [Budget; 5] = [
    Budget { name: "word_count", visits: 439_000, size: 76_600, instructions: 742_000_000 },
    Budget { name: "sort_strings", visits: 300_000, size: 70_300, instructions: 525_000_000 },
    Budget { name: "json", visits: 699_000, size: 92_600, instructions: 931_000_000 },
    Budget { name: "matmul", visits: 210_000, size: 19_500, instructions: 523_000_000 },
    Budget { name: "many_functions", visits: 426_000, size: 50_800, instructions: 575_000_000 },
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
