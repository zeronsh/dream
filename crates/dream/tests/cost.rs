#![cfg(unix)]

use dream_base::par::par_map;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const SMALL: u64 = 96;
const LARGE: u64 = 224;
const ENTRY_ALLOWANCE: f64 = 12.0;
const ATTEMPTS: usize = 20;
const EXACTNESS: f64 = 0.01;
const LEAST_OF_BUDGET: f64 = 0.9;
const SIZES: [(&str, &str, &str, u64); 24] = [
    ("tests/run/hello", LINUX, "-O", 5_600),
    ("tests/run/hello", LINUX, "--small", 5_500),
    ("bench/programs/binary_trees", LINUX, "-O", 17_600),
    ("bench/programs/matmul", LINUX, "-O", 28_400),
    ("bench/programs/sort_ints", LINUX, "-O", 33_000),
    ("bench/programs/sort_ints", LINUX, "--small", 13_700),
    ("bench/programs/word_count", LINUX, "-O", 40_200),
    ("bench/programs/word_count", LINUX, "--small", 27_300),
    ("bench/programs/json", LINUX, "-O", 107_900),
    ("bench/programs/json", LINUX, "--small", 57_500),
    ("bench/expert/records", LINUX, "-O", 20_500),
    ("bench/large/database", LINUX, "-O", 304_000),
    ("bench/large/database", LINUX, "--small", 194_000),
    ("bench/bare/ticks", BARE, "-O", 14_700),
    ("bench/bare/ticks", BARE, "--small", 13_200),
    ("bench/bare/ticks", BARE_ARM, "-O", 12_100),
    ("tests/bare/plain", BARE, "-O", 6_900),
    ("apps/dfd/main", LINUX, "-O", 945_900),
    ("apps/djq/main", LINUX, "-O", 1_207_200),
    ("apps/dgrep/main", LINUX, "-O", 1_281_000),
    ("apps/dawk/main", LINUX, "-O", 1_084_900),
    ("apps/ddu/main", LINUX, "-O", 580_000),
    ("apps/dfd/main", LINUX, "--small", 545_800),
    ("apps/djq/main", LINUX, "--small", 737_400),
];
const SHADERS: [(&str, u64); 14] = [("stars", 86), ("gravity", 79), ("life", 131), ("blurred", 68), ("counted", 32), ("mandel", 74), ("meshed", 80), ("lit", 111), ("sprite", 122), ("glowing", 18), ("full", 17), ("marched", 245), ("boxed", 76), ("rounded", 51)];
const LINUX: &str = "x86_64-linux";
const BARE: &str = "x86_64-none";
const BARE_ARM: &str = "aarch64-none";
const WINDOWS: &str = "x86_64-windows";
const MACOS: &str = "aarch64-macos";
const WINDOW_SIZES: [(&str, &str, &str, u64); 12] = [
    ("tests/sizes/alone", MACOS, "-O", 119_500),
    ("tests/sizes/alone", WINDOWS, "-O", 81_000),
    ("tests/sizes/alone", LINUX, "-O", 284_500),
    ("tests/sizes/window", MACOS, "--small", 87_000),
    ("tests/sizes/window", MACOS, "-O", 120_500),
    ("tests/sizes/window", WINDOWS, "--small", 82_000),
    ("tests/sizes/window", WINDOWS, "-O", 116_400),
    ("tests/sizes/window", LINUX, "--small", 288_100),
    ("tests/sizes/window", LINUX, "-O", 341_300),
    ("tests/sizes/text", MACOS, "--small", 122_400),
    ("tests/sizes/text", WINDOWS, "-O", 327_500),
    ("tests/sizes/text", LINUX, "-O", 570_600),
];
const TURNS: [u64; 2] = [1_000, 21_000];
const SCRIPTS: [(&str, &str, f64); 4] = [
    ("integers", "let s = 0; for (let i = 0; i < TURNS; i++) { s = (s + (i ^ (i >> 3))) | 0; if (s < 0) s = 1; }", 80.0),
    ("truth", "let s = 0, a = [1, 0, 2, 0]; for (let i = 0; i < TURNS; i++) { const x = a[i & 3]; if (x) s += x; }", 80.0),
    ("fields", "const p = { x: 1, y: 2 }; for (let i = 0; i < TURNS; i++) { p.x = p.y + i; p.y = p.x - i; }", 113.0),
    ("methods", "class P { constructor() { this.n = 0; } add(x) { this.n += x; return this; } } const p = new P(); for (let i = 0; i < TURNS; i++) p.add(i).add(1);", 180.0),
];
const TRACE_ME: i64 = 0;
const PEEK_TEXT: i64 = 1;
const PEEK_USER: i64 = 3;
const SINGLE_STEP: i64 = 9;
const INSTRUCTION_POINTER: usize = 16 * 8;

unsafe extern "C" {
    fn ptrace(request: i64, pid: i32, address: usize, data: usize) -> i64;
    fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
}

fn is_padding(code: [u8; 8]) -> bool {
    let opcode = code.iter().position(|b| ![0x66, 0x2e].contains(b)).unwrap_or(0);
    code[opcode] == 0x90 || code[opcode..].starts_with(&[0x0f, 0x1f])
}

fn instructions(program: &Path, name: &str, size: u64, rounds: u64) -> u64 {
    let mut counts = vec![];
    for _ in 0..ATTEMPTS {
        let count = steps(program, name, size, rounds);
        if counts.contains(&count) {
            return count;
        }
        counts.push(count);
    }
    panic!("no two runs of {} {name} {size} {rounds} take the same steps: {counts:?}", program.display());
}

fn steps(program: &Path, name: &str, size: u64, rounds: u64) -> u64 {
    let mut command = Command::new(program);
    command.args([name, &size.to_string(), &rounds.to_string()]).stdout(Stdio::null());
    unsafe {
        command.pre_exec(|| if ptrace(TRACE_ME, 0, 0, 0) == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) });
    }
    let pid = command.spawn().unwrap().id() as i32;
    let mut steps = 0;
    loop {
        let mut raw = 0;
        assert_eq!(unsafe { waitpid(pid, &mut raw, 0) }, pid);
        let status = std::process::ExitStatus::from_raw(raw);
        if status.stopped_signal().is_none() {
            assert!(status.success(), "{} {name} {size} {rounds}: {status}", program.display());
            return steps;
        }
        let at = unsafe { ptrace(PEEK_USER, pid, INSTRUCTION_POINTER, 0) };
        let code = unsafe { ptrace(PEEK_TEXT, pid, at as usize, 0) };
        steps += !is_padding(code.to_le_bytes()) as u64;
        assert_eq!(unsafe { ptrace(SINGLE_STEP, pid, 0, 0) }, 0);
    }
}

#[derive(Clone, Copy)]
struct Cost {
    element: f64,
    entry: f64,
    large: f64,
}

fn cost(program: &Path, name: &str) -> Cost {
    let call = |size| (instructions(program, name, size, 3) - instructions(program, name, size, 1)) as f64 / 2.0;
    let (small, large) = (call(SMALL), call(LARGE));
    let element = (large - small) / (LARGE - SMALL) as f64;
    Cost { element, entry: small - element * SMALL as f64, large }
}

fn functions(source: &str) -> Vec<&str> {
    source.lines().filter_map(|l| l.strip_prefix("fn ")?.split_once('(').map(|f| f.0)).filter(|f| f.ends_with("_chain") || f.ends_with("_loop")).collect()
}

fn with_driver(source: &str) -> String {
    let mut text = String::new();
    for line in source.lines() {
        if functions(line).len() == 1 {
            text.push_str("@noinline\n");
        }
        text.push_str(line);
        text.push('\n');
    }
    text.push_str(include_str!("cost/driver.dream"));
    let arms: String = functions(source).iter().map(|f| format!("        \"{f}\" => for r in 0..rounds {{ total = total *% 7 +% {f}(xs, ys, r + 3) }}\n")).collect();
    text.replace("        CASES\n", &arms)
}

fn build(source: &Path, mode: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cost");
    std::fs::create_dir_all(&dir).unwrap();
    let name = source.file_stem().unwrap().to_str().unwrap();
    let (file, output) = (dir.join(format!("{name}{mode}.dream")), dir.join(format!("{name}{mode}")));
    std::fs::write(&file, with_driver(&std::fs::read_to_string(source).unwrap())).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "-o"]).arg(&output).arg(&file).output().unwrap();
    assert!(built.status.success(), "{} {mode} does not compile\n{}", source.display(), String::from_utf8_lossy(&built.stderr));
    output
}

fn answer(program: &Path, name: &str) -> String {
    let ran = Command::new(program).args([name, "300", "4"]).output().unwrap();
    assert!(ran.status.success(), "{} {name}: {}\n{}", program.display(), ran.status, String::from_utf8_lossy(&ran.stderr));
    String::from_utf8(ran.stdout).unwrap()
}

#[test]
#[cfg_attr(not(all(target_arch = "x86_64", target_os = "linux")), ignore = "steps through x86-64 code")]
fn chains_cost_what_loops_cost() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/cost");
    let mut sources: Vec<PathBuf> = std::fs::read_dir(root).unwrap().map(|e| e.unwrap().path()).collect();
    sources.sort();
    let filter = std::env::var("DREAM_TEST").unwrap_or_default();
    let programs = par_map(sources.len(), 1, |i| (build(&sources[i], "--debug"), build(&sources[i], "--release")));
    let mut pairs = vec![];
    for (source, program) in sources.iter().zip(&programs) {
        let text = std::fs::read_to_string(source).unwrap();
        let names = functions(&text);
        assert_eq!(names.len() % 2, 0, "{}: a function has no partner", source.display());
        for pair in names.chunks(2) {
            let name = pair[0].strip_suffix("_chain").unwrap_or_else(|| panic!("{} comes before its chain", pair[0]));
            assert_eq!(pair[1].strip_suffix("_loop"), Some(name), "{}: `{name}` has no loop", source.display());
            if name.contains(&filter) {
                pairs.push((name.to_owned(), program));
            }
        }
    }
    let rows = par_map(pairs.len(), 1, |i| {
        let (name, (debug, release)) = &pairs[i];
        let (chain, by_hand) = (format!("{name}_chain"), format!("{name}_loop"));
        let expected = answer(debug, &by_hand);
        let wrong = [(debug, &chain), (release, &chain), (release, &by_hand)].iter().any(|(p, n)| answer(p, n) != expected);
        let (a, b) = (cost(release, &chain), cost(release, &by_hand));
        let slower = a.element > b.element * (1.0 + EXACTNESS) || a.entry > b.entry + ENTRY_ALLOWANCE && a.large > b.large;
        let verdict = if wrong { "WRONG" } else if slower { "SLOWER" } else { "" };
        (format!("{name:<24} {:>8.2} {:>8.2} {:>8.1} {:>8.1} {verdict}", a.element, b.element, a.entry, b.entry), !verdict.is_empty())
    });
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let table = format!("{:<24} {:>17} {:>17}\n{}", "instructions", "per element", "per call", table.join("\n"));
    println!("{table}");
    assert!(rows.iter().all(|r| !r.1), "a chain is wrong or costs more than its loop\n{table}");
}

#[test]
#[cfg(target_os = "linux")]
fn shaders_do_not_grow() {
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/sizes/shaders.dream");
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(["run", "-O"]).arg(program).output().unwrap();
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    let said = String::from_utf8(ran.stdout).unwrap();
    let all: Vec<_> = said.lines().map(|l| l.split_once(' ').unwrap()).map(|(name, orders)| (name, orders.parse::<u64>().unwrap())).collect();
    assert_eq!(all.iter().map(|x| x.0).collect::<Vec<_>>(), SHADERS.map(|x| x.0));
    let mut wrong = false;
    for ((name, orders), (_, budget)) in all.into_iter().zip(SHADERS) {
        let verdict = if orders > budget { "LARGER" } else if (orders as f64) < budget as f64 * LEAST_OF_BUDGET { "much smaller: lower its budget" } else { "" };
        println!("{name:<26} {orders:>9} {budget:>9} {verdict}");
        wrong |= !verdict.is_empty();
    }
    assert!(!wrong, "a shader has another number of orders than tests/cost.rs allows");
}

#[test]
fn programs_do_not_grow() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("sizes");
    std::fs::create_dir_all(&dir).unwrap();
    let all: Vec<_> = SIZES.iter().chain(&WINDOW_SIZES).collect();
    let rows = par_map(all.len(), 1, |i| {
        let &(name, target, how, budget) = all[i];
        let output = dir.join(name.replace('/', "-") + target + how);
        let target = format!("--target={target}");
        let more = if i < SIZES.len() { &[][..] } else { &["--strip", "--accept-assume"] };
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", how, &target, "--no-cache", "-j1"]).args(more).arg("-o").arg(&output).arg(root.join(name).with_extension("dream")).output().unwrap();
        assert!(built.status.success(), "{name} does not compile\n{}", String::from_utf8_lossy(&built.stderr));
        let size = std::fs::metadata(&output).unwrap().len();
        let verdict = if size > budget { "LARGER" } else if (size as f64) < budget as f64 * LEAST_OF_BUDGET { "much smaller: lower its budget" } else { "" };
        (format!("{name:<26} {:<14} {how:<8} {size:>9} {budget:>9} {verdict}", &target[9..]), !verdict.is_empty())
    });
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let table = format!("{:<50} {:>9} {:>9}\n{}", "bytes of a program", "used", "allowed", table.join("\n"));
    println!("{table}");
    assert!(rows.iter().all(|r| !r.1), "a program has another size than tests/cost.rs allows\n{table}");
}

#[test]
#[cfg_attr(not(all(target_arch = "x86_64", target_os = "linux")), ignore = "steps through x86-64 code")]
fn handlers_of_an_interpreter_stay_short() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("scripts");
    std::fs::create_dir_all(&dir).unwrap();
    let ember = dir.join("ember");
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--release", "--no-cache", "-o"]).arg(&ember).arg(root.join("apps/ember/main.dream")).output().unwrap();
    assert!(built.status.success(), "ember does not compile\n{}", String::from_utf8_lossy(&built.stderr));
    let rows = par_map(SCRIPTS.len(), 1, |i| {
        let (name, text, budget) = SCRIPTS[i];
        let [few, many] = TURNS.map(|n| {
            let script = dir.join(format!("{name}{n}.js"));
            std::fs::write(&script, format!("function run() {{ {} }}\nrun();\n", text.replace("TURNS", &n.to_string()))).unwrap();
            steps(&ember, script.to_str().unwrap(), 0, 0)
        });
        let used = (many - few) as f64 / (TURNS[1] - TURNS[0]) as f64;
        let verdict = if used > budget { "MORE" } else if used < budget * LEAST_OF_BUDGET { "much less: lower its budget" } else { "" };
        (format!("{name:<26} {used:>9.1} {budget:>9.1} {verdict}"), !verdict.is_empty())
    });
    let table: Vec<&str> = rows.iter().map(|r| r.0.as_str()).collect();
    let table = format!("{:<26} {:>9} {:>9}\n{}", "instructions a turn", "used", "allowed", table.join("\n"));
    println!("{table}");
    assert!(rows.iter().all(|r| !r.1), "a script in ember executes another number of instructions than tests/cost.rs allows\n{table}");
}
