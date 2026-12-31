use dream_base::par::par_map;
use std::fmt::Write;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::OnceLock;

#[path = "common/instructions.rs"]
mod instructions;
#[path = "common/measured.rs"]
mod measured;
#[path = "common/skipped.rs"]
mod told;
#[path = "common/taken.rs"]
mod taken;
#[path = "common/states.rs"]
#[allow(dead_code)]
mod states;

struct Budget {
    name: &'static str,
    visits: u64,
    size: u64,
    instructions: u64,
}

const BUDGETS: [Budget; 5] = [
    Budget { name: "word_count", visits: 337_500, size: 40_620, instructions: 359_000_000 },
    Budget { name: "sort_strings", visits: 277_500, size: 30_480, instructions: 288_600_000 },
    Budget { name: "json", visits: 1_174_000, size: 105_140, instructions: 1_146_000_000 },
    Budget { name: "matmul", visits: 293_000, size: 27_820, instructions: 466_000_000 },
    Budget { name: "many_functions", visits: 477_000, size: 47_190, instructions: 519_000_000 },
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
    let directory = compiler().place().join("built");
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
        let (executed, allowed) = (spent.instructions.map_or("?".into(), |n| (n / 1_000_000).to_string()), compiler().may_take(b.instructions) / 1_000_000);
        writeln!(table, "{:<16} {:>10} {:>10} {:>10} {:>10} {executed:>11} {allowed:>11}", b.name, spent.visits, b.visits, spent.size, b.size).unwrap();
        if spent.visits > b.visits || spent.size > b.size || spent.instructions.is_some_and(|n| n > compiler().may_take(b.instructions)) {
            write!(over, "\n{}\n{}", b.name, spent.passes).unwrap();
        }
    }
    println!("{table}");
    if table.contains('?') {
        println!("executed instructions are only counted on Linux and x86-64");
    }
    assert!(over.is_empty(), "the compiler works more than its budget allows; make it cheaper, or raise the number in {} if the work is worth it (the numbers are those of a compiler built with `--profile fastrel`, as the gate builds it; one built with `--release` executes 5 to 14 % less)\n{table}{over}", file!());
}

struct Edited {
    name: &'static str,
    mode: &'static str,
    cold: u64,
    after_an_edit: u64,
    with_the_whole_state: u64,
}

const EDITED: [Edited; 13] = [
    Edited { name: "hello", mode: "--debug", cold: 6_000, after_an_edit: 1_640, with_the_whole_state: 3_450 },
    Edited { name: "hello", mode: "--release", cold: 19_630, after_an_edit: 3_920, with_the_whole_state: 6_850 },
    Edited { name: "dgrep", mode: "--debug", cold: 1_860_000, after_an_edit: 33_600, with_the_whole_state: 74_000 },
    Edited { name: "dgrep", mode: "--release", cold: 14_240_000, after_an_edit: 173_300, with_the_whole_state: 318_000 },
    Edited { name: "dgrep", mode: "check", cold: 1_567_700, after_an_edit: 13_600, with_the_whole_state: 78_000 },
    Edited { name: "dgrep_and_one_more", mode: "check", cold: 1_567_700, after_an_edit: 15_580, with_the_whole_state: 80_000 },
    Edited { name: "many_functions", mode: "check", cold: 819_700, after_an_edit: 6_000, with_the_whole_state: 83_400 },
    Edited { name: "one_more_of_many", mode: "check", cold: 819_700, after_an_edit: 17_120, with_the_whole_state: 90_500 },
    Edited { name: "many_functions", mode: "--debug", cold: 966_000, after_an_edit: 18_000, with_the_whole_state: 91_500 },
    Edited { name: "many_functions", mode: "--release", cold: 4_350_000, after_an_edit: 326_900, with_the_whole_state: 406_000 },
    Edited { name: "one_type_of_many", mode: "--debug", cold: 966_000, after_an_edit: 37_000, with_the_whole_state: 110_000 },
    Edited { name: "kernels", mode: "--debug", cold: 86_200, after_an_edit: 20_800, with_the_whole_state: 32_000 },
    Edited { name: "curve", mode: "--debug", cold: 418_000, after_an_edit: 3_600, with_the_whole_state: 10_300 },
];

const LAYOUTS: [usize; 8] = [0, 1, 2, 3, 5, 8, 12, 17];

impl Edited {
    fn layouts(&self) -> &'static [usize] {
        if self.mode == "check" && self.name.starts_with("dgrep") { &LAYOUTS } else { &LAYOUTS[..1] }
    }
}

fn functions_beside(count: usize) -> String {
    (0..count).map(|i| format!("\npub fn beside{i}(n: u32) -> u32 {{ n +% {i} }}\n")).collect()
}

fn kernels(count: usize) -> String {
    let kernel = |k: usize| format!("@shader.kernel(64)\nfn moved{k}(mut star: Star, step: f32) {{\n    star.place += star.speed * step\n    star.age += step * {k}.25\n    star.speed = star.speed * 0.5\n}}\n\n");
    let shown = |k: usize| format!("    Out.println(\"{{moved{k}.code().code.len}}\")\n");
    let all = |f: &dyn Fn(usize) -> String| (0..count).map(f).collect::<String>();
    format!("use std.shader\nuse std.shader.{{Corner, Placed}}\n\nstruct Seen {{ shade: f32 }}\n\n@shader.vertex\nfn corners(corner: Corner, wide: f32) -> Placed<Seen> {{\n    Placed {{ at: [corner.vertex as f32 * wide, 0.0, 0.0, 1.0], seen: Seen {{ shade: wide }} }}\n}}\n\n@shader.fragment\nfn colored(seen: Seen) -> [f32; 4] {{ [seen.shade, 0.0, 0.0, 1.0] }}\n\nstruct Star {{ place: [f32; 3], age: f32, speed: [f32; 3], seed: u32 }}\n\n{}fn main()\n    needs Out\n{{\n{}}}\n", all(&kernel), all(&shown))
}

fn edited_program(name: &str, at: &Path) -> (PathBuf, String, fn(&str, usize) -> String) {
    const LINE_OF_DGREP: &str = "        if b & 0xc0 == 0x80 { continue }\n";
    let _ = std::fs::remove_dir_all(at);
    std::fs::create_dir_all(at).unwrap();
    let main = at.join("main.dream");
    let edited = match name {
        "hello" => {
            std::fs::write(&main, "fn main() needs Out { Out.println(\"hello\") }\n").unwrap();
            main
        }
        "dgrep" | "dgrep_and_one_more" => {
            for file in std::fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../apps/dgrep")).unwrap() {
                let file = file.unwrap().path();
                if file.is_file() {
                    std::fs::copy(&file, at.join(file.file_name().unwrap())).unwrap();
                }
            }
            for package in ["regex", "walk"] {
                assert!(Command::new(env!("CARGO_BIN_EXE_dream")).args(["add", package]).current_dir(at).output().unwrap().status.success());
            }
            at.join("decode.dream")
        }
        "curve" => {
            std::fs::write(&main, "use tls.nist.NistCurve\n\nfn main() needs Out {\n    var key = [0u8; 97]\n    let fine = NistCurve.P384.public_of([7u8; 48], mut key)\n    Out.println(\"{fine} {key[5]}\")\n}\n").unwrap();
            assert!(Command::new(env!("CARGO_BIN_EXE_dream")).args(["add", "tls"]).current_dir(at).output().unwrap().status.success());
            main
        }
        "kernels" => {
            std::fs::write(&main, kernels(10)).unwrap();
            main
        }
        _ => {
            std::fs::write(&main, many_functions(1000)).unwrap();
            main
        }
    };
    let edit: fn(&str, usize) -> String = match name {
        "hello" => |text, n| text.replace("hello", &format!("hello {n}")),
        "kernels" => |text, n| text.replace("step * 3.25", &format!("step * {}.75", 3 + n)),
        "curve" => |text, n| text.replace("7u8", &format!("{}u8", 7 + n)),
        "dgrep" => |text, n| text.replacen(LINE_OF_DGREP, &format!("{LINE_OF_DGREP}        if b == {} {{ return end }}\n", 200 + n), 1),
        "dgrep_and_one_more" | "one_more_of_many" => |text, n| format!("{text}\npub fn one_more(n: u32) -> u32 {{ n ^ {n} }}\n"),
        "one_type_of_many" => |text, n| text.replacen("struct Point500 { x: i64,", &format!("struct Point500 {{ more{n}: u32 = 0, x: i64,"), 1),
        _ => |text, n| text.replacen("fn step500(state: u32, input: u32) -> u32 {\n    match state % 5 {", &format!("fn step500(state: u32, input: u32) -> u32 {{\n    match state % {} {{", 6 + n), 1),
    };
    let text = std::fs::read_to_string(&edited).unwrap();
    assert!(edit(&text, 1) != text, "{name} has nothing to edit");
    (edited, text, edit)
}

#[test]
fn builds_and_builds_after_an_edit_stay_within_their_budget() {
    let all: Vec<(usize, usize)> = EDITED.iter().enumerate().flat_map(|(i, row)| row.layouts().iter().map(move |beside| (i, *beside))).collect();
    let each = par_map(all.len(), 1, |n| {
        let (i, beside) = all[n];
        let row = &EDITED[i];
        let at = compiler().place().join(format!("edited-{i}-{beside}"));
        let (file, text, edit) = edited_program(row.name, &at);
        let text = text + &functions_beside(beside);
        std::fs::write(&file, &text).unwrap();
        let [main, output, store] = [at.join("main.dream"), at.join("program"), at.join("store")].map(|p| p.to_str().unwrap().to_owned());
        let args = |cache: &'static str| {
            let how: &[&str] = if row.mode == "check" { &["check"] } else { &["build", row.mode, "-o", &output] };
            let cache = format!("{cache}{}", if cache.ends_with('=') { &store } else { "" });
            [how, &["--target=x86_64-linux", "-j1", &cache, &main]].concat().iter().map(|a| a.to_string()).collect::<Vec<_>>()
        };
        let build = |cache: &'static str, prepare: &mut dyn FnMut()| {
            let args = args(cache);
            let (done, count) = compiler().run_after(&args.iter().map(|a| a.as_str()).collect::<Vec<_>>(), prepare);
            assert!(done.status.success(), "{} {}\n{}", row.name, row.mode, String::from_utf8_lossy(&done.stderr));
            count
        };
        let cold = build("--no-cache", &mut || {});
        build("--cache=", &mut || _ = std::fs::remove_dir_all(&store));
        let mut number = 0;
        let edited = build("--cache=", &mut || {
            states::wait_until_nobody_writes(Path::new(&store));
            number += 1;
            std::fs::write(&file, edit(&text, number)).unwrap();
        });
        (cold, edited)
    });
    let measured = (0..EDITED.len()).map(|i| {
        let of_row = || all.iter().zip(&each).filter(move |((of, _), _)| *of == i).map(|(_, counts)| *counts);
        let middle = |counts: Vec<Option<u64>>| Some(counts.iter().copied().sum::<Option<u64>>()? / counts.len() as u64);
        (middle(of_row().map(|c| c.0).collect()), middle(of_row().map(|c| c.1).collect()))
    });
    let in_parts = compiler().loads_a_state_in_parts();
    if !in_parts {
        println!("NOT IN PARTS: valgrind or this system has no userfaultfd, so a build after an edit unpacks all of the last state and not only what it reads: it has a limit of its own");
    }
    let mut table = format!("{:<28} {:>21} {:>21}\n", "thousands: used / allowed", "cold", if in_parts { "after an edit" } else { "with the whole state" });
    let mut is_over = false;
    for (row, (cold, edited)) in EDITED.iter().zip(measured) {
        let after_an_edit = if in_parts { row.after_an_edit } else { row.with_the_whole_state };
        let from_nothing = compiler().may_take(row.cold);
        let show = |n: Option<u64>| n.map_or("?".into(), |n| (n / 1000).to_string());
        writeln!(table, "{:<16} {:<11} {:>10} {:>10} {:>10} {:>10}", row.name, row.mode, show(cold), from_nothing, show(edited), after_an_edit).unwrap();
        is_over |= cold.is_some_and(|n| n > from_nothing * 1000) || edited.is_some_and(|n| n > after_an_edit * 1000);
    }
    println!("{table}");
    assert!(!is_over, "a build works more than its budget allows; `python3 crates/dreamfuzz/grown.py COMMIT`, with the last commit that was within, names those that made it dearer; make them cheaper, or raise the number in {} if the work is worth it (the numbers are those of a compiler built with `--profile fastrel`, as the gate builds it; one built with `--release` executes 5 to 14 % less); after a change of crates/prove `python3 crates/dreamfuzz/refreshed.py` writes the proofs of the packages anew\n{table}", file!());
}

const MODULES_OF_A_PACKAGE: usize = 8;

fn project(packages: usize, at: &Path) -> PathBuf {
    let write = |file: String, text: String| {
        let file = at.join(file);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    };
    write("dream.toml".into(), "[workspace]\nmembers = [\"packages\", \"apps\"]\n".into());
    for p in 0..packages {
        write(format!("packages/kit{p}/dream.toml"), format!("[package]\nname = \"kit{p}\"\nversion = \"0.1.0\"\npublic = [\"kit{p}\"]\n"));
        let all: String = (0..MODULES_OF_A_PACKAGE).map(|m| format!("use kit{p}.part{m}.count{m}\n")).collect();
        let sum: Vec<String> = (0..MODULES_OF_A_PACKAGE).map(|m| format!("count{m}(n)")).collect();
        write(format!("packages/kit{p}/src/kit{p}.dream"), format!("{all}\npub fn total{p}(n: u32) -> u32 {{ {} }}\n", sum.join(" ^ ")));
        for m in 0..MODULES_OF_A_PACKAGE {
            let (used, made) = match (p, m) {
                (0, 0) => (String::new(), "n".to_owned()),
                (_, 0) => (format!("use kit{0}.total{0}\n\n", p - 1), format!("total{}(n)", p - 1)),
                _ => (format!("use kit{p}.part{0}.{{Part{0}, count{0}}}\n\n", m - 1), format!("Part{} {{ n }}.next() ^ count{}(n)", m - 1, m - 1)),
            };
            let tests: String = (0..4).map(|t| format!("test \"part {p}.{m}.{t}\" {{ expect Part{m} {{ n: {t} }}.next() == {} }}\n", t * 3 + m)).collect();
            write(format!("packages/kit{p}/src/kit{p}/part{m}.dream"), format!("{used}pub struct Part{m} {{ n: u32 }}\n\nimpl Part{m} {{\n    pub fn next(self) -> u32 {{\n        self.n *% 3 +% {m}\n    }}\n}}\n\npub fn count{m}(n: u32) -> u32 {{\n    {made}\n}}\n\n{tests}"));
        }
    }
    let last = packages - 1;
    write("apps/shown/src/main.dream".into(), format!("use kit{last}.total{last}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{total{last}(7)}}\")\n}}\n"));
    at.join("packages/kit1/src/kit1/part3.dream")
}

#[test]
fn an_edit_costs_little_for_each_module_of_a_large_project() {
    const PACKAGES: [usize; 2] = [6, 48];
    const THOUSANDS_FOR_A_MODULE: [(&str, &str, u64); 3] = [
        ("a body", "    self.n *% 3 +% 3\n", 62),
        ("a test", "expect Part3 { n: 1 }.next() == 6", 65),
        ("a list of imports", "{Part2, count2}", 200),
    ];
    if !compiler().loads_a_state_in_parts() {
        return println!("NOT IN PARTS: a build after an edit unpacks all of the last state here");
    }
    let costs = PACKAGES.map(|packages| {
        let at = compiler().place().join(format!("project-{packages}"));
        let (file, store) = (project(packages, &at), at.join("store"));
        let text = std::fs::read_to_string(&file).unwrap();
        let args = ["check".to_owned(), "-j1".into(), format!("--cache={}", store.display()), at.to_str().unwrap().to_owned()];
        let check = |prepare: &mut dyn FnMut()| {
            let (done, count) = compiler().run_after(&args.each_ref().map(|a| a.as_str()), prepare);
            assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
            count.unwrap_or(0) / 1000
        };
        THOUSANDS_FOR_A_MODULE.map(|(what, from, _)| {
            assert!(text.contains(from), "{what}");
            std::fs::write(&file, &text).unwrap();
            check(&mut || _ = std::fs::remove_dir_all(&store));
            let mut number = 0;
            check(&mut || {
                states::wait_until_nobody_writes(&store);
                number += 1;
                let to = match what {
                    "a body" => format!("    self.n *% 3 +% 3 +% {number} -% {number}\n"),
                    "a test" => format!("expect Part3 {{ n: 1 }}.next() == {number} + 6 - {number}"),
                    _ => ["{count2, Part2}", "{Part2, count2, }"][number % 2].to_owned(),
                };
                std::fs::write(&file, text.replacen(from, &to, 1)).unwrap();
            })
        })
    });
    let modules = ((PACKAGES[1] - PACKAGES[0]) * MODULES_OF_A_PACKAGE) as u64;
    let mut table = String::new();
    let mut is_over = false;
    for (i, (what, _, allowed)) in THOUSANDS_FOR_A_MODULE.iter().enumerate() {
        let each = costs[1][i].saturating_sub(costs[0][i]) / modules;
        is_over |= each > *allowed;
        writeln!(table, "{what:<20} {:>8} {:>8} {each:>5} for each module more, {allowed} allowed", costs[0][i], costs[1][i]).unwrap();
    }
    println!("thousands of instructions after an edit in projects of {PACKAGES:?} packages\n{table}");
    assert!(!is_over, "an edit of one module costs more the more modules a project has\n{table}");
}

const COUNTED: &str = "use std.macros.{Item, Module, Tokens}\n\npub macro counted(args: Tokens, item: Item) -> Item {\n    var n = 0\n    for i in {asked} { if i.kind == Fn { n += i.params.len } }\n    item.add_item(quote { pub fn many(self) -> usize { $n } })\n}\n";
const DOOR: &str = "pub struct Door { width: u32, height: u32 }\n\n{before}impl Door {\n    pub fn sign(self) -> str { \"good morning\" }{behind}\n}\n\npub fn beside(x: u32) -> str { if x > 9 { \"good night\" } else { \"\" } }\n";

const FORMS_OF_MACROS: &str = "use std.macros.{Code, Item, MacroError, Module, Tokens}\n\npub macro mark(args: Tokens, item: Item) -> Item { item }\n\npub fn sum(all: [u32; 3]) -> u32 { all[0] + all[1] + all[2] }\n\npub macro hand(input: Tokens) -> Code { input.code() }\n\npub macro plain(args: Tokens, item: Item) -> Item { item }\n\npub macro asks(args: Tokens, item: Item) -> Item {\n    let n = Module.here().items().len\n    item.beside(quote { pub fn count() -> usize { $n } })\n}\n\npub macro calls(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    var all = Code.empty()\n    for m in item.items { all = all + quote { $m } }\n    Item.of(quote { impl Door { pub fn nothing(self) {} } })?.beside(quote { hand! { impl Door { $all } } })\n}\n\npub macro several(args: Tokens, item: Item) -> Item { item.beside(quote { pub struct Beside { x: u32 } }) }\n\npub macro computes(args: Tokens, item: Item) -> Item {\n    let body = item.items[0].body.or(Code.empty())\n    item.beside(quote { impl Three for Door { const ALL: u32 = sum([1, 2, 3]); fn text(self) -> str $body } })\n}\n\npub macro both(args: Tokens, item: Item) -> Item {\n    let n = Module.here().items().len\n    item.beside(quote { pub fn count() -> usize { $n } pub struct Beside { x: u32 } })\n}\n";
const FORMS: [(&str, &str, &str); 8] = [
    ("no macro", "", ""),
    ("hands on what it got", "@plain\n", ""),
    ("hands on a marked method", "@plain\n", "@mark "),
    ("asks for all items", "@asks\n", ""),
    ("writes a macro call", "@calls\n", ""),
    ("writes a struct too", "@several\n", ""),
    ("writes an impl, a constant", "@computes\n", ""),
    ("asks, and writes two items", "@both\n", ""),
];

#[test]
fn an_edit_behind_a_macro_costs_little_more_whatever_the_macro_does() {
    let spent = par_map(FORMS.len(), 1, |i| {
        let (name, before, mark) = FORMS[i];
        let at = compiler().place().join(format!("form-{i}"));
        let _ = std::fs::remove_dir_all(&at);
        std::fs::create_dir_all(at.join("store")).unwrap();
        let door = format!("use macros.{{asks, both, calls, computes, hand, mark, plain, several, sum}}\n\npub struct Door {{ x: u32 }}\npub trait Three {{ const ALL: u32; fn text(self) -> str }}\n\n{before}impl Door {{\n    {mark}pub fn sign(self) -> str {{ \"good morning\" }}\n}}\n");
        let work = many_functions(300).replace("fn main(args: [str])", "pub fn all()").replace("args.len as u32", "1u32");
        std::fs::write(at.join("work.dream"), work).unwrap();
        std::fs::write(at.join("macros.dream"), FORMS_OF_MACROS).unwrap();
        std::fs::write(at.join("main.dream"), "use door.Door\nuse work.all\n\nfn main()\n    needs Alloc, Out\n{\n    Out.println(\"{Door { x: 1 }.sign()}\")\n    all()\n}\n").unwrap();
        let (file, store) = (at.join("door.dream"), at.join("store"));
        let [main, output] = [at.join("main.dream"), at.join("program")].map(|p| p.to_str().unwrap().to_owned());
        let cache = format!("--cache={}", store.display());
        let mut count = None;
        for text in ["good morning", "good evening"] {
            let (done, taken) = compiler().run_after(&["build", "-O", "--target=x86_64-linux", "-j1", &cache, "-o", &output, &main], &mut || {
                states::wait_until_nobody_writes(&store);
                std::fs::write(&file, door.replace("good morning", text)).unwrap();
            });
            assert!(done.status.success(), "{name}\n{}", String::from_utf8_lossy(&done.stderr));
            count = taken;
        }
        count
    });
    let Some(spent) = spent.into_iter().collect::<Option<Vec<u64>>>() else { return };
    let table: String = FORMS.iter().zip(&spent).map(|(f, n)| format!("{:<28} thousands: {:>8}\n", f.0, n / 1000)).collect();
    println!("{table}");
    assert!(spent.iter().all(|n| n * 5 <= spent[0] * 9), "an edit behind a macro costs more than 1.8 times what it costs without one\n{table}");
}

#[test]
fn an_edit_that_a_macro_could_see_costs_little_more_than_without_the_macro() {
    let written_out = "\n\n    pub fn many(self) -> usize { 1 }";
    let ways = [None, Some("[item]"), Some("Module.here().items()")];
    let edits: [(&str, fn(&str, usize) -> String); 3] = [
        ("a string in the impl", |text, n| text.replace("good morning", &format!("good morning {n}"))),
        ("a string beside it", |text, n| text.replace("good night", &format!("good night {n}"))),
        ("a new function beside it", |text, n| format!("{text}\nfn more{n}() -> u32 {{ {n} }}\n")),
    ];
    let cases: Vec<(usize, usize)> = (0..ways.len()).flat_map(|way| (0..edits.len()).map(move |edit| (way, edit))).collect();
    let spent = par_map(cases.len(), 1, |i| {
        let (asked, (what, edit)) = (ways[cases[i].0], edits[cases[i].1]);
        let at = compiler().place().join(format!("asked-{i}"));
        let _ = std::fs::remove_dir_all(&at);
        std::fs::create_dir_all(at.join("store")).unwrap();
        let door = match asked {
            None => DOOR.replace("{before}", "").replace("{behind}", written_out),
            Some(asked) => {
                std::fs::write(at.join("counted.dream"), COUNTED.replace("{asked}", asked)).unwrap();
                format!("use counted.counted\n\n{}", DOOR.replace("{before}", "@counted\n").replace("{behind}", ""))
            }
        };
        let work = many_functions(300).replace("fn main(args: [str])", "pub fn all()").replace("args.len as u32", "1u32");
        std::fs::write(at.join("work.dream"), work).unwrap();
        let main = "use door.{Door, beside}\nuse work.all\n\nfn main()\n    needs Alloc, Out\n{\n    let door = Door { width: 1, height: 2 }\n    Out.println(\"{door.sign()} {door.many()} {beside(12)}\")\n    all()\n}\n";
        std::fs::write(at.join("main.dream"), main).unwrap();
        let (file, store) = (at.join("door.dream"), at.join("store"));
        std::fs::write(&file, &door).unwrap();
        let [main, output] = [at.join("main.dream"), at.join("program")].map(|p| p.to_str().unwrap().to_owned());
        let cache = format!("--cache={}", store.display());
        let mut number = 0;
        let mut count = None;
        for _ in 0..2 {
            let (done, taken) = compiler().run_after(&["build", "-O", "--target=x86_64-linux", "-j1", &cache, "-o", &output, &main], &mut || {
                states::wait_until_nobody_writes(&store);
                std::fs::write(&file, if number == 0 { door.clone() } else { edit(&door, number) }).unwrap();
                number += 1;
            });
            assert!(done.status.success(), "{asked:?}, {what}\n{}", String::from_utf8_lossy(&done.stderr));
            count = taken;
        }
        count
    });
    let mut table = String::new();
    let mut is_over = false;
    for (e, (what, _)) in edits.iter().enumerate() {
        let [alone, own, all] = [0, 1, 2].map(|way| spent[way * edits.len() + e]);
        let (Some(alone), Some(own), Some(all)) = (alone, own, all) else { return };
        writeln!(table, "{what:<26} thousands: {:>8} without a macro, {:>8} with one that asks its item, {:>8} with one that asks for all", alone / 1000, own / 1000, all / 1000).unwrap();
        is_over |= own.max(all) * 10 > alone * 17;
    }
    println!("{table}");
    assert!(!is_over, "an edit that a macro could see costs more than 1.7 times what it costs without the macro\n{table}");
}

const ASKED_OF_EVERY_IMPLEMENTATION: [(&str, &str, &str, &str, &str); 9] = [
    ("runs a callback", "(self, f: fn(usize) -> usize) -> usize", "f(self.text.len)", "self.a.n(f) + self.b.n(|x| f(x))", "it.n(|x| x + 1)"),
    ("lends to a callback", "(self, f: fn(str))", "f(self.text)", "self.a.n(f); self.b.n(|x| f(x))", "it.n(|x| { _ = x.len })"),
    ("has a type of its own", "<U: Part>(self, u: U, f: fn(usize) -> usize) -> usize", "f(self.text.len)", "self.a.n(u, f) + self.b.n(self.a, |x| f(x))", "it.n(it, |x| x + 1)"),
    ("puts in what it is", "(self, mut l: Vec<str> from self)", "l.push(self.text)", "self.a.n(mut l); self.b.n(mut l)", "{ var l: Vec<str> = []; it.n(mut l) }"),
    ("puts in what it gets", "(self, mut l: Vec<str> from s, s: str)", "l.push(s)", "self.a.n(mut l, s); self.b.n(mut l, s)", "{ var l: Vec<str> = []; it.n(mut l, \"a\") }"),
    ("puts into a cell", "(self, r: Ref<str> from s, s: str)", "r.set(s)", "self.a.n(r, s); self.b.n(r, s)", "it.n(Ref.new(\"a\"), \"b\")"),
    ("gives a callback", "(self) -> Holds<str>", "Holds { c: no }", "if 1 > 2 { self.a.n() } else { self.b.n() }", "it.n()"),
    ("asks an object", "(self) -> usize", "self.text.len", "hidden(self.a) + hidden(self.b)", "hidden(it)"),
    ("gives on what must end", "<U>(self, move u: U) -> U", "u", "if 1 > 2 { self.a.n(move u) } else { self.b.n(move u) }", "it.n(Paper { k: 1 }).end()"),
];

#[test]
fn a_question_to_every_implementation_is_asked_once() {
    let measured = par_map(ASKED_OF_EVERY_IMPLEMENTATION.len(), 1, |i| {
        let (name, takes, leaf, body, call) = ASKED_OF_EVERY_IMPLEMENTATION[i];
        let program = |many: usize| {
            let mut text = format!("use std.refs.Ref\nlinear struct Paper {{ k: usize }}\nimpl Paper {{ fn end(move self) -> usize {{ let Paper {{ k }} = move self; k }} }}\nstruct Holds<T> {{ c: static fn(mut Option<T>, T) }}\nfn no<T: Copy>(mut into: Option<T>, it: T) {{ into = None }}\ntrait Part {{ fn n{takes} needs Alloc }}\nstruct Leaf {{ text: str }}\nimpl Part for Leaf {{ fn n{takes} needs Alloc {{ {leaf} }} }}\n");
            if name == "asks an object" {
                text += "fn hidden(x: any Part) -> usize needs Alloc { x.n() }\n";
            }
            for i in 0..many {
                writeln!(text, "struct P{i}<A, B> {{ a: A, b: B }}\nimpl<A: Part, B: Part> Part for P{i}<A, B> {{ fn n{takes} needs Alloc {{ {body} }} }}").unwrap();
            }
            writeln!(text, "fn ask<T: Part>(it: T) needs Alloc {{ _ = {call} }}\nfn main() needs Alloc {{ ask(P0 {{ a: Leaf {{ text: \"a\" }}, b: P1 {{ a: Leaf {{ text: \"b\" }}, b: Leaf {{ text: \"c\" }} }} }}) }}").unwrap();
            let file = compiler().place().join(format!("asked-{i}-{many}.dream"));
            std::fs::write(&file, text).unwrap();
            let (done, count) = compiler().run(&["check", "--no-cache", "-j1", file.to_str().unwrap()]);
            assert!(done.status.success(), "{name}: {}", String::from_utf8_lossy(&done.stderr));
            count
        };
        [2, 200, 1000].map(program)
    });
    let mut table = String::new();
    let mut is_over = false;
    for (asked, counts) in ASKED_OF_EVERY_IMPLEMENTATION.iter().zip(measured) {
        let [Some(few), Some(some), Some(many)] = counts else { continue };
        let times = (many - few) as f64 / (some - few) as f64;
        writeln!(table, "{:<24} {:>6} {:>6} {:>6} million, {times:.1} times as many", asked.0, few / 1_000_000, some / 1_000_000, many / 1_000_000).unwrap();
        is_over |= times > 8.0;
    }
    println!("{table}");
    assert!(!is_over, "five times as many implementations may take a check 8 times as many instructions, not more: a question to all of them is asked anew at each call\n{table}");
}

const LAST_OF_A_LARGE_STRUCT: [(&str, &str, &str); 2] = [
    ("holds a text", "n: Option<String> = None", ""),
    ("holds a function for a task", "f: move fn() = move || {}", "fn give(mut self, mut ts: Tasks<never> from self) needs Io, Alloc { self.all(); ts.spawn(self.last.f) }"),
];

#[test]
fn a_large_struct_is_looked_at_once_and_not_for_each_of_its_methods() {
    const SIZES: [(usize, usize); 4] = [(3, 3), (1000, 3), (3, 1000), (1000, 1000)];
    let measured = par_map(LAST_OF_A_LARGE_STRUCT.len() * SIZES.len(), 1, |i| {
        let (_, last, more) = LAST_OF_A_LARGE_STRUCT[i / SIZES.len()];
        let (types, methods) = SIZES[i % SIZES.len()];
        let mut text = format!("use std.alloc.Heap\nuse std.task.Tasks\nstruct Last {{ {last} }}\n");
        (0..types).for_each(|i| writeln!(text, "struct T{i} {{ x: u32 = 0 }}").unwrap());
        text += "struct Book {\n    n: u32 = 0\n";
        (0..types).for_each(|i| writeln!(text, "    t{i}: T{i} = T{i} {{}}").unwrap());
        writeln!(text, "    last: Last = Last {{}}\n}}\nimpl Book {{\n{more}\nfn all(mut self) {{").unwrap();
        (0..methods).for_each(|i| writeln!(text, "self.m{i}()").unwrap());
        text += "}\n";
        (0..methods).for_each(|i| writeln!(text, "fn m{i}(mut self) {{ self.n = self.n ^ {i} }}").unwrap());
        text += "}\nfn main() { provide Alloc = Heap {}; var b = Book {}; b.all() }\n";
        let file = compiler().place().join(format!("large-{i}.dream"));
        std::fs::write(&file, text).unwrap();
        let (done, count) = compiler().run(&["check", "--no-cache", "-j1", file.to_str().unwrap()]);
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        count
    });
    let mut table = String::new();
    let mut is_over = false;
    for ((name, ..), counts) in LAST_OF_A_LARGE_STRUCT.iter().zip(measured.chunks(SIZES.len())) {
        let [Some(few), Some(types), Some(methods), Some(both)] = counts else { continue };
        let times = (both - few) as f64 / (types + methods - 2 * few) as f64;
        let millions = [few, types, methods, both].map(|n| n / 1_000_000);
        writeln!(table, "{name:<30} {millions:?} million, {times:.1} times as many").unwrap();
        is_over |= times > 8.0;
    }
    println!("{table}");
    assert!(!is_over, "a struct of 1,000 types with 1,000 methods may take a check 8 times as many instructions as the types and the methods each alone, not more: all its types are looked at anew for each method\n{table}");
}

#[test]
fn what_packages_of_the_compiler_rest_on_is_not_proven_for_each_program() {
    const ALLOWED: u64 = 1_540_000_000;
    let program = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../apps/dgrep/main.dream");
    let (done, instructions) = compiler().run(&["check", "--no-cache", "-j1", "--target=x86_64-linux", program.to_str().unwrap()]);
    assert!(done.status.success());
    let allowed = compiler().may_take(ALLOWED);
    println!("{instructions:?} of {allowed}");
    assert!(instructions.is_none_or(|n| n < allowed), "a check of apps/dgrep takes {instructions:?} instructions, more than {allowed}");
}

#[test]
fn what_the_types_of_a_module_hand_out_is_worked_out_once() {
    let directory = compiler().place().join("trusted");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let store = directory.join("store");
    let spent = |types: usize| {
        let path = directory.join(format!("of_{types}.dream"));
        let each = |i: usize| format!("pub struct H{i} {{ at: ptr<u8>, next: u32? }}\n\nfn turn{i}(mut h: H{i}, by: usize) -> usize\n    requires by < 100\n{{\n    h.next = None\n    by + 1\n}}\n\n");
        std::fs::write(&path, format!("@trusted\n\nuse std.ptr\n\n{}fn main() {{}}\n", (0..types).map(each).collect::<String>())).unwrap();
        let (done, instructions) = compiler().run_after(&["check", "-j1", "--accept-assume", "--cache", store.to_str().unwrap(), path.to_str().unwrap()], || _ = std::fs::remove_dir_all(&store));
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        instructions
    };
    let (few, many) = (spent(100), spent(400));
    println!("{few:?} for 100 types, {many:?} for 400");
    assert!(few.zip(many).is_none_or(|(few, many)| many < few * 5), "a module of 400 trusted types takes {many:?} instructions and one of 100 takes {few:?}");
}

const HELD: &str = "ghost fn member(words: [u64], i: usize) -> bool {
    i / 64 < words.len && words[i / 64] >> (i % 64) as u32 & 1 == 1
}
ghost fn tells(up: [u64], down: [u64]) -> bool {
    down.len <= up.len * 64 &&
        (forall k in 0..down.len: member(up, k) == (down[k] != 0)) &&
        forall k in down.len..up.len * 64: !member(up, k)
}
struct Bits {
    a: Vec<u64> = []
    b: Vec<u64> = []
    c: Vec<u64> = []
    d: Vec<u64> = []
    invariant tells(d, c)
    invariant tells(c, b)
    invariant tells(b, a)
}
struct Lane { words: Vec<u64> = [], more: Bits = Bits {} }
struct List<T: Owned> {
    rows: Vec<T?> = []
    order: Order = Order {}
    n: u64 = 0
}
impl<T: Owned> List<T> {
    fn at(self, i: usize) -> Option<view T> {
        if self.rows.at(i) is Some(Some(r)) { Some(r) } else { None }
    }
    fn change(mut self) { self.n = 1 }
}
struct Twig { leaves: List<u32> }
struct Tree { twigs: List<Twig> }
fn f(mut t: Tree, a: usize, b: usize) {
    if t.twigs.at(a) is Some(twig) {
        if twig.leaves.at(b) is Some(_) { t.twigs.change() }
    }
}
fn main() {}
";

#[test]
fn invariants_of_what_merely_lies_in_a_value_cost_little() {
    const FIELDS: [&str; 4] = ["one: Bits = Bits {}", "two: Vec<Bits> = []", "three: Vec<Lane> = []", "four: Vec<Lane?> = []"];
    const ALLOWED: [u64; 4] = [10_060_000, 12_920_000, 13_870_000, 15_040_000];
    let directory = compiler().place().join("held");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let spent = par_map(FIELDS.len(), 1, |i| {
        let source = directory.join(format!("with_{}.dream", i + 1));
        std::fs::write(&source, format!("struct Order {{\n    {}\n}}\n{HELD}", FIELDS[..=i].join("\n    "))).unwrap();
        let (done, instructions) = compiler().run(&["check", "--no-cache", "-j1", source.to_str().unwrap()]);
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        instructions
    });
    let allowed = ALLOWED.map(|n| compiler().may_take(n));
    println!("{spent:?} of {allowed:?}");
    assert!(spent.iter().zip(allowed).all(|(n, allowed)| n.is_none_or(|n| n < allowed)), "a function that holds a list within a list takes {spent:?} instructions with one to four fields that have invariants, more than {allowed:?}");
}

const BITS: &str = "ghost fn member(words: [u64], i: usize) -> bool {
    i / 64 < words.len && words[i / 64] >> (i % 64) as u32 & 1 == 1
}
ghost fn tells(up: [u64], down: [u64]) -> bool {
    down.len <= up.len * 64 &&
        (forall k in 0..down.len: member(up, k) == (down[k] != 0)) &&
        forall k in down.len..up.len * 64: !member(up, k)
}
struct Bits {
    a: Vec<u64> = []
    b: Vec<u64> = []
    c: Vec<u64> = []
    invariant tells(c, b)
    invariant tells(b, a)
}
";

fn changes_far_inside(depth: usize, fields: usize, changes: &[&str]) -> String {
    let own: String = (0..fields).map(|i| format!("    f{i}: {}\n", if i % 2 == 0 { "Bits = Bits {}" } else { "Vec<Bits> = []" })).collect();
    let around: String = (1..=depth).map(|d| format!("struct L{d} {{\n    n: u64 = 0\n    x: Vec<Vec<L{}>> = []\n    own: Bits = Bits {{}}\n}}\n", d - 1)).collect();
    let place = |d: usize| format!("t{}", ".x[i][j]".repeat(d));
    let is_there: Vec<String> = (0..depth).map(|d| format!("i < {0}.x.len && j < {0}.x[i].len", place(d))).collect();
    let body: String = changes.iter().enumerate().map(|(k, change)| format!("    if k > {k} && {} {{ {}.{change} }}\n", is_there.join(" && "), place(depth))).collect();
    format!("{BITS}struct L0 {{\n    n: u64 = 0\n{own}}}\n{around}fn row(mut t: L{depth}, i: usize, j: usize, k: usize) {{\n{body}}}\nfn main() {{}}\n")
}

fn whole_millions(by_the_processor: u64) -> u64 {
    compiler().may_take((by_the_processor + 1) * 1_000_000 - 1) / 1_000_000
}

#[test]
fn what_is_changed_deep_inside_costs_as_much_as_there_is_of_it() {
    const TURNS: [usize; 3] = [1, 4, 8];
    const ALLOWED: [(usize, usize, [u64; 3]); 6] = [(1, 2, [10, 29, 78]), (1, 6, [10, 30, 78]), (2, 2, [18, 80, 216]), (2, 6, [19, 81, 216]), (3, 2, [32, 169, 419]), (3, 6, [33, 170, 420])];
    let directory = compiler().place().join("inside");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let check = |name: &str, text: String| {
        let source = directory.join(format!("{name}.dream"));
        std::fs::write(&source, text).unwrap();
        compiler().run(&["check", "--no-cache", "-j1", source.to_str().unwrap()])
    };
    let spent = par_map(ALLOWED.len() * TURNS.len(), 1, |i| {
        let ((depth, fields, _), turns) = (ALLOWED[i / TURNS.len()], TURNS[i % TURNS.len()]);
        let (done, instructions) = check(&format!("{depth}_{fields}_{turns}"), changes_far_inside(depth, fields, &vec!["f0 = Bits {}"; turns]));
        assert!(done.status.success(), "{depth} deep, {fields} fields, {turns} times\n{}", String::from_utf8_lossy(&done.stderr));
        instructions
    });
    let mut table = format!("{:<24}{}\n", "millions: used / allowed", TURNS.map(|n| format!("{n:>10} `if`s ")).concat());
    let mut is_over = false;
    for ((depth, fields, allowed), spent) in ALLOWED.iter().zip(spent.chunks(TURNS.len())) {
        write!(table, "{:<24}", format!("{depth} deep, {fields} fields")).unwrap();
        for (n, allowed) in spent.iter().zip(allowed) {
            let (n, allowed) = (n.unwrap_or(0) / 1_000_000, whole_millions(*allowed));
            write!(table, "{n:>9} /{allowed:>5} ").unwrap();
            is_over |= n > allowed;
        }
        table += "\n";
    }
    println!("{table}");
    assert!(!is_over, "a change deep inside a value is proven for more than itself\n{table}");
}

fn many_arms(arms: usize, in_a_row: bool) -> String {
    const HEAD: &str = "struct Row { up: u32 }
struct Tree {
    rows: Vec<Row> = []
    kinds: Vec<u32> = []
    invariant forall i in 0..rows.len: rows[i].up < 9
    invariant forall i in 0..kinds.len: kinds[i] < 50
}
impl Tree {
    fn put(mut self, n: usize) { if n < self.kinds.len { self.kinds[n] = 1 } }
    fn turn(mut self, n: usize) -> bool {
        if n < self.rows.len { self.rows[n].up = 1 }
        n > 9
    }
}
struct Looks {
    all: Vec<u32> = []
    invariant forall i in 0..all.len: all[i] < 1000
}
struct Page {
    tree: Tree = Tree {}
    looks: Looks = Looks {}
}
impl Page {
    fn point(mut self, n: usize) -> bool { self.tree.turn(n) }
}
";
    const DOES: [&str; 4] = [
        "if is_top { p.tree.put(n) }",
        "_ = p.point(n)\n            for _ in 0..3usize { p.tree.put(n) }",
        "if is_top { return true }\n            if n > 4 { p.tree.put(n) } else { p.tree.put(3) }",
        "if p.point(n) { return true }\n            if is_top { p.tree.put(n) }",
    ];
    let all: String = (0..arms).map(|k| if in_a_row { format!("    if what == {k} {{\n            {}\n    }}\n", DOES[k % DOES.len()]) } else { format!("        {} | {} => {{\n            {}\n        }}\n", 2 * k, 2 * k + 1, DOES[k % DOES.len()]) }).collect();
    let all = if in_a_row { all } else { format!("    match what {{\n{all}        _ => return p.point(n)\n    }}\n") };
    format!("{HEAD}fn edit(mut p: Page, what: u32, n: usize) -> bool {{\n    let is_top = n == 0\n{all}    is_top\n}}\nfn main() {{}}\n")
}

#[test]
fn many_arms_are_proven_and_every_proof_is_found_again() {
    const ALLOWED: [(usize, bool, [u64; 2]); 6] = [(7, false, [24, 1_300]), (10, false, [32, 1_350]), (30, false, [80, 1_638]), (100, false, [225, 2_474]), (30, true, [89, 1_823]), (100, true, [325, 4_168])];
    let directory = compiler().place().join("many_arms");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let mut table = format!("{:<22} {:>16} {:>24}\n", "millions: used / allowed", "check", "with --check-proofs");
    let mut is_over = false;
    for (arms, in_a_row, allowed) in ALLOWED {
        let source = directory.join(format!("arms_{arms}_{in_a_row}.dream"));
        std::fs::write(&source, many_arms(arms, in_a_row)).unwrap();
        write!(table, "{:<22}", format!("{arms} {}", if in_a_row { "`if`s in a row" } else { "arms" })).unwrap();
        for (more, allowed) in [&[][..], &["--check-proofs"]].into_iter().zip(allowed) {
            let (done, instructions) = compiler().run(&[&["check", "--no-cache", "-j1"], more, &[source.to_str().unwrap()]].concat());
            assert!(done.status.success(), "{arms} arms\n{}", String::from_utf8_lossy(&done.stderr));
            let (spent, allowed) = (instructions.unwrap_or(0) / 1_000_000, whole_millions(allowed));
            write!(table, " {spent:>10} / {allowed:<8}").unwrap();
            is_over |= spent > allowed;
        }
        writeln!(table).unwrap();
    }
    println!("{table}");
    assert!(!is_over, "what is proven behind many arms, or its second look, takes longer\n{table}");
}

#[test]
fn a_function_with_too_much_to_prove_ends_and_says_so() {
    const ALLOWED: u64 = 36_800_000_000;
    let directory = compiler().place().join("too_much");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let source = directory.join("too_much.dream");
    let changes = [&["f0 = Bits {}"; 7][..], &["f0.b = []"]].concat();
    std::fs::write(&source, changes_far_inside(3, 6, &changes).replace("k > 7", "k < 1")).unwrap();
    let (done, instructions) = compiler().run(&["check", "--no-cache", "-j1", source.to_str().unwrap()]);
    let said = String::from_utf8_lossy(&done.stderr);
    let allowed = compiler().may_take(ALLOWED);
    println!("{instructions:?} of {allowed}");
    assert!(!done.status.success());
    let sentence = "error E0710: the `invariant` of `Bits` takes `row` more work to prove than one function gets: split it into functions that change less at once, or let the `invariant` call a `@folded` `ghost fn` of another file, which is not opened here";
    assert!(said.contains(sentence), "{said}");
    assert!(instructions.is_none_or(|n| n < allowed), "a function whose invariants cannot be proven takes {instructions:?} instructions, more than {allowed}");
}

const LARGE: [(&str, &str, &str, u64); 7] = [
    ("branches", "", "    if a % {x} == 1 { b = b +% {y} } else { c = c ^ (a >> {z}) }\n    a = a *% {y} +% c\n", 100),
    ("loops", "", "    for i in 0..{x} { a = a +% (b ^ i) *% {y} }\n    b = b ^ a\n", 106),
    ("nests", "", "    for i in 0..{x} {\n        let t = a +% i\n        if t % {x} == 1 { b = b +% t } else {\n            for j in i..{x} { c = c ^ (t *% j) }\n        }\n        a = a +% c\n    }\n", 113),
    ("lists", "", "    v.push(a ^ {y})\n    if v.len > {x} { b = b +% v[{x}] }\n    a = a +% b\n", 100),
    ("sums", "", "    for x in v { a = a +% (x ^ {y}) }\n    v.push(a)\n", 97),
    ("copies", "", "    var p{k}: Vec<u64> = []\n    for x in v { p{k}.push(x ^ {y}) }\n    a = a +% p{k}.len as u64\n", 110),
    ("fields", "    var s = Sum {}\n", "    s.a = s.a + (a & {x})\n    s.b = s.b ^ s.a ^ {y}\n    if s.b % {x} == 1 { s.c = s.c +% s.a }\n    a = a +% s.c\n    b = b ^ s.b\n", 40),
];

fn one_large_function(begins: &str, step: &str, steps: usize) -> String {
    let mut text = format!("struct Sum {{ a: u64 = 0, b: u64 = 0, c: u64 = 0 }}\n\npub fn all(seed: u64, mut v: Vec<u64>) -> u64\n    needs Alloc\n{{\n    var a = seed\n    var b = seed ^ 5\n    var c = 1u64\n{begins}");
    for k in 0..steps {
        let (x, y, z) = (k * 7 % 53 + 3, k * 7_919 % 9_000_000 + 1_001, k % 59 + 1);
        text += &step.replace("{x}", &x.to_string()).replace("{y}", &y.to_string()).replace("{z}", &z.to_string()).replace("{k}", &k.to_string());
    }
    text + "    a ^ b ^ c\n}\n\nfn main()\n    needs Alloc, Out\n{\n    var v: Vec<u64> = []\n    let n = all(3, mut v)\n    Out.println(\"{n} {v.len}\")\n}\n"
}

#[test]
fn a_function_eight_times_as_long_takes_about_eight_times_the_work() {
    const FEW: usize = 200;
    let directory = compiler().place().join("large");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let spent = par_map(LARGE.len() * 3, 1, |i| {
        let ((name, begins, step, _), steps) = (LARGE[i / 3], [0, FEW, 8 * FEW][i % 3]);
        let [source, program] = ["dream", "out"].map(|end| directory.join(format!("{name}_{steps}.{end}")));
        std::fs::write(&source, one_large_function(begins, step, steps)).unwrap();
        let (done, instructions) = compiler().run(&["build", "--release", "--target=x86_64-linux", "-j1", "--no-cache", "-o", program.to_str().unwrap(), source.to_str().unwrap()]);
        assert!(done.status.success(), "{name}\n{}", String::from_utf8_lossy(&done.stderr));
        instructions
    });
    let mut table = format!("{:<10} {:>16} {:>16} {:>25}\n", "thousands", format!("{FEW} steps"), format!("{} steps", 8 * FEW), "per step, % / allowed");
    let mut is_over = false;
    for ((name, _, _, allowed), spent) in LARGE.iter().zip(spent.chunks(3)) {
        let [Some(none), Some(few), Some(many)] = spent[..] else { continue };
        let (few, many) = (few - none, many - none);
        let grown = many * 100 / (8 * few);
        writeln!(table, "{name:<10} {:>16} {:>16} {grown:>14} {allowed:>10}", few / 1000, many / 1000).unwrap();
        is_over |= grown > *allowed;
    }
    println!("{table}");
    assert!(!is_over, "something is walked again for each operation of a large function\n{table}");
}

#[cfg(unix)]
fn without_huge_pages(compiler: &mut Command) -> &mut Command {
    if cfg!(target_os = "linux") {
        unsafe extern "C" {
            fn prctl(what: i32, ...) -> i32;
        }
        const SET_THP_DISABLE: i32 = 41;
        let ask = || if unsafe { prctl(SET_THP_DISABLE, 1usize, 0usize, 0usize, 0usize) } == 0 { Ok(()) } else { Err(std::io::Error::last_os_error()) };
        unsafe { std::os::unix::process::CommandExt::pre_exec(compiler, ask) };
    }
    compiler
}

#[cfg(unix)]
fn pages_touched(compiler: &mut Command) -> u64 {
    const FAULTS: usize = 8;
    let (status, usage) = usage_of(&compiler.spawn().unwrap());
    assert!(status == 0, "{compiler:?} ends with status {status}");
    usage[FAULTS] as u64
}

#[cfg(unix)]
fn usage_of(child: &Child) -> (i32, [i64; 18]) {
    unsafe extern "C" {
        fn wait4(process: i32, status: *mut i32, options: i32, usage: *mut [i64; 18]) -> i32;
    }
    let (mut status, mut usage) = (0, [0i64; 18]);
    let ended = unsafe { wait4(child.id() as i32, &mut status, 0, &mut usage) };
    assert!(ended == child.id() as i32, "{ended} ended, not {}", child.id());
    (status, usage)
}

#[cfg(target_os = "linux")]
fn times_no_whole_page_was_left() -> Option<u64> {
    let how = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").ok()?;
    let told = std::fs::read_to_string("/proc/vmstat").ok().filter(|_| !how.contains("[never]"))?;
    told.lines().find_map(|l| l.strip_prefix("thp_fault_fallback ")?.trim().parse().ok())
}

#[cfg(target_os = "linux")]
#[test]
fn threads_that_parse_beside_each_other_write_first_into_fresh_memory() {
    const ALLOWED: u64 = 3_400;
    const TRIES: usize = 40;
    const ENOUGH: usize = 5;
    compiler();
    let directory = compiler().place().join("fresh");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.dream"), many_functions(8000)).unwrap();
    let mut met = vec![];
    for _ in 0..TRIES {
        let before = times_no_whole_page_was_left();
        let pages = pages_touched(Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--debug", "--no-cache", "-j8", "-o", "program", "main.dream"]).current_dir(&directory));
        println!("{pages} of {ALLOWED}");
        if pages < ALLOWED {
            return;
        }
        met.extend((before.is_some() && times_no_whole_page_was_left() == before).then_some(pages));
        if met.len() == ENOUGH {
            break;
        }
    }
    let Some(least) = met.iter().min().filter(|_| met.len() == ENOUGH) else {
        return told::skipped("memory that is read before it is written", "the system had no page of 2 MB left during the builds or gives none, and with small ones every page is met one by one");
    };
    panic!("a build with eight threads meets {least} pages one by one, more than {ALLOWED}: memory that is read before it is written is a page of zeros that each write copies, and all that lies beside it");
}

#[cfg(target_os = "linux")]
const LARGEST: usize = 4;

#[test]
#[cfg(target_os = "linux")]
fn a_test_that_fails_costs_little_more_than_one_that_passes() {
    compiler();
    let directory = compiler().place().join("failing");
    std::fs::create_dir_all(&directory).unwrap();
    let ran = |name: &str, tests: &str| {
        std::fs::write(directory.join(name), format!("{}\n{tests}", many_functions(1000))).unwrap();
        let mut said = String::new();
        let mut run = || {
            let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
            let mut child = command.args(["test", "--no-cache", name]).current_dir(&directory).stdout(Stdio::null()).stderr(Stdio::piped()).spawn().unwrap();
            said.clear();
            std::io::Read::read_to_string(&mut child.stderr.take().unwrap(), &mut said).unwrap();
            usage_of(&child)
        };
        let ((_, usage), instructions) = instructions::counted(&mut run);
        (said, usage[LARGEST] as u64, instructions)
    };
    let passes = ran("passes.dream", "test \"a sum\" {\n    let parts = [unit1(3), 4]\n    expect parts[0] >= 0\n}\n");
    assert!(passes.0.contains("1 passed, 0 failed"), "{}", passes.0);
    for (name, tests, shown) in [
        ("fails.dream", "test \"a sum\" {\n    let parts = [unit1(3), 4]\n    expect parts[1] == 5\n}\n", "parts = ["),
        ("panics.dream", "test \"a sum\" {\n    let parts = [unit1(3), 4]\n    expect parts[parts.len + unit1(3) as usize * 0] == 5\n}\n", "in test \"a sum\" at panics.dream:"),
    ] {
        let fails = ran(name, tests);
        println!("{name}: {} KB and {:?} instructions, {} KB and {:?} where all is right", fails.1, fails.2, passes.1, passes.2);
        assert!(fails.0.contains(shown) && fails.0.contains("0 passed, 1 failed"), "{}", fails.0);
        assert!(fails.1 * 10 < passes.1 * 11, "the report of {name} takes {} KB, a run without one {}", fails.1, passes.1);
        assert!(fails.2.zip(passes.2).is_none_or(|(f, p)| f * 10 < p * 11), "the report of {name} takes {:?} instructions, a run without one {:?}", fails.2, passes.2);
    }
}

#[cfg(target_os = "linux")]
const GROWING: [(&str, usize); 14] = [
    ("lists 70000 1 1", 630),
    ("lists 140000 1 1", 2_940),
    ("lists 200000 1 1", 2_940),
    ("lists 200000 1 4", 2_940),
    ("lists 200000 4 1", 4_970),
    ("lists 200000 4 4", 6_290),
    ("lists 30000 40 3", 12_270),
    ("lists 600000 1 1", 5_320),
    ("lists 2000000 1 4", 11_220),
    ("texts 200000 1 1", 2_940),
    ("texts 200000 4 4", 7_070),
    ("maps 50000 1 1", 2_150),
    ("maps 50000 4 1", 8_370),
    ("maps 100000 1 1", 5_100),
];

#[cfg(target_os = "linux")]
#[test]
fn what_grows_takes_no_more_memory_than_it_holds() {
    let directory = compiler().place().join("growing");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.dream"), GROWS).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--no-cache", "-o", "grows", "main.dream"]).current_dir(&directory).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let gives_large_ones_unasked = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").is_ok_and(|how| how.contains("[always]"));
    let (mut table, mut is_over) = (format!("{:<18} {:>8} {:>8}\n", "KB at the most", "taken", "allowed"), false);
    for (what, allowed) in GROWING {
        let mut program = Command::new(directory.join("grows"));
        program.args(what.split(' '));
        if gives_large_ones_unasked {
            without_huge_pages(&mut program);
        }
        let said = String::from_utf8(program.output().unwrap().stdout).unwrap();
        let taken: usize = said.split(' ').next().and_then(|n| n.parse().ok()).unwrap_or_else(|| panic!("{what} says `{said}`"));
        writeln!(table, "{what:<18} {taken:>8} {allowed:>8}").unwrap();
        is_over |= taken == 0 || taken > allowed;
    }
    println!("{table}");
    assert!(!is_over, "lists, texts and maps that grow in a `Heap`: how many items, how many beside each other, how many rounds. Pages that one of them left stay in use\n{table}");
}

#[cfg(target_os = "linux")]
const GAMES: [(&str, &str, usize); 14] = [
    ("dreamfuzz/games/saves", "seed=1 alloc=0", 150_000),
    ("dreamfuzz/games/saves", "seed=2 alloc=0", 177_000),
    ("dreamfuzz/games/saves", "seed=1 alloc=1", 128_100),
    ("dreamfuzz/games/saves", "seed=2 alloc=1", 161_500),
    ("dreamfuzz/games/saves", "seed=1 alloc=2", 383_000),
    ("dreamfuzz/games/replay", "seed=1", 21_300),
    ("dreamfuzz/games/replay", "seed=2", 17_750),
    ("dreamfuzz/games/pictures", "seed=1", 133_600),
    ("dreamfuzz/games/pictures", "seed=3", 116_700),
    ("dreamfuzz/games/world", "seed=1", 145_000),
    ("dreamfuzz/games/world", "seed=2", 205_000),
    ("dreamfuzz/games/world", "seed=3", 171_000),
    ("../bench/programs/loot", "", 7_150),
    ("../bench/programs/savegame", "", 3_110),
];

#[cfg(target_os = "linux")]
#[test]
fn programs_like_games_take_no_more_memory_than_they_did() {
    const MOST_RUNS: usize = 20;
    const MOST_KILOBYTES: usize = 4;
    const IN_A_SMALL_PROCESS: &str = "DREAM_GAMES_IN_A_SMALL_PROCESS";
    const HELD_MEANWHILE: usize = 50 << 20;
    if std::env::var_os(IN_A_SMALL_PROCESS).is_none() {
        let held = std::hint::black_box(vec![1u8; HELD_MEANWHILE]);
        let own = std::env::current_exe().unwrap();
        let ran = Command::new(own).args(["--exact", "programs_like_games_take_no_more_memory_than_they_did", "--nocapture"]).env(IN_A_SMALL_PROCESS, "1").output().unwrap();
        assert!(held.len() == HELD_MEANWHILE && ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
        let table = String::from_utf8_lossy(&ran.stdout);
        assert!(GAMES.iter().all(|(name, ..)| table.contains(name)), "the small process measured nothing: {table}");
        return println!("{table}");
    }
    let directory = compiler().place().join("games");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let mut names: Vec<&str> = GAMES.iter().map(|g| g.0).collect();
    names.dedup();
    let place = |name: &str| directory.join(Path::new(name).file_name().unwrap());
    par_map(names.len(), 1, |i| {
        let name = names[i];
        let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "-O", "--no-cache", "-o"]).arg(place(name)).arg(crates.join(name).with_extension("dream")).output().unwrap();
        assert!(built.status.success(), "{name}: {}", String::from_utf8_lossy(&built.stderr));
    });
    let gives_large_ones_unasked = std::fs::read_to_string("/sys/kernel/mm/transparent_hugepage/enabled").is_ok_and(|how| how.contains("[always]"));
    let (mut table, mut is_over) = (format!("{:<43} {:>8} {:>8}\n", "KB at the most", "taken", "allowed"), false);
    for (name, how, allowed) in GAMES {
        let run = || {
            let mut program = Command::new(place(name));
            program.args(how.split_whitespace()).stdout(Stdio::null());
            if gives_large_ones_unasked {
                without_huge_pages(&mut program);
            }
            let (status, usage) = usage_of(&program.spawn().unwrap());
            assert!(status == 0, "{name} {how} ends with status {status}");
            usage[MOST_KILOBYTES] as usize
        };
        let mut taken = usize::MAX;
        for _ in 0..MOST_RUNS {
            taken = taken.min(run());
            if taken <= allowed {
                break;
            }
        }
        writeln!(table, "{:<43} {taken:>8} {allowed:>8}", format!("{name} {how}")).unwrap();
        is_over |= taken > allowed;
    }
    println!("{table}");
    let own = std::fs::read_to_string("/proc/self/status").unwrap().lines().find_map(|l| l.strip_prefix("VmHWM:")?.trim().strip_suffix(" kB")?.parse::<usize>().ok()).unwrap();
    let least = GAMES.iter().map(|g| g.2).min().unwrap();
    assert!(own <= least, "a program is told to take what the process took that started it: {own} KB here, and a row allows {least}");
    assert!(!is_over, "programs like games, each at its largest: the least of {MOST_RUNS} runs. 0.3.12 took 2 % less than what is allowed\n{table}");
}

#[cfg(target_os = "linux")]
const GROWS: &str = r#"
fn kilobytes() -> usize
    needs Fs
{
    provide Alloc = Arena(1.kib)
    let text = Fs.read_text("/proc/self/smaps_rollup") catch { _ => "" }
    for line in text.lines() {
        if line.strip_prefix("Anonymous:") is Some(rest) {
            return rest.trim().strip_suffix("kB").or("").trim().to_usize() else { 0 }
        }
    }
    0
}
fn lists(n: usize, beside: usize, before: usize) -> usize
    needs Fs, Alloc
{
    var (all, most, room) = ((0..beside).iter().map(|_| Vec<u32>.new()).collect(), 0usize, 0usize)
    for i in 0..n {
        for k in 0..beside { all[k].push(i as u32) }
        if all[beside - 1].capacity() != room {
            room = all[beside - 1].capacity()
            most = max(most, kilobytes() -| before)
        }
    }
    max(most, kilobytes() -| before)
}
fn texts(n: usize, beside: usize, before: usize) -> usize
    needs Fs, Alloc
{
    var (all, most) = ((0..beside).iter().map(|_| String.new()).collect(), 0usize)
    for i in 0..n {
        for k in 0..beside { all[k].push_str("dream") }
        if i & (i + 1) == 0 { most = max(most, kilobytes() -| before) }
    }
    max(most, kilobytes() -| before)
}
fn maps(n: usize, beside: usize, before: usize) -> usize
    needs Fs, Alloc
{
    var (all, most) = ((0..beside).iter().map(|_| Map<u32, u32>.new()).collect(), 0usize)
    for i in 0..n {
        for k in 0..beside { all[k].insert(i as u32, k as u32) }
        if i & (i + 1) == 0 { most = max(most, kilobytes() -| before) }
    }
    max(most, kilobytes() -| before)
}
fn main(args: [str])
    needs Out, Fs
{
    let (n, beside, rounds) = (args[2].to_usize() else { 0 }, args[3].to_usize() else { 1 }, args[4].to_usize() else { 1 })
    let before = kilobytes()
    var most = 0usize
    for _ in 0..rounds {
        provide Alloc = Heap {}
        let now = match args[1] {
            "lists" => lists(n, beside, before)
            "texts" => texts(n, beside, before)
            _ => maps(n, beside, before)
        }
        most = max(most, now)
    }
    Out.println("{most} {kilobytes() -| before}")
}
"#;

#[cfg(target_os = "linux")]
#[test]
fn tasks_that_keep_values_share_their_mappings() {
    const ALLOWED: usize = 2_000;
    const MOST_MEGABYTES: usize = 4_000;
    let directory = compiler().place().join("tasks");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    let mut over = vec![];
    for (heap, made) in [("Heap", "Heap {}"), ("SharedHeap", "SharedHeap {}"), ("Arena", "Arena {}"), ("SharedArena", "SharedArena.new()")] {
        std::fs::write(directory.join("main.dream"), TASKS_AT_ONCE.replace("ALLOC", made)).unwrap();
        for (mode, name) in [("--debug", "in_debug"), ("--release", "in_release"), ("-O", "in_o")] {
            let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "--no-cache", "-o", name, "main.dream"]).current_dir(&directory).output().unwrap();
            assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
            let ran = Command::new(directory.join(name)).output().unwrap();
            let said = String::from_utf8(ran.stdout).unwrap();
            println!("{heap} {mode}: {} of {ALLOWED}", said.trim());
            let found: Vec<usize> = said.trim().strip_prefix("848890 848890 60000 60000 60000 ").map_or(vec![], |all| all.split(' ').filter_map(|n| n.parse().ok()).collect());
            let (mappings, megabytes) = found.split_at(found.len() / 2);
            let is_right = found.len() == 10 && mappings.iter().all(|n| (1..ALLOWED).contains(n)) && megabytes.iter().all(|n| *n < MOST_MEGABYTES);
            if !is_right {
                over.push(format!("{heap} {mode}: `{}` {}", said.trim(), String::from_utf8_lossy(&ran.stderr)));
            }
        }
    }
    assert!(over.is_empty(), "20,000 tasks at once that keep a text, 20,000 that make one themselves, 20,000 that keep a list with a tree, 20,000 that copy a tree, and 20,000 that fill one: with more than {ALLOWED} mappings, or {MOST_MEGABYTES} MB of addresses, each lies on a stack for any depth, since that of what they call is not known, and Linux allows 65,530 mappings\n{}", over.join("\n"));
}

const TASKS_AT_ONCE: &str = r#"
use std.btree.BTree
use std.sync.Atomic
fn mappings() -> usize
    needs Fs, Alloc
{
    (Fs.read_text("/proc/self/maps") catch { _ => "" }).lines().count()
}
fn megabytes() -> usize
    needs Fs, Alloc
{
    let text = Fs.read_text("/proc/self/statm") catch { _ => "" }
    (((text.split(" ").first() else { "" }).to_i64() else { 0 }) / 256) as usize
}
fn keep(done: view Atomic<u64>) -> (usize, usize)
    needs Io, Alloc, Fs
{
    let before = megabytes()
    var most = (0usize, 0usize)
    Io.scope |mut tasks| {
        for i in 0..20000u32 {
            let name = "task {i} keeps this text until it is over".to_string()
            tasks.spawn(move || {
                if try Io.yield() is Ok(_) { _ = done.add(name.len as u64) }
            })
        }
        most = (mappings(), megabytes() - before)
    }
    most
}
fn make(done: view Atomic<u64>) -> (usize, usize)
    needs Io, Alloc, Fs
{
    let before = megabytes()
    var most = (0usize, 0usize)
    Io.scope |mut tasks| {
        for i in 0..20000u32 {
            tasks.spawn(move || {
                let name = "task {i} keeps this text until it is over".to_string()
                if try Io.yield() is Ok(_) { _ = done.add(name.len as u64) }
            })
        }
        most = (mappings(), megabytes() - before)
    }
    most
}
fn trees(done: view Atomic<u64>) -> (usize, usize)
    needs Io, Alloc, Fs
{
    let before = megabytes()
    var most = (0usize, 0usize)
    Io.scope |mut tasks| {
        for i in 0..20000u32 {
            var tree: BTree<u32, u32> = BTree.new()
            for k in 0..3u32 { tree.insert(k, i) }
            let list = [move tree]
            tasks.spawn(move || {
                if try Io.yield() is Ok(_) { _ = done.add(list[0].len as u64) }
            })
        }
        most = (mappings(), megabytes() - before)
    }
    most
}
fn copies(done: view Atomic<u64>) -> (usize, usize)
    needs Io, Alloc, Fs
{
    let before = megabytes()
    var most = (0usize, 0usize)
    var tree: BTree<u32, u32> = BTree.new()
    for k in 0..3u32 { tree.insert(k, k) }
    Io.scope |mut tasks| {
        for _ in 0..20000u32 {
            tasks.spawn(|| {
                let own = tree.clone()
                if try Io.yield() is Ok(_) { _ = done.add(own.len as u64) }
            })
        }
        most = (mappings(), megabytes() - before)
    }
    most
}
fn fills(done: view Atomic<u64>) -> (usize, usize)
    needs Io, Alloc, Fs
{
    let before = megabytes()
    var most = (0usize, 0usize)
    Io.scope |mut tasks| {
        for i in 0..20000u32 {
            tasks.spawn(move || {
                var own: BTree<u32, u32> = BTree.new()
                for k in 0..3u32 { own.insert(k, i) }
                if try Io.yield() is Ok(_) { _ = done.add(own.len as u64) }
            })
        }
        most = (mappings(), megabytes() - before)
    }
    most
}
fn main()
    needs Out, Io, Fs, Alloc
{
    provide Alloc = ALLOC
    let (kept, made, grown, copied, filled) = (Atomic(0u64), Atomic(0u64), Atomic(0u64), Atomic(0u64), Atomic(0u64))
    let all = [keep(kept), make(made), trees(grown), copies(copied), fills(filled)]
    Out.print("{kept.load()} {made.load()} {grown.load()} {copied.load()} {filled.load()}")
    for x in all { Out.print(" {x.0}") }
    for x in all { Out.print(" {x.1}") }
    Out.println("")
}
"#;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn what_is_kept_for_the_next_build_takes_little_room() {
    const ALLOWED: [(&str, &str, u64); 4] = [("hello", "--debug", 99_600), ("hello", "--release", 133_100), ("dgrep", "--debug", 14_330_000), ("dgrep", "--release", 21_410_000)];
    let is_tight = instructions::memory_can_be_filled_on_demand();
    if !is_tight {
        println!("NOT IN PARTS: this system has no userfaultfd, so a state is packed for speed alone and may take half as much again");
    }
    let mut is_over = false;
    let mut table = format!("{:<20} {:>12} {:>12}\n", "bytes: used / allowed", "", "");
    for (i, (name, mode, allowed)) in ALLOWED.into_iter().enumerate() {
        let at = compiler().place().join(format!("room-{i}"));
        edited_program(name, &at);
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", mode, "main.dream", "-o", "program", "--target=x86_64-linux", "--cache=kept"]).current_dir(&at).output().unwrap();
        assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
        states::wait_until_nobody_writes(&at.join("kept"));
        let used: u64 = std::fs::read_dir(at.join("kept")).unwrap().flatten().filter(|e| e.file_name() != "store").map(|e| e.metadata().unwrap().len()).sum();
        let allowed = if is_tight { allowed } else { allowed * 3 / 2 };
        writeln!(table, "{name:<8} {mode:<11} {used:>12} {allowed:>12}").unwrap();
        is_over |= used > allowed || used == 0;
    }
    println!("{table}");
    assert!(!is_over, "the state of a build takes more room than its budget allows; find what was added\n{table}");
}

#[cfg(unix)]
#[test]
fn a_build_that_keeps_its_state_leaves_the_work_to_the_process_beside_it() {
    compiler();
    let directory = compiler().place().join("keep");
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.dream"), many_functions(1500)).unwrap();
    let states = directory.join(".dream/of_user/dream/states");
    for how in [&["check"][..], &["build", "--debug", "-o", "program"]] {
        let build = |more: &[&str]| {
            if states.is_dir() {
                states::wait_until_nobody_writes(&states);
            }
            let _ = std::fs::remove_dir_all(directory.join(".dream"));
            pages_touched(without_huge_pages(Command::new(env!("CARGO_BIN_EXE_dream")).args(how).arg("main.dream").args(more).env("DREAM_VERIFY", "0").env("XDG_CACHE_HOME", directory.join(".dream/of_user")).current_dir(&directory)))
        };
        build(&[]);
        let (alone, keeps) = (build(&["--no-cache"]), build(&[]));
        assert!(states.is_dir(), "{how:?} keeps no state");
        let allowed = if cfg!(target_os = "linux") { alone + alone / 10 } else { alone * 2 };
        assert!(keeps < allowed, "{how:?} touches {keeps} pages when it keeps its state and {alone} when it does not");
        println!("{how:?}: {keeps} pages touched, {alone} without a state");
    }
}
