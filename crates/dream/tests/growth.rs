mod common;

use common::modes;
use std::fmt::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const LIMIT: Duration = Duration::from_secs(600);
const PROCESSOR_SECONDS: &str = "25";

fn compiles_in_time(name: &str, before: &str, body: &str) {
    let directory = std::env::temp_dir().join(format!("dream-growth-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let (source, program): (PathBuf, PathBuf) = (directory.join("main.dream"), directory.join("program"));
    std::fs::write(&source, format!("{before}\nfn main(args: [str])\n    needs Out\n{{\n    let seed = args.len as u32\n{body}}}\n")).unwrap();
    let dream = env!("CARGO_BIN_EXE_dream");
    let mut compiler = Command::new(if cfg!(unix) { "sh" } else { dream });
    if cfg!(unix) {
        compiler.args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, dream]);
    }
    compiler.args(["build", &modes(&["--release"])[0], "--no-cache", "-o"]).arg(&program).arg(&source).stdout(Stdio::null());
    let start = Instant::now();
    let mut child = compiler.spawn().unwrap();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if start.elapsed() > LIMIT {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("{name} is not compiled after {LIMIT:?}");
        }
        std::thread::sleep(Duration::from_millis(5));
    };
    assert!(status.success(), "{name} does not compile within {PROCESSOR_SECONDS} s of processor time: {status}");
    assert!(Command::new(&program).stdout(Stdio::null()).status().unwrap().success(), "{name} fails");
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn matches_with_thousands_of_numbers() {
    let mut arms = String::new();
    (0..4000).for_each(|k| writeln!(arms, "        {} => x *% {}", k * 3, k + 3).unwrap());
    compiles_in_time("matches", &format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n");
}

#[test]
fn chains_of_small_functions_that_call_the_next_one_twice() {
    let mut functions = String::from("fn f0(x: u32) -> u32 { x +% 1 }\n");
    (1..400).for_each(|k| writeln!(functions, "fn f{k}(x: u32) -> u32 {{ f{}(x *% {}) ^ f{}(x +% {k}) }}", k - 1, k + 2, k - 1).unwrap());
    compiles_in_time("chains", &functions, "    if seed > 100 { Out.println(\"{f399(seed)}\") }\n    Out.println(\"{f3(seed)}\")\n");
}

#[test]
fn two_hundred_closures_that_each_call_the_one_before() {
    let mut body = String::from("    provide Alloc = Heap {}\n    let p = [seed, 2, 3]\n    let a0 = move |i: usize| p[i..]\n    let b0 = move |i: usize| p[i]\n");
    (1..200).for_each(|k| writeln!(body, "    let a{k} = |i: usize| a{}(i)\n    let b{k} = |i: usize| b{}(i) +% 1", k - 1, k - 1).unwrap());
    compiles_in_time("closures", "", &(body + "    Out.println(\"{a199(0).len} {b199(0)}\")\n"));
}

#[test]
fn a_hundred_closures_that_each_call_the_two_before() {
    let mut body = String::from("    let a0 = |i: u32| i *% 3\n    let a1 = |i: u32| a0(i) +% 1\n");
    (2..100).for_each(|k| writeln!(body, "    let a{k} = |i: u32| if i == {k} {{ a{}(i) }} else {{ a{}(i) }}", k - 1, k - 2).unwrap());
    compiles_in_time("two-before", "", &(body + "    Out.println(\"{a99(seed)}\")\n"));
}

#[test]
fn deeply_nested_loops() {
    let mut body = String::from("    var x = seed\n");
    (0..20).for_each(|k| writeln!(body, "for i{k} in 0..(x & 1) + 1 {{\n    x = x *% 31 +% i{k}").unwrap());
    compiles_in_time("loops", "", &(body + &"}\n".repeat(20) + "    Out.println(\"{x}\")\n"));
}

#[test]
fn a_loop_that_goes_on_from_ten_thousand_places() {
    let mut steps = String::new();
    (0..10_000).for_each(|k| writeln!(steps, "        x = x *% {} ^ y\n        if x == {k} {{\n            (y, z) = (z, y)\n            continue\n        }}\n        y = y +% (x >> {}) *% z", 2 * k + 3, k % 31 + 1).unwrap());
    let before = format!("fn walk(n: u32) -> u32 {{\n    var x = n\n    var (y, z) = (1u32, n +% 5)\n    for i in 0..n {{\n        x = x +% i\n{steps}    }}\n    x ^ y ^ z\n}}\n");
    compiles_in_time("places", &before, "    Out.println(\"{walk(seed)}\")\n");
}

#[test]
fn long_sums_of_values_that_are_all_live() {
    let mut body = String::new();
    (0..2000).for_each(|k| writeln!(body, "    let a{k} = seed *% {} ^ {k}", k * 2 + 3).unwrap());
    body += "    var x = seed\n    var y = 0u64\n";
    (0..2000).for_each(|k| writeln!(body, "    x = x *% 3 +% a{k}\n    y += a{k} as u64").unwrap());
    compiles_in_time("sums", "", &(body + "    Out.println(\"{x} {y}\")\n"));
}

#[test]
fn products_of_hundreds_of_calls() {
    let low = "struct Low\nfn low(n: u32) -> i32\n    fails Low\n{\n    if n == 0 { fail Low }\n    n as i32 & 1\n}\n";
    let product = vec!["low(n)?"; 400].join(" * ");
    compiles_in_time("products", &format!("{low}fn product(n: u32) -> i32\n    fails Low\n{{\n    {product}\n}}\n"), "    Out.println(\"{product(seed) else { 4 }}\")\n");
}

#[test]
fn a_hundred_thousand_errors_on_one_line() {
    let strings = format!("const TEXT: str = {}0{}", "\"{".repeat(100_000), "}\"".repeat(100_000));
    let brackets = format!("const SIZE: usize{} = 0", "[0]".repeat(100_000));
    for (name, text, parts) in [("strings", strings, ["nested too deeply", "more places"]), ("brackets", brackets, ["type arguments are written", "1 error"])] {
        let source = std::env::temp_dir().join(format!("dream-growth-{}-{name}.dream", std::process::id()));
        std::fs::write(&source, format!("{text}\nfn main() {{}}\n")).unwrap();
        let start = Instant::now();
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(&source).output().unwrap();
        let told = String::from_utf8_lossy(&done.stderr);
        assert!(start.elapsed() < LIMIT, "{:?}", start.elapsed());
        assert!(parts.iter().all(|p| told.contains(p)) && told.len() < 20_000, "{told}");
        std::fs::remove_file(source).unwrap();
    }
}

#[test]
fn an_expression_has_at_most_four_thousand_links() {
    let sum = |n: usize| format!("{}x", "x + ".repeat(n));
    let calls = |n: usize| format!("x{}", ".max(1)".repeat(n));
    let conditions = |n: usize| format!("if {}x > 0 {{ 1 }} else {{ 2 }}", "x > 1 || ".repeat(n));
    let nested = |n: usize| (0..8).fold("x".to_owned(), |inner, _| format!("({inner}){}", " + x".repeat(n / 8)));
    for (name, text) in [("sum", &sum as &dyn Fn(usize) -> String), ("calls", &calls), ("conditions", &conditions), ("nested", &nested)] {
        compiles_in_time(name, &format!("fn f(x: u64) -> u64 {{ {} }}", text(3900)), "    if seed > 9 { Out.println(\"{f(seed as u64)}\") }\n");
        let source = std::env::temp_dir().join(format!("dream-growth-{}-{name}.dream", std::process::id()));
        std::fs::write(&source, format!("fn f(x: u64) -> u64 {{ {} }}\nfn main() {{}}\n", text(40_000))).unwrap();
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(&source).output().unwrap();
        assert!(done.status.code() == Some(1) && String::from_utf8_lossy(&done.stderr).contains("E0016"), "{name}: {done:?}");
        std::fs::remove_file(source).unwrap();
    }
}

#[test]
fn a_hundred_thousand_errors_in_calls_of_macros_and_in_the_code_they_make() {
    for (name, call, code) in [("refused", "bad!(1)", "E0027"), ("generated", "bad! { \"a\" }", "E0200")] {
        let mut text = String::from("macro bad(input: Tokens) -> Code { quote { let x: i64 = $input } }\nfn main() {}\n");
        (0..100_000).for_each(|k| writeln!(text, "fn f{k}() {{ {call} }}").unwrap());
        let source = std::env::temp_dir().join(format!("dream-growth-{}-{name}.dream", std::process::id()));
        std::fs::write(&source, text).unwrap();
        let start = Instant::now();
        let done = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(&source).output().unwrap();
        let told = String::from_utf8_lossy(&done.stderr);
        assert!(start.elapsed() < LIMIT / 4, "{name}: {:?}", start.elapsed());
        assert!(told.contains("100000 errors") && told.contains(code) && told.len() < 20_000, "{name}: {told}");
        std::fs::remove_file(source).unwrap();
    }
}

#[test]
fn a_text_that_a_derive_takes_apart_token_by_token() {
    let text = "{x} ".repeat(60_000);
    let before = format!("@derive(Display)\n@display(\"{text}\")\nstruct Told {{ x: u32 }}\n");
    compiles_in_time("told", &before, "    Out.println(\"{Told { x: seed }.x}\")\n");
}

#[test]
fn a_thousand_arms_that_change_a_value_with_an_invariant() {
    let arms: String = (0..1000).map(|k| format!("            {k} => c.step()\n")).collect();
    let before = format!(
        "struct Cursor {{ at: u32, len: u32, invariant at <= len }}\nimpl Cursor {{\n    @noinline\n    fn step(mut self) {{ if self.at < self.len {{ self.at += 1 }} }}\n}}\n\
         fn walk(mut c: Cursor, k: u32) -> u32 {{\n    for i in 0..k {{\n        match k + i {{\n{arms}            _ => {{}}\n        }}\n    }}\n    c.len - c.at\n}}\n"
    );
    compiles_in_time("arms", &before, "    var c = Cursor { at: 0, len: 9 }\n    Out.println(\"{walk(mut c, seed)}\")\n");
}

#[test]
fn a_structure_with_hundreds_of_fields_as_json() {
    let fields = (0..600).map(|k| format!("    f{k}: u32")).collect::<Vec<_>>().join("\n");
    let before = format!("use std.json.{{parse, Json}}\n\n@derive(Json, Default)\nstruct Many {{\n{fields}\n}}\n");
    compiles_in_time("many", &before, "    provide Alloc = Heap {}\n    let many = Many { f7: seed, ..Many.default() }\n    let again = (try parse<Many>(many.to_json())) else { panic(\"unreadable\") }\n    Out.println(\"{again.f7 + again.f599}\")\n");
}

#[cfg(unix)]
#[test]
fn a_recursion_through_one_handler_in_the_interpreter() {
    const PROGRAM: &str = "service Tell {\n    fn told(n: u64) -> u64\n}\n\nstruct Counting { base: u64 }\n\nimpl Tell for Counting {\n    fn told(self, n: u64) -> u64 { self.base + n }\n}\n\nfn deep(n: u64) -> u64\n    needs Tell\n{\n    if n == 0 { return Tell.told(1) }\n    Tell.told(n) + deep(n - 1)\n}\n\nfn main()\n    needs Out\n{\n    provide Tell = Counting { base: 1 }\n    Out.println(\"{deep(6000)}\")\n}\n";
    let source = std::env::temp_dir().join(format!("dream-growth-{}-handler.dream", std::process::id()));
    std::fs::write(&source, PROGRAM).unwrap();
    let run = Command::new("sh").args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, env!("CARGO_BIN_EXE_dream"), "run", "--interp", "--no-cache"]).arg(&source).output().unwrap();
    std::fs::remove_file(source).unwrap();
    assert!(run.status.success() && run.stdout == b"18009002\n", "{run:?}");
}

#[cfg(unix)]
#[test]
fn many_questions_about_the_parts_of_one_record() {
    const PROGRAM: &str = "@trusted\n\nuse std.c.Foreign\n\nfn address(p: ptr<u8>?) -> usize {\n    match p {\n        Some(p) => p.address()\n        None => 0\n    }\n}\n\nforeign struct Pair {\n    high: u32\n    low: i16\n}\n\nforeign struct Inner { wide: [u64; 3] }\n\nforeign struct Nested { pair: Pair }\n\nforeign struct Record {\n    counts: [u16; 5]\n    weight: f32\n    count: usize\n    next: ptr<u8>?\n    name: ptr<u8>\n    inner: Inner\n    nested: Nested\n    last: ptr<u8>\n    lanes: Simd<u8, 16>\n}\n\nforeign \"one\" {\n    fn made(n: isize) -> Record\n    fn wrong(at: i32)\n}\n\npub fn checked()\n    needs Foreign\n{\n    let r = made(1)\n    let counts = r.counts\n    let inner = r.inner.wide\n    if !(r.weight == 1.5f32) { wrong(0) }\n    if !(r.count == 1usize) { wrong(1) }\n    if !(address(r.next) == 9) { wrong(2) }\n    if !(r.name.address() == 10) { wrong(3) }\n    if !(inner[0] == 7) { wrong(4) }\n    if !(inner[1] == 1) { wrong(5) }\n    if !(inner[2] == 5) { wrong(6) }\n    if !(r.nested.pair.high == 4) { wrong(7) }\n    if !(r.nested.pair.low == -3) { wrong(8) }\n    if !(r.last.address() == 6) { wrong(9) }\n";
    let checks: String = (0..40).map(|k| format!("    if !(r.lanes.lane({}) == {k}u8) {{ wrong({k}) }}\n", k % 16)).collect();
    let directory = std::env::temp_dir().join(format!("dream-growth-{}-questions", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = directory.join("main.dream");
    std::fs::write(&source, format!("{PROGRAM}{checks}}}\n")).unwrap();
    let run = Command::new("sh").args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, env!("CARGO_BIN_EXE_dream"), "check", "--accept-assume", "--no-cache"]).arg(&source).output().unwrap();
    std::fs::remove_dir_all(directory).unwrap();
    assert!(run.status.success(), "{run:?}");
}

#[test]
fn a_value_that_hundreds_of_conditions_change() {
    let mut body = String::from("    var p = Point { x: seed, y: seed +% 1, z: 3 }\n    var a = [seed; 8]\n    var e = A(seed)\n");
    for k in 0..300 {
        writeln!(body, "    if seed > {k} {{ p.x = p.y +% {k} }}\n    if seed != {k} {{ p = Point {{ x: p.y, y: p.z, z: p.x }} }}").unwrap();
        writeln!(body, "    if seed > {k} {{ a[{}] = a[{}] +% {k} }}", k % 8, (k + 3) % 8).unwrap();
        writeln!(body, "    if seed != {k} {{\n        e = match e {{\n            A(x) => B(x, {k})\n            B(x, y) => A(x +% y)\n        }}\n    }}").unwrap();
    }
    body.push_str("    let last = match e {\n        A(x) => x\n        B(x, y) => x ^ y\n    }\n    Out.println(\"{p.x} {p.y} {a[0]} {a[5]} {last}\")\n");
    compiles_in_time("conditions", "struct Point { x: u32, y: u32, z: u32 }\nenum Either { A(u32), B(u32, u32) }\n", &body);
}

#[test]
fn a_constant_of_hundreds_of_thousands_of_texts() {
    let before = "comptime fn named() -> Vec<String> {\n    var all: Vec<String> = []\n    for i in 0..300_000usize { all.push(\"name{i}\") }\n    all\n}\nconst NAMES: [String] = named()\n";
    compiles_in_time("texts", before, "    Out.println(\"{NAMES[(seed as usize) % NAMES.len]}\")\n");
}

#[cfg(unix)]
#[test]
fn thousands_of_structures_that_derive_and_a_store_of_their_proofs() {
    let directory = std::env::temp_dir().join(format!("dream-growth-{}-derived", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let source = directory.join("main.dream");
    let mut text = String::new();
    (0..4000).for_each(|k| writeln!(text, "@derive(Eq, Hash, Clone, Debug)\nstruct S{k} {{\n    id: u32\n    tags: Vec<u32>\n    more: Option<u64>\n}}").unwrap());
    std::fs::write(&source, text + "fn main() {}\n").unwrap();
    let built = Command::new("sh").args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, env!("CARGO_BIN_EXE_dream"), "build", "--release", "--cache"]).arg(directory.join("store")).arg("-o").arg(directory.join("program")).arg(&source).output().unwrap();
    std::fs::remove_dir_all(directory).unwrap();
    assert!(built.status.success(), "{built:?}");
}

#[cfg(unix)]
#[test]
fn one_error_among_thousands_of_implementations_that_many_functions_lead_to() {
    let mut text = String::from("trait Area {\n    fn area(self) -> u32\n}\nfn twice<T: Area>(x: T) -> u32 { x.area() ^ 1 }\n");
    (0..8000).for_each(|k| writeln!(text, "struct S{k} {{\n    n: u32\n}}\nimpl Area for S{k} {{\n    fn area(self) -> u32 {{ self.n ^ {k} }}\n}}\nfn g{k}(xs: [u32], x: u32) -> u32 {{\n    if x < 9 && xs.len > 9 {{ xs[x as usize] ^ twice(S{k} {{ n: x }}) }} else {{ 0 }}\n}}").unwrap());
    let source = std::env::temp_dir().join(format!("dream-growth-{}-one-error.dream", std::process::id()));
    std::fs::write(&source, text + "fn main() {\n    let x: u32 = \"\"\n}\n").unwrap();
    let done = Command::new("sh").args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, env!("CARGO_BIN_EXE_dream"), "build", "--release", "--no-cache", "-o", "/dev/null"]).arg(&source).output().unwrap();
    std::fs::remove_file(source).unwrap();
    let told = String::from_utf8_lossy(&done.stderr);
    assert!(done.status.code() == Some(1) && told.contains("\n1 error; "), "{:?}: {told}", done.status);
}

fn checked(name: &str, text: &str) -> String {
    let file = std::env::temp_dir().join(format!("dream-growth-{}-checked-{name}.dream", std::process::id()));
    std::fs::write(&file, text).unwrap();
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache"]).arg(&file).output().unwrap();
    std::fs::remove_file(&file).unwrap();
    let told = String::from_utf8_lossy(&ran.stderr).into_owned();
    assert_eq!(ran.status.success(), !told.contains("error"), "{told}");
    told
}

fn is_checked_in_time(name: &str, text: &str) {
    let file = std::env::temp_dir().join(format!("dream-growth-{}-asked-{name}.dream", std::process::id()));
    std::fs::write(&file, text).unwrap();
    let dream = env!("CARGO_BIN_EXE_dream");
    let mut check = Command::new(if cfg!(unix) { "sh" } else { dream });
    if cfg!(unix) {
        check.args(["-c", "ulimit -t $0; exec \"$@\"", PROCESSOR_SECONDS, dream]);
    }
    let ran = check.args(["check", "--no-cache"]).arg(&file).output().unwrap();
    std::fs::remove_file(&file).unwrap();
    assert!(ran.status.success(), "{name}: {} {}", ran.status, String::from_utf8_lossy(&ran.stderr));
}

#[test]
fn a_ghost_that_reaches_thousands_of_functions_in_many_files() {
    const FILES: usize = 40;
    const EACH: usize = 100;
    let directory = std::env::temp_dir().join(format!("dream-growth-{}-ghosts-in-files", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    for file in 0..FILES {
        let mut text = if file + 1 < FILES { format!("use part_{}.f{}\n\n", file + 1, (file + 1) * EACH) } else { String::new() };
        for i in file * EACH..(file + 1) * EACH {
            let next = if i + 1 < FILES * EACH { format!("f{}(x) ^ {i}", i + 1) } else { "x".to_owned() };
            writeln!(text, "pub fn f{i}(x: u32) -> u32 {{ {next} }}").unwrap();
        }
        std::fs::write(directory.join(format!("part_{file}.dream")), text).unwrap();
    }
    let main = |smaller: &str| {
        format!("use part_0.f0

ghost fn after(ops: [u32], s: u32) -> u32 {{
    if ops.len == 0 {{ s }} else {{ f0(ops[ops.len - 1] ^ after({smaller}, s)) }}
}}
@folded
ghost fn wrapped(ops: [u32], s: u32) -> u32 {{ after(ops, s) }}
ghost fn none(ops: [u32], s: u32)
    requires ops.len == 0
    ensures wrapped(ops, s) == s
{{}}
fn main() {{ assert wrapped([], 7) == 7 by none([], 7) }}
")
    };
    let check = |text: String| {
        std::fs::write(directory.join("main.dream"), text).unwrap();
        let started = Instant::now();
        let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache", "main.dream"]).current_dir(&directory).output().unwrap();
        assert!(started.elapsed() < LIMIT);
        (ran.status.success(), String::from_utf8_lossy(&ran.stderr).into_owned())
    };
    let (is_right, told) = check(main("ops[..ops.len - 1]"));
    assert!(is_right, "{told}");
    let (is_right, told) = check(main("ops"));
    assert!(!is_right && told.contains("E0705"), "{told}");
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn circles_of_ghosts_through_thousands_of_functions() {
    let ring = |n: usize, last: &str| {
        let one = |i: usize| format!("ghost fn g{i}(x: u32) -> u32 {{ if x == 0 {{ {i} }} else {{ g{}({}) }} }}\n", (i + 1) % n, if i + 1 < n { "x" } else { last });
        (0..n).map(one).collect::<String>() + "fn main() {}\n"
    };
    let of_many_arguments = |n: usize, last: &str| {
        let one = |i: usize| format!("ghost fn g{i}(a: u32, b: u32, c: u32, d: u32, x: u32) -> u32 {{ if x == 0 {{ {i} }} else {{ g{}(a, b, c, d, {}) }} }}\n", (i + 1) % n, if i + 1 < n { "x" } else { last });
        (0..n).map(one).collect::<String>() + "fn main() {}\n"
    };
    is_checked_in_time("ring", &ring(3000, "x - 1"));
    is_checked_in_time("ring-of-many-arguments", &of_many_arguments(1000, "x - 1"));
    let told = checked("ring-without-an-end", &ring(3000, "x"));
    assert!(told.contains("E0705"), "{told}");
}

#[test]
fn constants_that_rest_on_the_same_one_of_every_part() {
    let mut text = String::from(
        "struct Holds<T> { c: static fn(mut Option<T>, T) }
fn no<T: Copy>(mut into: Option<T>, it: T) { into = None }
trait Part<T> {
    const HAS: bool
    const GIVES: Holds<T>
}
struct Leaf {}
impl<T: Copy> Part<T> for Leaf {
    const HAS: bool = true
    const GIVES: Holds<T> = Holds { c: no }
}
",
    );
    for i in 0..3000 {
        writeln!(text, "struct P{i}<A, B> {{ a: A, b: B }}\nimpl<T: Copy, A: Part<T>, B: Part<T>> Part<T> for P{i}<A, B> {{\n    const HAS: bool = A.HAS || B.HAS\n    const GIVES: Holds<T> = if A.HAS {{ A.GIVES }} else {{ B.GIVES }}\n}}").unwrap();
    }
    text += "struct Line<T> { t: T }\nimpl<T: Copy> Line<T> {\n";
    (0..1000).for_each(|i| writeln!(text, "    const C{i}: Holds<T> = Line<T>.C{}", i + 1).unwrap());
    text += "    const C1000: Holds<T> = Holds { c: no }\n}\nfn gives<T: Copy, A: Part<T>>(_a: A) -> Holds<T> { A.GIVES }\n";
    text += "fn main() {\n    let a: Holds<str> = gives(P7 { a: P8 { a: Leaf {}, b: Leaf {} }, b: Leaf {} })\n    let b: Holds<str> = Line<str>.C0\n    var last: Option<str> = None\n    (a.c)(mut last, \"a\")\n    (b.c)(mut last, \"b\")\n}\n";
    is_checked_in_time("constants", &text);
}

#[test]
fn methods_that_change_what_they_are_called_on() {
    let methods = |n: usize, one: &dyn Fn(usize) -> String| (0..n).map(one).collect::<String>();
    let of_one = |n: usize, more: &str| {
        let head = |i: usize| format!("    fn m{i}(mut self{more})");
        let (told, made) = (methods(n, &|i| head(i) + "\n"), methods(n, &|i| head(i) + " { self.n += 1 }\n"));
        format!("struct S {{ n: u32 = 0 }}\ntrait T {{\n{told}}}\nimpl T for S {{\n{made}}}\nfn main() {{}}\n")
    };
    let of_many = |n: usize| {
        let head = |i: usize| format!("fn m{i}(mut self, x: any T{}, mut y: any T{}, s: str)", (i + 1) % n, (i * 7 + 3) % n);
        methods(n, &|i| format!("trait T{i} {{ {} }}\nstruct S{i} {{ n: usize }}\nimpl T{i} for S{i} {{ {} {{ self.n += 1 }} }}\n", head(i), head(i))) + "fn main() {}\n"
    };
    for n in [10, 40, 400] {
        is_checked_in_time("one", &of_one(n, ""));
        is_checked_in_time("callbacks", &of_one(n, ", f: fn(mut Self, str), move all: Vec<String>, x: any T"));
        is_checked_in_time("many", &of_many(n));
    }
}

const PARTS: &str = "\
use std.lock.Lock

trait Part: Owned { type View: Owned
    fn make(self) -> Self.View needs Alloc }
trait Program: Owned { fn number(self) -> usize }
trait Turns: Owned { fn turn(self) -> any Program needs Alloc }
trait Named { fn name(self) -> usize }
trait Step { type Next: Step
    fn go(self) -> any Program needs Alloc }
struct Same<C: Part> { view: C.View }
struct Turner<C: Part> { part: C }
struct Quiet { n: usize }
struct Sharing { n: u32 }
struct Harmless { n: u32 }
impl<C: Part> Program for Same<C> { fn number(self) -> usize { 1 } }
impl Program for Quiet { fn number(self) -> usize { self.n } }
impl<C: Part> Turns for Turner<C> { fn turn(self) -> any Program needs Alloc { Same<C> { view: self.part.make() } } }
impl Part for Sharing { type View = Lock<String>
    fn make(self) -> Lock<String> needs Alloc { Lock.new(\"abc\".to_string()) } }
impl Part for Harmless { type View = Vec<u32>
    fn make(self) -> Vec<u32> { [] } }
fn size<T: Named>(x: T) -> usize { x.name() }
fn over<S: Step>(s: S) -> any Program needs Alloc { s.go() }
fn last<C: Part>(part: C) -> any Program needs Alloc { Same<C> { view: part.make() } }
";

#[test]
fn what_is_hidden_behind_an_object_is_found_in_programs_of_any_size() {
    let all = |n: usize, one: &dyn Fn(usize) -> String| (0..n).map(one).collect::<String>();
    let program = |text: String, call: &str, of: &str| format!("{PARTS}{text}\nfn main()\n    needs Alloc\n{{\n    _ = {}\n}}\n", call.replace("PART", &format!("{of} {{ n: 1 }}")).replace("TYPE", of));
    let types = |n| {
        let named = all(n, &|i| format!("struct S{i} {{ n: usize }}\nimpl Named for S{i} {{ fn name(self) -> usize {{ self.n }} }}\n"));
        let sums = all(n, &|i| format!("    sum += size(S{i} {{ n: 1 }})\n"));
        format!("{named}fn all<C: Part>(move part: C) -> any Program\n    needs Alloc\n{{\n    var sum = 0usize\n{sums}    _ = sum\n    let t: any Turns = Turner<C> {{ move part }}\n    t.turn()\n}}\n")
    };
    let calls = |n| {
        let functions = all(n, &|i| format!("fn f{i}<C: Part>(part: C) -> usize {{ {i} }}\n"));
        let sums = all(n, &|i| format!("    sum += f{i}(part)\n"));
        format!("{functions}fn all<C: Part>(part: C) -> any Program\n    needs Alloc\n{{\n    var sum = 0usize\n{sums}    _ = sum\n    last(part)\n}}\n")
    };
    let steps = |n: usize| {
        all(n + 1, &|i| {
            let goes = if i == n { "Same<C> { view: self.part.make() }" } else { "Quiet { n: 1 }" };
            format!("struct L{i}<C: Part> {{ part: C }}\nimpl<C: Part> Step for L{i}<C> {{ type Next = L{}<C>\n    fn go(self) -> any Program needs Alloc {{ {goes} }} }}\n", (i + 1).min(n))
        })
    };
    let found = "`Lock<String>` behind `any Program`";
    let lost = "cannot be followed";
    let from_first = "over(L0<TYPE> { part: PART })";
    for (name, text, call, says) in [
        ("types", types(5), "all(PART)", found),
        ("types", types(300), "all(PART)", found),
        ("calls", calls(5), "all(PART)", found),
        ("calls", calls(300), "all(PART)", found),
        ("calls", calls(5000), "all(PART)", lost),
        ("steps", steps(5), from_first, found),
        ("steps", steps(200), from_first, found),
        ("steps", steps(300), from_first, lost),
    ] {
        let told = checked(name, &program(text.clone(), call, "Sharing"));
        assert!(told.contains("E0505") && told.contains(says), "{name}: {told}");
        let told = checked(name, &program(text, call, "Harmless"));
        assert!(told.is_empty() || name == "steps" && says == lost && told.contains(lost), "{name}: {told}");
    }
}

#[test]
fn associated_types_that_never_end_hide_nothing() {
    let marks = "struct Mark<T> { n: usize, m: Option<static fn(T) -> bool> }\nimpl<T> Step for Mark<T> { type Next = Mark<Mark<T>>\n    fn go(self) -> any Program needs Alloc { Quiet { n: self.n } } }\n";
    let main = "fn both<T>(s: Mark<T>) -> any Program needs Alloc { over(s) }\nfn main()\n    needs Alloc\n{\n    let m: Mark<u8> = Mark { n: 1, m: None }\n    _ = over(m)\n    _ = both(m)\n}\n";
    assert_eq!(checked("endless", &format!("{PARTS}{marks}{main}")), "");
    let ever_larger = "struct Mark<T> { n: usize, m: Option<static fn(Mark<Mark<T>>, Mark<(T, T)>) -> Mark<[T; 2]>> }\nfn of<T>(m: Mark<T>) -> Mark<T> { Mark { n: m.n, m: m.m } }\nfn main()\n    needs Out\n{\n    let m: Mark<u8> = Mark { n: 1, m: None }\n    Out.println(\"{of(m).n}\")\n}\n";
    assert!(checked("ever_larger", ever_larger).contains("E0234"));
}

#[test]
fn thousands_of_traits_that_lead_to_one_another() {
    const MANY: usize = 3000;
    let one = |i: usize, head: String, inside: &str| format!("trait T{i}{head} {{ {inside}\n    fn f{i}(self) -> i64 }}\n");
    let of_one = |i: usize, inside: &str| format!("impl T{i} for A {{ {inside}\n    fn f{i}(self) -> i64 {{ self.x }} }}\n");
    let mut above = String::from("struct A { x: i64 }\n");
    let mut led_to = above.clone();
    for i in 0..MANY {
        above += &one(i, if i == 0 { String::new() } else { format!(": T{}", i - 1) }, "");
        above += &of_one(i, "");
        let is_last = i + 1 == MANY;
        led_to += &one(i, String::new(), &if is_last { String::new() } else { format!("type N: T{}", i + 1) });
        led_to += &of_one(i, if is_last { "" } else { "type N = A" });
    }
    writeln!(above, "fn go<X: T{}>(x: X) -> i64 {{ x.f0() }}\nfn main() {{ _ = go(A {{ x: 1 }}) }}", MANY - 1).unwrap();
    led_to += "fn go<X: T0>(x: X) -> i64 { x.f0() }\nfn main() { _ = go(A { x: 1 }) }\n";
    is_checked_in_time("above", &above);
    is_checked_in_time("led-to", &led_to);
}
