mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::{Path, PathBuf};

const TARGETS: [&str; 6] = ["x86_64-linux", "aarch64-linux", "riscv64-linux", "aarch64-macos", "wasm32-wasi", "wasm32-web"];

fn size(program: &str, target: &str, how: &str) -> Option<u64> {
    let output = scratch().join(format!("small-{}-{target}{how}", program.replace('/', "-")));
    let proven = proven(program);
    let (cache, copy) = proven.as_ref().map_or(("--no-cache", program), |p| (&p.cache, &p.program));
    let built = compiler(&["build", how, "--strip", "-j4", cache, "--locked", &format!("--target={target}"), copy, "-o", output.to_str().unwrap()]);
    drop(proven);
    let size = (built.exit == 0).then(|| std::fs::metadata(&output).unwrap().len());
    _ = std::fs::remove_file(&output);
    size
}

fn compare_sizes(programs: &[PathBuf], targets: impl Fn(usize) -> Vec<&'static str>) {
    let named = |p: &Path| p.strip_prefix(repository()).unwrap().to_str().unwrap().to_owned();
    let all: Vec<(String, &str)> = programs.iter().enumerate().flat_map(|(i, p)| targets(i).into_iter().map(move |t| (named(p), t))).collect();
    let sizes = par_map(all.len(), 1, |i| {
        let (program, target) = &all[i];
        let fast = size(program, target, "-O")?;
        let small = size(program, target, "--small").unwrap_or_else(|| panic!("{program} compiles for {target} with -O and not with --small"));
        Some((fast, small))
    });
    let larger: Vec<String> = all.iter().zip(&sizes).filter_map(|((program, target), s)| s.filter(|(fast, small)| small > fast).map(|(fast, small)| format!("{program} on {target}: {small} bytes with --small, {fast} with -O"))).collect();
    assert!(larger.is_empty(), "{}", larger.join("\n"));
    let built: Vec<_> = sizes.into_iter().flatten().collect();
    let (fast, small) = built.iter().fold((0, 0), |sum, s| (sum.0 + s.0, sum.1 + s.1));
    println!("{} programs, {small} bytes with --small, {fast} with -O", built.len());
    assert!(built.len() * 2 > all.len() && small * 100 < fast * 85);
}

#[test]
fn no_example_is_larger_with_small() {
    compare_sizes(&cases("examples", "dream", true), |i| vec![TARGETS[i % TARGETS.len()], TARGETS[(i + TARGETS.len() / 2) % TARGETS.len()]]);
}

#[test]
fn what_is_known_while_compiling_is_left_out_with_small_too() {
    let programs = [("a_shared_arena_is_released_once", "aarch64-linux"), ("a_shared_arena_is_released_once", "aarch64-macos"), ("derive_display", "aarch64-linux"), ("structs", "x86_64-linux"), ("text", "riscv64-linux"), ("text_replaced_through_parameters", "wasm32-web")];
    let larger: Vec<_> = par_map(programs.len(), 1, |i| {
        let (name, target) = programs[i];
        let program = format!("tests/run/{name}.dream");
        let [fast, small] = ["-O", "--small"].map(|how| size(&program, target, how).unwrap());
        (small > fast).then(|| format!("{program} on {target}: {small} bytes with --small, {fast} with -O"))
    });
    assert!(larger.iter().all(Option::is_none), "{larger:?}");
}

#[test]
#[ignore = "every example for every target and every program of the tests, for a machine with time"]
fn no_program_is_larger_with_small() {
    compare_sizes(&cases("examples", "dream", true), |_| TARGETS.to_vec());
    let programs: Vec<PathBuf> = ["tests/run", "tests/programs", "tests/guide"].into_iter().flat_map(|d| cases(d, "dream", true)).collect();
    compare_sizes(&programs, |i| vec![TARGETS[i % TARGETS.len()]]);
}

#[test]
fn a_released_program_does_not_say_where_it_was_made() {
    let home = scratch().join("the-folder-of-a-person");
    std::fs::create_dir_all(home.join("parts")).unwrap();
    std::fs::write(home.join("shown.dream"), "use parts.third.third\n\nfn main(args: [str])\n    needs Out\n{\n    Out.println(third(args))\n}\n\ntest \"of three\" {\n    assert third([\"a\", \"b\", \"c\"]) == \"d\"\n}\n").unwrap();
    std::fs::write(home.join("parts/third.dream"), "pub fn third(of: [str]) -> str {\n    of[2]\n}\n").unwrap();
    let source = home.join("shown.dream");
    let source = source.to_str().unwrap();
    for target in TARGETS.into_iter().chain(["x86_64-windows", "x86_64-freebsd", "x86_64-android"]) {
        for how in ["-O", "--small"] {
            let output = scratch().join(format!("shown-{target}{how}"));
            let built = compiler(&["build", how, "--no-cache", "--locked", &format!("--target={target}"), source, "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{target}: {}", built.stderr);
            let bytes = std::fs::read(&output).unwrap();
            _ = std::fs::remove_file(&output);
            let has = |text: &str| bytes.windows(text.len()).any(|w| w == text.as_bytes());
            assert_eq!((has("the-folder-of-a-person"), has("parts/third.dream")), (false, true), "{target} {how}");
        }
    }
    let tested = compiler(&["test", "-O", "--no-cache", source]);
    let said = tested.stdout + &tested.stderr;
    assert!(tested.exit != 0 && said.contains("shown.dream:10") && !said.contains("the-folder-of-a-person"), "{said}");
}

fn word(program: &[u8], at: u64, n: usize) -> u64 {
    program[at as usize..][..n].iter().rev().fold(0, |v, b| v << 8 | *b as u64)
}

fn code_and_padding(program: &[u8]) -> (u64, u64) {
    let word = |at, n| word(program, at, n);
    let sections: Vec<[u64; 4]> = (0..word(60, 2)).map(|i| word(40, 8) + 64 * i).map(|s| [word(s + 4, 4), word(s + 8, 8), word(s + 24, 8), word(s + 32, 8)]).collect();
    let code = sections.iter().filter(|s| s[0] == 1 && s[1] & 4 != 0).map(|s| s[3]).sum();
    let symbols = sections.iter().find(|s| s[0] == 2).expect("the program has names");
    let functions: std::collections::BTreeSet<(u64, u64)> = (0..symbols[3] / 24).map(|i| symbols[2] + 24 * i).filter(|s| word(s + 4, 1) & 15 == 2).map(|s| (word(s + 8, 8), word(s + 16, 8))).collect();
    (code, code - functions.iter().map(|f| f.1).sum::<u64>())
}

#[test]
fn nothing_lies_between_the_functions_of_a_program_made_for_size() {
    for target in ["x86_64-linux", "aarch64-linux"] {
        let built = |how: &str| {
            let output = scratch().join(format!("padding-{target}{how}"));
            let built = compiler(&["build", how, "--no-cache", &format!("--target={target}"), "examples/threaded_vm.dream", "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{}", built.stderr);
            let measured = code_and_padding(&std::fs::read(&output).unwrap());
            _ = std::fs::remove_file(&output);
            measured
        };
        let ((fast, _), (small, padding)) = (built("-O"), built("--small"));
        assert!(small < fast && padding * 200 < small, "{target}: {padding} of {small} bytes are padding");
    }
}

fn code_of(program: &[u8], function: &str) -> Vec<u8> {
    let word = |at, n| word(program, at, n);
    let section = |i: u64| word(40, 8) + 64 * i;
    let symbols = (0..word(60, 2)).map(section).find(|s| word(s + 4, 4) == 2).expect("the program has names");
    let names = word(section(word(symbols + 40, 4)) + 24, 8);
    let is_it = |s: &u64| program[(names + word(*s, 4)) as usize..].strip_prefix(function.as_bytes()).is_some_and(|rest| rest[0] == 0 || rest[0] == b'.');
    let found = (0..word(symbols + 32, 8) / 24).map(|i| word(symbols + 24, 8) + 24 * i).find(is_it).unwrap_or_else(|| panic!("the program has {function}"));
    let within = section(word(found + 6, 2));
    let start = word(found + 8, 8) - word(within + 16, 8) + word(within + 24, 8);
    program[start as usize..][..word(found + 16, 8) as usize].to_vec()
}

fn beginning_of(program: &[u8], function: &str) -> u64 {
    let word = |at, n| word(program, at, n);
    let section = |i: u64| word(40, 8) + 64 * i;
    let symbols = (0..word(60, 2)).map(section).find(|s| word(s + 4, 4) == 2).expect("the program has names");
    let names = word(section(word(symbols + 40, 4)) + 24, 8);
    let is_it = |s: &u64| program[(names + word(*s, 4)) as usize..].strip_prefix(function.as_bytes()).is_some_and(|rest| rest[0] == 0 || rest.starts_with(b".link\0"));
    let found = (0..word(symbols + 32, 8) / 24).map(|i| word(symbols + 24, 8) + 24 * i).find(is_it).unwrap_or_else(|| panic!("the program has {function}"));
    word(found + 8, 8)
}

const FOR_C: &str = "@trusted

@align(4096)
pub foreign fn on_a_page(x: u64) -> u64 { x * 3 + 7 }

@align(128)
pub foreign fn in_a_line(x: u64) -> u64 { x * 3 + 7 }

@align(64)
@noinline
fn mixed(xs: [u64]) -> u64 {
    var s = 7u64
    for x in xs { s = s *% 31 +% x }
    s
}

pub foreign fn of_three(a: u64, b: u64, c: u64) -> u64 { mixed([a, b, c]) }
";

#[test]
fn functions_begin_at_the_multiple_that_align_says() {
    const PROGRAM: &str = "tests/run/functions_at_a_multiple.dream";
    let dir = scratch().join("at-a-multiple");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("for_c.dream"), FOR_C).unwrap();
    let for_c = dir.join("for_c.dream");
    let own = [("hashed", 64), ("hashed_too", 256), ("hashed_alike", 64), ("seldom", 2048), ("first_of<u64>", 4096)].map(|(f, n)| (format!("functions_at_a_multiple.{f}"), n));
    let library = [("on_a_page", 4096), ("in_a_line", 128), ("for_c.mixed", 64)].map(|(f, n)| (f.to_owned(), n));
    for target in ["x86_64-linux", "aarch64-linux", "riscv64-linux", "x86_64-freebsd", "aarch64-freebsd"] {
        for how in ["-O", "--small", "--debug"] {
            for (source, name, functions) in [(PROGRAM, "program", &own[..]), (for_c.to_str().unwrap(), "for_c.a", &library[..])] {
                let output = dir.join(name);
                let built = compiler(&["build", how, "--no-cache", &format!("--target={target}"), source, "-o", output.to_str().unwrap()]);
                assert_eq!(built.exit, 0, "{target} {how}: {}", built.stderr);
                let bytes = std::fs::read(&output).unwrap();
                let object = if name == "program" { 0 } else { bytes.windows(4).position(|w| w == b"\x7fELF").unwrap() };
                for (f, multiple) in functions {
                    let at = beginning_of(&bytes[object..], f);
                    assert_eq!(at % multiple, 0, "{target} {how}: {f} begins at {at:#x}");
                }
            }
        }
    }
    let web = compiler(&["build", "-O", "--no-cache", "--target=wasm32-wasi", PROGRAM, "-o", dir.join("program.wasm").to_str().unwrap()]);
    assert!(web.exit == 0 && web.stderr.contains("warning[W0529]: `@align` on `hashed` means nothing in WebAssembly"), "{}", web.stderr);
}

#[test]
fn every_way_of_a_handler_has_its_own_jump_to_the_next() {
    for how in ["-O", "--small"] {
        let output = scratch().join(format!("two-ways{how}"));
        let built = compiler(&["build", how, "--no-cache", "--target=x86_64-linux", "tests/run/handlers_with_two_ways.dream", "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let program = std::fs::read(&output).unwrap();
        _ = std::fs::remove_file(&output);
        for handler in ["add", "sub", "mul", "least"] {
            let code = code_of(&program, &format!("handlers_with_two_ways.{handler}"));
            let jumps = code.windows(2).filter(|w| w[0] == 0xff && w[1] >> 3 & 7 == 4).count();
            assert_eq!(jumps, 2, "{how}: {handler} goes on by {jumps} jumps of its own\n{code:02x?}");
        }
    }
}

const WAYS_OUT: &str = "@noinline
fn step(x: u64) -> u64 { x *% 31 ^ x >> 7 }

@noinline
fn one(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let p = step(a)
    p +% b *% c ^ d +% a
}

@noinline
fn two(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let p = step(b)
    p +% a *% d ^ c +% b
}

@noinline
fn three(a: u64, b: u64, c: u64, d: u64) -> u64 {
    let p = step(c)
    p +% d *% a ^ b +% c
}

fn main(args: [str])
    needs Out
{
    var sum = args.len as u64
    for i in 0..9u64 { sum ^= one(i, sum, 2, 3) +% two(i, 1, sum, 3) +% three(sum, 1, 2, i) }
    Out.println(\"{sum}\")
}
";

#[test]
fn a_short_function_made_for_size_returns_by_itself() {
    let dir = scratch().join("ways-out");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("ways.dream");
    std::fs::write(&source, WAYS_OUT).unwrap();
    for (target, returns) in [("x86_64-linux", &[0xc3][..]), ("aarch64-linux", &0xd65f_03c0u32.to_le_bytes()[..])] {
        for how in ["-O", "--small"] {
            let output = dir.join(format!("{target}{how}"));
            let built = compiler(&["build", how, "--no-cache", &format!("--target={target}"), source.to_str().unwrap(), "-o", output.to_str().unwrap()]);
            assert_eq!(built.exit, 0, "{}", built.stderr);
            let program = std::fs::read(&output).unwrap();
            for function in ["one", "two", "three"] {
                let code = code_of(&program, &format!("ways.{function}"));
                assert!(code.ends_with(returns), "{target} {how}: {function} jumps into the end of another function\n{code:02x?}");
            }
        }
    }
}

#[test]
fn a_module_marked_small_is_made_for_size_and_the_rest_for_speed() {
    let dir = scratch().join("marked");
    std::fs::create_dir_all(&dir).unwrap();
    let sums = |name: &str, by: u32| format!("@noinline\npub fn {name}(xs: [i32]) -> i64 {{\n    var t = 0i64\n    for x in xs {{ t = t +% (x as i64 *% {by}) }}\n    t\n}}\n");
    std::fs::write(dir.join("main.dream"), format!("use menu\nuse menu.total\n\n{}\nfn main(args: [str])\n    needs Out, Alloc\n{{\n    var xs: Vec<i32> = []\n    for i in 0..1000 {{ xs.push(i as i32 *% args.len as i32) }}\n    Out.println(\"{{sum(xs)}} {{total(xs)}} {{menu.holds(xs, 999)}}\")\n}}\n", sums("sum", 3))).unwrap();
    let menu = sums("total", 5) + "\n@noinline\npub fn holds(xs: [i32], x: i32) -> bool { xs.contains(x) }\n";
    let measured = |mark: &str, how: &str| {
        std::fs::write(dir.join("menu.dream"), format!("{mark}{menu}")).unwrap();
        let output = dir.join("marked");
        let built = compiler(&["build", how, "--no-cache", "--target=x86_64-linux", dir.join("main.dream").to_str().unwrap(), "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let program = std::fs::read(&output).unwrap();
        let sizes = ["main.sum", "menu.total", "menu.holds"].map(|f| code_of(&program, f).len());
        if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
            let ran = std::process::Command::new(&output).output().unwrap();
            assert_eq!(String::from_utf8_lossy(&ran.stdout), "1498500 2497500 true\n", "{mark} {how}");
        } else {
            skipped(&format!("the run of a program with {how}"), "this system runs no programs for x86_64-linux");
        }
        sizes
    };
    let (fast, marked, small) = (measured("", "-O"), measured("@small\n\n", "-O"), measured("", "--small"));
    assert_eq!((marked[0], fast[0]), (fast[0], fast[1]), "the code of the other module stays as it is");
    assert!(marked[1..] == small[1..] && (1..3).all(|k| marked[k] * 2 < fast[k]), "{fast:?} {marked:?} {small:?}");
}

#[test]
fn what_a_person_wants_laid_in_is_laid_in_with_small() {
    let dir = scratch().join("laid-in");
    std::fs::create_dir_all(&dir).unwrap();
    let text = "struct S { a: [i64; 8] }\n\nMARK\nfn mix(mut s: S, i: usize, k: i64) -> i64 {\n    var h = s.a[i & 7] +% k\n    h = (h ^ (h >> 31)) *% 0x7fb5d329728ea185\n    h = (h ^ (h >> 27)) *% 0x1db54a32d192ed03\n    s.a[(i +% 1) & 7] = h ^ (h >> 33)\n    h\n}\n\nfn main(args: [str])\n    needs Out\n{\n    var s = S { a: [1; 8] }\n    var t = 0i64\n    for i in 0..args.len * 1000 {\n        t = t +% mix(mut s, i, 1)\n        if t & 1 == 0 { t = t +% mix(mut s, i * 3, 7) }\n        if t & 6 == 0 { t = t ^ mix(mut s, i * 5, 9) }\n    }\n    Out.println(\"{t}\")\n}\n";
    let calls = |target: &str, mark: &str| {
        let source = dir.join("mix.dream");
        std::fs::write(&source, text.replace("MARK\n", mark)).unwrap();
        let built = compiler(&["build", "--small", "--no-cache", "--emit=ir", target, source.to_str().unwrap(), "-o", dir.join("mix").to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        built.stdout.matches("call @mix.mix(").count()
    };
    for target in ["--target=x86_64-linux", "--target=aarch64-linux"] {
        assert_eq!((calls(target, ""), calls(target, "@inline\n")), (3, 0), "{target}");
    }
}

#[test]
fn a_function_that_calls_itself_with_a_closure_without_captures_is_there_once() {
    let dir = scratch().join("closure-once");
    std::fs::create_dir_all(&dir).unwrap();
    let text = "fn weigh(xs: [u32], keep: fn(u32) -> bool) -> u64 {\n    if xs.len < 4 { return xs.len as u64 }\n    var sum = 0u64\n    for (i, x) in xs.iter().enumerate() {\n        if keep(x) { sum = (sum ^ (x as u64 +% i as u64)) *% 271828183 }\n        if sum & 1 == 0 { sum = sum +% (sum >> 7) }\n    }\n    let middle = xs.len / 2\n    sum ^ weigh(xs[..middle], keep) ^ (weigh(xs[middle..], keep) << 1)\n}\n\nfn main(args: [str])\n    needs Out, Alloc\n{\n    var xs: Vec<u32> = []\n    for i in 0..args.len * 1000 { xs.push(i as u32 *% 2654435761) }\n    let limit = args.len as u32 * 5\n    Out.println(\"{weigh(xs, KEEP)}\")\n}\n";
    let copies = |keep: &str, how: &str| {
        let source = dir.join("weigh.dream");
        std::fs::write(&source, text.replace("KEEP", keep)).unwrap();
        let built = compiler(&["build", how, "--no-cache", "--emit=ir", source.to_str().unwrap(), "-o", dir.join("weigh").to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        built.stdout.matches(" 271828183\n").count()
    };
    for how in ["-O", "--small"] {
        assert_eq!(copies("|x| x % 3 == 0", how), 1, "{how}");
        assert!(copies("|x| x % limit == 0", how) > 0, "{how}");
    }
}

#[test]
fn a_record_of_a_row_is_read_where_it_stands_also_in_a_function_that_is_laid_in() {
    const PACK: &str = "struct Body { x: f32, y: f32, health: i32, team: u8, name: [u8; 13], target: u32, speed: f32 }\n\nstruct Sent { x: i32, y: i32, health: i32, team: u8, name: [u8; 13], target: u32 }\n\nfn pack(bodies: [Body], mut into: [Sent]) {\n    for (mut s, b) in into.iter_mut().zip(bodies.iter()) {\n        s = Sent {\n            x: (b.x * 64.0) as i32,\n            y: (b.y * 64.0) as i32,\n            health: b.health,\n            team: b.team,\n            name: b.name,\n            target: b.target\n        }\n    }\n}\n\nfn main(args: [str])\n    needs Out, Alloc\n{\n    var bodies: Vec<Body> = []\n    var sent: Vec<Sent> = []\n    for i in 0..args.len * 100 {\n        bodies.push(Body {\n            x: i as f32,\n            y: 1.5,\n            health: i as i32,\n            team: i as u8,\n            name: [i as u8; 13],\n            target: i as u32,\n            speed: 2.0\n        })\n        sent.push(Sent { x: 0, y: 0, health: 0, team: 0, name: [0; 13], target: 0 })\n    }\n    for _ in 0..args.len * 10 { pack(bodies, mut sent) }\n    var sum = 0i64\n    for s in sent { sum += s.x as i64 + s.y as i64 + s.health as i64 + s.name[3] as i64 + s.target as i64 }\n    Out.println(\"{sum}\")\n}\n";
    let dir = scratch().join("read-in-place");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("pack.dream");
    std::fs::write(&source, PACK).unwrap();
    for how in ["-O", "--release"] {
        let built = compiler(&["build", how, "--no-cache", "--emit=ir", source.to_str().unwrap(), "-o", dir.join("pack").to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        assert!(built.stdout.contains("memcopy"), "{how}");
        assert_eq!(built.stdout.lines().filter(|l| l.contains("memcopy") && l.ends_with("align 4")).count(), 0, "{how}: a record is copied to the stack to be read");
    }
}

#[test]
fn a_list_that_was_cut_is_known_to_be_readable_to_its_end() {
    const CELLS: &str = "struct Things {\n    x: Vec<f32>\n    y: Vec<f32>\n    cell: Vec<u32>\n}\n\n@noinline\nfn place(mut t: Things) {\n    let n = t.cell.len\n    let (x, y) = (t.x[..n], t.y[..n])\n    for i in 0..n {\n        t.cell[i] = ((y[i] * 0.25) as i32 + 1) as u32 * 82 + ((x[i] * 0.25) as i32 + 1) as u32\n    }\n}\n\nfn main(args: [str])\n    needs Alloc, Out\n{\n    let n = args.len * 1000\n    var t = Things { x: [5.0; n + 8], y: [9.0; n + 8], cell: [0; n] }\n    place(mut t)\n    Out.println(\"{t.cell[0]} {t.cell[n - 1]}\")\n}\n";
    let dir = scratch().join("cut");
    std::fs::create_dir_all(&dir).unwrap();
    let source = dir.join("cells.dream");
    std::fs::write(&source, CELLS).unwrap();
    let built = compiler(&["build", "-O", "--no-cache", "--emit=ir", "--target=x86_64-linux", source.to_str().unwrap(), "-o", dir.join("cells").to_str().unwrap()]);
    assert_eq!(built.exit, 0, "{}", built.stderr);
    assert!(built.stdout.contains("fptosi.i32x"), "a loop whose sums may overflow reads one number at a time");
}

#[test]
fn only_a_program_made_for_speed_holds_versions_for_newer_processors() {
    let has_wide_versions = |how: &str| {
        let output = scratch().join(format!("wide{how}"));
        let built = compiler(&["build", how, "--no-cache", "--target=x86_64-linux", "bench/programs/json.dream", "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let program = std::fs::read(&output).unwrap();
        _ = std::fs::remove_file(&output);
        let has = |name: &str| program.windows(name.len()).any(|w| w == name.as_bytes());
        (has("std.str.first_mistake_wide"), has("std.jsonindex.Index.fill_wide"))
    };
    assert_eq!(["-O", "--small", "--debug"].map(has_wide_versions), [(true, true), (false, false), (false, false)]);
}

#[test]
fn has_newer_cpu_tells_a_program_to_debug_what_runs_it() {
    const ASKS: &str = "use std.cpu.has_newer_cpu\n\n@newer_cpu\n@noinline\nfn twice(x: u64) -> u64 { x *% 2 }\n\nfn main(args: [str])\n    needs Out\n{\n    let x = args.len as u64\n    Out.println(\"{if has_newer_cpu() { twice(x) } else { x + x }}\")\n}\n";
    let source = scratch().join("asks.dream");
    std::fs::write(&source, ASKS).unwrap();
    for (how, is_in) in [("-O", true), ("--debug", true), ("--small", false)] {
        let output = scratch().join(format!("asks{how}"));
        let built = compiler(&["build", how, "--no-cache", "--target=x86_64-linux", source.to_str().unwrap(), "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}", built.stderr);
        let program = std::fs::read(&output).unwrap();
        _ = std::fs::remove_file(&output);
        assert_eq!(program.windows(10).any(|w| w == b"asks.twice"), is_in, "{how}");
    }
}

const SIZES: &str = include_str!("data/sizes");
const MODES: [&str; 3] = ["-O", "--small", "--debug"];

#[test]
fn programs_stay_within_their_sizes() {
    let programs = cases("bench/programs", "dream", true);
    let build = |i: usize| {
        let (program, how) = (&programs[i / 3], MODES[i % 3]);
        let name = program.file_stem().unwrap().to_str().unwrap();
        let output = scratch().join(format!("size-{name}{how}"));
        let built = compiler(&["build", how, "--strip", "-j2", "--no-cache", "--target=x86_64-linux", program.to_str().unwrap(), "-o", output.to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{name} {how}: {}", built.stderr);
        let size = std::fs::metadata(&output).unwrap().len();
        _ = std::fs::remove_file(&output);
        size
    };
    let sizes = par_map(programs.len() * 3, 1, build);
    let allowed = |name: &str| -> Option<Vec<u64>> { SIZES.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')).map(|l| l.split_whitespace().map(|n| n.parse().unwrap()).collect()) };
    let (mut table, mut over) = (String::new(), vec![]);
    let (mut sum, mut most) = ([0; 3], [0; 3]);
    for (program, sizes) in programs.iter().zip(sizes.chunks(3)) {
        let name = program.file_stem().unwrap().to_str().unwrap();
        table += &format!("{name} {} {} {}\n", sizes[0], sizes[1], sizes[2]);
        let allowed = allowed(name).unwrap_or_else(|| panic!("{name} has no line in data/sizes: {sizes:?}"));
        for k in 0..3 {
            sum[k] += sizes[k];
            most[k] += allowed[k];
            if sizes[k] * 100 > allowed[k] * 103 {
                over.push(format!("{name} {}: {} bytes instead of {}", MODES[k], sizes[k], allowed[k]));
            }
        }
    }
    println!("{table}{sum:?} of {most:?}");
    let grown: Vec<_> = (0..3).filter(|k| sum[*k] * 1000 > most[*k] * 1005).map(|k| format!("all together {}: {} bytes instead of {}", MODES[k], sum[k], most[k])).collect();
    assert!(over.is_empty() && grown.is_empty(), "programs have grown; find what was added and make it smaller, or write what is printed above to data/sizes if the work is worth it\n{}\n{}", over.join("\n"), grown.join("\n"));
}

const PAGE_SIZES: &str = include_str!("data/page_sizes");

#[cfg(unix)]
#[test]
fn pages_stay_within_their_sizes() {
    let names = ["scene", "swarm", "filters", "damage", "passes"];
    let folder = scratch().join("page-sizes");
    let sizes = par_map(names.len(), 1, |i: usize| {
        let to = folder.join(names[i]);
        std::fs::create_dir_all(&to).unwrap();
        let source = repository().join(format!("bench/frames/{}/page.dream", names[i]));
        let built = compiler(&["build", "-O", "--strip", "--no-cache", "--accept-assume", "--target=wasm32-web", source.to_str().unwrap(), "-o", to.join("page.wasm").to_str().unwrap()]);
        assert_eq!(built.exit, 0, "{}: {}", names[i], built.stderr);
        let of = |file: &str| {
            let packed = std::process::Command::new("gzip").args(["-9", "-n", "-c"]).arg(to.join(file)).output().unwrap();
            assert!(packed.status.success(), "{packed:?}");
            (std::fs::metadata(to.join(file)).unwrap().len(), packed.stdout.len() as u64)
        };
        let (loader, module) = (of("page.js"), of("page.wasm"));
        [loader.0 + module.0, loader.1 + module.1]
    });
    _ = std::fs::remove_dir_all(&folder);
    let table: String = names.iter().zip(&sizes).map(|(name, s)| format!("{name} {} {}\n", s[0], s[1])).collect();
    println!("{table}");
    let allowed = |name: &str, k: usize| -> u64 { PAGE_SIZES.lines().find_map(|l| l.strip_prefix(name)?.strip_prefix(' ')).unwrap().split(' ').nth(k).unwrap().parse().unwrap() };
    let mut over = vec![];
    for (name, sizes) in names.iter().zip(&sizes) {
        for (k, what) in ["plain", "compressed"].iter().enumerate() {
            if sizes[k] * 100 > allowed(name, k) * 102 {
                over.push(format!("{name} {what}: {} bytes instead of {}", sizes[k], allowed(name, k)));
            }
        }
    }
    assert!(over.is_empty(), "pages have grown; find what was added and make it smaller, or write this to data/page_sizes if the work is worth it\n{}\n{table}", over.join("\n"));
}

#[test]
fn the_parts_of_what_is_loaded_are_read_where_they_stand_in_debug_builds_too() {
    let dir = scratch().join("parts");
    std::fs::create_dir_all(&dir).unwrap();
    let text = "@trusted\n\nuse std.intrinsics.slice_ptr\n\n@noinline\nfn word(bytes: [u8], at: usize) -> usize\n    requires at < 8 && bytes.len == 16\n{\n    let [low, high] = slice_ptr(bytes).cast<[u8; 2]>().add(at).load()\n    low as usize | (high as usize) << 8\n}\n\nfn main()\n    needs Out\n{\n    let bytes = [7u8; 16]\n    Out.println(\"{word(bytes[..], 3)}\")\n}\n";
    let source = dir.join("words.dream");
    std::fs::write(&source, text).unwrap();
    let built = compiler(&["build", "--debug", "--no-cache", "--accept-assume", "--emit=ir", source.to_str().unwrap(), "-o", dir.join("words").to_str().unwrap()]);
    assert_eq!(built.exit, 0, "{}", built.stderr);
    let word = built.stdout.split("func @words.word(").nth(1).and_then(|f| f.split("\n}\n").next()).unwrap();
    assert!(!word.contains("memcopy") && word.matches("load.i8").count() >= 2, "{word}");
}
