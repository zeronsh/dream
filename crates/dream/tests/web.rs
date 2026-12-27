#[path = "common/page.rs"]
mod page;

use page::{build, node, repository, scratch};
use std::path::Path;
use std::process::Command;

fn intermediate(dir: &Path, program: &str) -> (String, String) {
    let copy = dir.join("page.dream");
    std::fs::write(&copy, program).unwrap();
    let built = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "--no-cache", "-O", "--target=wasm32-web", "--accept-assume", "--emit=ir", "-o"]).arg(dir.join("page.wasm")).arg(&copy).output().unwrap();
    (String::from_utf8(built.stdout).unwrap(), String::from_utf8(built.stderr).unwrap())
}

#[test]
fn a_page_and_a_program_agree_on_what_they_call() {
    let dir = scratch("border");
    let program = std::fs::read_to_string(repository().join("tests/web/border.dream")).unwrap();
    let (ir, said) = intermediate(&dir, &program);
    let declared = |name: &str| ir.lines().find(|l| l.starts_with(&format!("declare @\"{name}\"")) || l.starts_with(&format!("func @{name}("))).unwrap_or_else(|| panic!("no {name}\n{said}\n{ir}"));
    let words = |line: &str| line.split('(').nth(1).unwrap().split(')').next().unwrap().split(',').count();
    assert_eq!(words(declared("extern.say@./page.js")), 6);
    assert!(declared("extern.shown@./page.js").contains("-> i32"));
    for (name, given) in [("greet", 2), ("squares", 2), ("soften", 2), ("parsed", 2), ("first", 2), ("twice", 1), ("larger", 1), ("is_odd", 2)] {
        let line = declared(&format!("export.{name}"));
        assert!(words(line) == given && line.contains(" export "), "{line}");
    }
    assert_eq!(words(declared("extern.give@dream")), 3);
    assert_eq!(words(declared("extern.failed@dream")), 2);
    let types = std::fs::read_to_string(dir.join("page.d.ts")).unwrap();
    for line in ["twice(n: number): number", "larger(n: bigint): bigint", "is_odd(n: number, or: boolean): boolean", "greet(name: string): string", "squares(numbers: Float32Array): Float32Array", "soften(numbers: Float32Array): void", "parsed(text: string): bigint", "shown(n: number): boolean", "say(text: string, into: Uint8Array, numbers: Float32Array): number"] {
        assert!(types.contains(&format!("  {line}\n")), "{line}\n{types}");
    }
    let loader = std::fs::read_to_string(dir.join("page.js")).unwrap();
    assert!(loader.starts_with("import*as page0 from\"./page.js\"\n") && loader.contains("new URL(\"./page.wasm\",import.meta.url)"), "{loader}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_calls_a_program_and_is_called() {
    let program = repository().join("tests/web/border.dream");
    std::thread::scope(|all| {
        for more in [&["-O"][..], &[]] {
            let program = &program;
            all.spawn(move || {
                let dir = scratch(if more.is_empty() { "called-plain" } else { "called" });
                std::fs::copy(repository().join("tests/web/page.js"), dir.join("page.js")).unwrap();
                build(program, &dir.join("border.wasm"), more);
                node("border.mjs", &[&dir]);
                std::fs::remove_dir_all(&dir).unwrap();
            });
        }
    });
}

#[test]
fn a_type_of_a_program_lives_between_the_calls_of_a_page() {
    for more in [&["-O"][..], &[]] {
        let dir = scratch(if more.is_empty() { "kept-plain" } else { "kept" });
        build(&repository().join("tests/foreign/library/tally.dream"), &dir.join("tally.wasm"), more);
        node("tally.mjs", &[&dir]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
fn nothing_goes_on_after_a_panic_that_a_page_caught() {
    for more in [&["-O"][..], &[]] {
        let dir = scratch(if more.is_empty() { "nested-plain" } else { "nested" });
        std::fs::copy(repository().join("tests/web/nested_page.js"), dir.join("nested_page.js")).unwrap();
        build(&repository().join("tests/web/nested.dream"), &dir.join("nested.wasm"), more);
        node("nested.mjs", &[&dir]);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}

#[test]
fn a_page_calls_the_closures_that_it_is_given() {
    let program = repository().join("tests/web/calls.dream");
    std::thread::scope(|all| {
        for more in [&["-O"][..], &[]] {
            let program = &program;
            all.spawn(move || {
                let dir = scratch(if more.is_empty() { "calls-plain" } else { "calls" });
                std::fs::copy(repository().join("tests/web/calls_page.js"), dir.join("calls_page.js")).unwrap();
                build(program, &dir.join("calls.wasm"), more);
                let types = std::fs::read_to_string(dir.join("calls.d.ts")).unwrap();
                assert!(types.contains("  listed(f: (x0: Float32Array, x1: Float64Array) => number): number\n") && types.contains("  wide(f: (x0: bigint, x1: bigint) => bigint): bigint\n"), "{types}");
                node("calls.mjs", &[&dir]);
                std::fs::remove_dir_all(&dir).unwrap();
            });
        }
    });
}

#[test]
fn a_callback_of_a_type_that_no_page_has_is_refused_with_what_there_is() {
    let dir = scratch("callbacks");
    let cases = [
        ("Option<i32>, user)", "|n| {}", "`Option<i32>`"),
        ("i32, user) -> (i32, i32)", "|n| (n, n)", "`(i32, i32)`"),
        ("[bool], user)", "|n| {}", "`[bool]`"),
        ("mut i32, user)", "|mut n| { n = 1 }", "`mut i32`"),
        ("i32, user) -> str", "|n| \"x\"", "`str`"),
        ("char, user)", "|n| {}", "`char`"),
    ];
    for (of, closure, wanted) in cases {
        let (_, said) = intermediate(&dir, &format!("@trusted\nforeign \"./page.js\" needs () {{ fn give(f: fn({of}, user) }}\nfn main() {{ give({closure}) }}"));
        assert!(said.contains(wanted) && said.contains("slices of numbers and pointers") && said.lines().count() < 5, "{of}\n{said}");
    }
    let (_, said) = intermediate(&dir, "@trusted\nstruct Odd\nforeign \"./page.js\" needs () { fn give(f: fn(i32, user), user) }\nfn main() { give(|n| { if n > 1 { fail Odd } }) }");
    assert!(said.contains("this callback can fail with `Odd`, which `give` cannot pass on"), "{said}");
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn what_cannot_cross_is_refused() {
    let dir = scratch("refused");
    let cases = [
        ("@trusted\nforeign \"./page.js\" needs () { fn name() -> str }\nfn main() { _ = name() }", "E0718"),
        ("@trusted\nforeign \"./page.js\" { fn fill(mut into: [u8]) -> i32 needs Io }\nfn main() needs Io { var room = [0u8; 4]\n _ = fill(mut room) }", "fills a slice after it returned"),
        ("@trusted\nforeign \"c\" needs () { fn abs(n: i32) -> i32 }\nfn main() { _ = abs(1) }", "which WebAssembly runs without"),
        ("@trusted\nforeign \"./page.js\" needs () { fn say(n: i32, ...) }\nfn main() { say(1, 2) }", "give it a slice"),
        ("@trusted\npub foreign fn a() {}\n@symbol(\"a\")\npub foreign fn b() {}\nfn main() {}", "E0722"),
        ("@trusted\nforeign \"./page.js\" needs () {\n struct Pair { x: f64, n: i32 }\n fn give(n: i32) -> Pair\n}\nfn main() { _ = give(1) }", "returns a whole `Pair`"),
    ];
    for (program, wanted) in cases {
        let (_, said) = intermediate(&dir, program);
        assert!(said.contains(wanted), "{program}\n{said}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn what_is_never_called_may_be_what_no_page_has() {
    let dir = scratch("unused");
    let (ir, said) = intermediate(&dir, "@trusted\nforeign \"./page.js\" {\n    fn told(n: i32) needs Io\n    fn many(n: i32, ...)\n}\nfn main() needs Io { told(1) }");
    assert!(ir.contains("extern.told@./page.js") && !ir.contains("extern.many"), "{said}");
    assert!(!std::fs::read_to_string(dir.join("page.js")).unwrap().contains("many"));
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_page_is_told_nothing_that_only_android_asks_for() {
    let dir = scratch("systems");
    let (_, said) = intermediate(&dir, "@trusted\npub foreign fn twice(n: i32) -> i32 { n * 2 }\n@symbol(\"other\", \"android\")\npub foreign fn of_android() -> i32 { 1 }\nfn main() {}");
    for name in ["page.d.ts", "page.js"] {
        let text = std::fs::read_to_string(dir.join(name)).unwrap_or_else(|_| panic!("{said}"));
        assert!(text.contains("twice") && !text.contains("JNI_OnLoad") && !text.contains("other"), "{text}");
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_function_that_returns_a_whole_struct_is_no_function_of_a_page() {
    let dir = scratch("whole");
    let (_, said) = intermediate(&dir, "@trusted\npub foreign struct Pair { x: f64, n: i32 }\npub foreign fn make(n: i32) -> Pair { Pair { x: 1.5, n } }\npub foreign fn twice(n: i32) -> i32 { n * 2 }\nfn main() {}");
    let types = std::fs::read_to_string(dir.join("page.d.ts")).unwrap_or_else(|_| panic!("{said}"));
    assert!(types.contains("  twice(n: number): number\n") && !types.contains("make"), "{types}");
    let loader = std::fs::read_to_string(dir.join("page.js")).unwrap();
    assert!(loader.contains("throw new TypeError(\"`make` returns a whole `Pair`") && !loader.contains("d.exports[\"make\"]"), "{loader}");
    std::fs::remove_dir_all(&dir).unwrap();
}
