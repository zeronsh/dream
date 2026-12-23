use std::path::{Path, PathBuf};
use std::process::Command;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dream-web-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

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
    assert!(loader.starts_with("import * as page0 from \"./page.js\"\n") && loader.contains("new URL(\"./page.wasm\", import.meta.url)"));
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn what_cannot_cross_is_refused() {
    let dir = scratch("refused");
    let cases = [
        ("@trusted\nforeign \"./page.js\" needs () { fn name() -> str }\nfn main() { _ = name() }", "E0718"),
        ("@trusted\nforeign \"./page.js\" { fn fill(mut into: [u8]) -> i32 needs Io }\nfn main() needs Io { var room = [0u8; 4]\n _ = fill(mut room) }", "fills a slice after it returned"),
        ("@trusted\npub foreign fn a() {}\n@symbol(\"a\")\npub foreign fn b() {}\nfn main() {}", "E0722"),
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
