mod common;
#[path = "common/states.rs"]
mod states;

use common::modes;
use dream_base::par::par_for;
use states::wait_for_new_states;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn fresh(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env("XDG_CACHE_HOME", dir.join(".of_user")).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").output().unwrap()
}

fn succeeds(dir: &Path, args: &[&str]) -> String {
    let o = dream(dir, args);
    assert!(o.status.success(), "dream {args:?}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8(o.stdout).unwrap()
}

#[test]
fn a_program_that_dream_runs_knows_which_compiler_started_it() {
    let dir = fresh("compiler");
    std::fs::write(dir.join("main.dream"), "fn main()\n    needs Out, Env\n{\n    Out.println(Env.get(\"DREAM_COMPILER\").or(\"nobody\"))\n}\n").unwrap();
    let started = succeeds(&dir, &["run", "main.dream"]);
    let (named, ours) = (Path::new(started.trim_end()), Path::new(env!("CARGO_BIN_EXE_dream")));
    assert_eq!(named.canonicalize().unwrap(), ours.canonicalize().unwrap());
}

#[test]
fn a_project_of_several_modules_is_rebuilt_exactly_when_it_changed() {
    let dir = fresh("project");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("src/main.dream", "use shapes.square.area\n\nfn main()\n    needs Out\n{\n    Out.println(\"{area(4)}\")\n}\n");
    write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * side }\n");
    let was_compiled = |args: &[&str]| {
        let o = dream(&dir, args);
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8_lossy(&o.stderr).contains("codegen")
    };
    let program_says = || String::from_utf8(Command::new(dir.join("program")).output().unwrap().stdout).unwrap();
    for mode in &modes(&["--debug", "--release"]) {
        let takes_what_run_made = *mode != "--debug";
        assert_eq!(succeeds(&dir, &["run", mode]), "16\n");
        std::thread::sleep(Duration::from_millis(40));
        let build = ["build", mode, "--time", "-o", "program"];
        assert_eq!(was_compiled(&build), !takes_what_run_made, "{mode}");
        assert_eq!(program_says(), "16\n", "{mode}");
        assert!(!was_compiled(&build), "{mode}");
        std::fs::remove_file(dir.join("program")).unwrap();
        assert_eq!(was_compiled(&build), !takes_what_run_made, "{mode}");
        assert_eq!(program_says(), "16\n", "{mode}");
        write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side + side }\n");
        std::thread::sleep(Duration::from_millis(40));
        assert!(was_compiled(&build), "{mode}");
        assert_eq!(program_says(), "8\n", "{mode}");
        assert_eq!(succeeds(&dir, &["run", mode]), "8\n");
        write("src/shapes.dream", "pub fn unrelated() {}\n");
        write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * side }\n");
        assert_eq!(succeeds(&dir, &["run", mode]), "16\n");
        succeeds(&dir, &["build", mode, "-o", "program"]);
        assert_eq!(program_says(), "16\n", "{mode}");
    }
    write("src/shapes/square.dream", "pub fn area(side: i32) -> i32 { side * missing }\n");
    let failed = dream(&dir, &["build"]);
    assert_eq!(failed.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&failed.stderr).contains("src/shapes/square.dream:1:"), "{}", String::from_utf8_lossy(&failed.stderr));
    succeeds(&dir, &["clean"]);
    assert!(!dir.join(".dream").exists());
}

#[test]
fn what_a_folded_function_says_is_known_in_its_own_file_only() {
    let dir = fresh("folded");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let heap = "@folded\npub ghost fn is_low(v: [i32], top: i32) -> bool { forall i in 0..v.len: v[i] <= top }\n\npub fn raise(mut v: Vec<i32>, top: i32)\n    needs Alloc\n    requires is_low(v, top)\n    ensures is_low(v, top)\n{\n    v.push(top)\n}\n\npub ghost fn it_is_low(v: [i32], top: i32)\n    requires is_low(v, top)\n    ensures forall i in 0..v.len: v[i] <= top\n{}\n\n@folded\npub ghost fn is_high(v: [i32], at: usize) -> bool\n    requires at < v.len\n{\n    v[at] > 0\n}\n";
    let main = |f: &str| format!("use heap.{{is_high, is_low, it_is_low, raise}}\n\nfn twice(mut v: Vec<i32>)\n    needs Alloc\n    requires is_low(v, 10)\n    ensures is_low(v, 10)\n{{\n    raise(mut v, 10)\n    raise(mut v, 10)\n}}\n\nghost fn all_are_low(v: [i32])\n    requires is_low(v, 10)\n    ensures forall i in 0..v.len: v[i] <= 10\n{{\n    it_is_low(v, 10)\n}}\n\n{f}\n\nfn main() {{}}\n");
    let opened = "ghost fn opened(v: [i32])\n    requires is_low(v, 10) && v.len > 3\n    ensures v[2] <= 10\n{}";
    let closed = "ghost fn closed(v: [i32])\n    requires forall i in 0..v.len: v[i] <= 10\n    ensures is_low(v, 10)\n{}";
    let asked = "ghost fn asked(v: [i32], i: usize)\n    requires is_high(v, i)\n    ensures i == i\n{}";
    let refused = |code: &str| {
        let o = dream(&dir, &["check", "main.dream"]);
        let told = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(!o.status.success() && told.matches("error[").count() == 1 && told.contains(code), "{told}");
        told
    };
    write("heap.dream", heap);
    write("main.dream", &main(""));
    succeeds(&dir, &["check", "main.dream"]);
    for (f, hint) in [(opened, false), (closed, true)] {
        write("heap.dream", heap);
        write("main.dream", &main(f));
        assert_eq!(refused("E0701").contains("`is_low` is `@folded`"), hint);
        write("heap.dream", &heap.replace("@folded\n", ""));
        succeeds(&dir, &["check", "main.dream"]);
        write("heap.dream", heap);
        refused("E0701");
    }
    write("main.dream", &main(asked));
    refused("E0713");
}

#[test]
fn a_table_of_marked_functions_follows_every_change_of_the_modules_it_lists() {
    let dir = fresh("marked");
    let write = |name: &str, text: &str| {
        let path = dir.join("src").join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
        std::thread::sleep(Duration::from_millis(40));
    };
    write(
        "web/route.dream",
        "pub macro route(args: Tokens, item: Item) -> Code { Code.empty() }\n\npub macro answers(input: Tokens) -> Code\n    fails MacroError\n{\n    var arms: Vec<Code> = []\n    for name in input.parts(\",\") {\n        let m = Module.named(name.raw()) else { fail MacroError { msg: \"there is no such module\", span: name.span() } }\n        for h in m.marked(\"route\") {\n            arms.push(quote { $(h.attr(\"route\").unwrap().args.code()) => $(h.path)(), })\n        }\n    }\n    quote { fn answer(path: str) -> i64 { match path { $arms _ => -1 } } }\n}\n",
    );
    let books = |body: &str| format!("use web.route\n\nfn seven() -> i64 {{ 7 }}\n\n@web.route.route(\"/books\")\npub fn all() -> i64 {{ seven() }}\n{body}");
    write("books.dream", &books(""));
    write("people.dream", "use web.route.route\n\n@route(\"/people\")\npub fn all() -> i64 { 2 }\n");
    let main = |modules: &str| format!("use books\nuse people\nuse web.route.answers\n\nanswers! {{ {modules} }}\n\nfn main() needs Out {{\n    Out.println(\"{{answer(\"/books\")}} {{answer(\"/people\")}} {{answer(\"/new\")}}\")\n}}\n");
    write("main.dream", &main("books, people"));
    assert_eq!(succeeds(&dir, &["run"]), "7 2 -1\n");
    write("books.dream", &books("").replace("{ 7 }", "{ 8 }"));
    assert_eq!(succeeds(&dir, &["run"]), "8 2 -1\n");
    write("books.dream", &books("\n@web.route.route(\"/new\")\npub fn new() -> i64 { 3 }\n"));
    assert_eq!(succeeds(&dir, &["run"]), "7 2 3\n");
    write("people.dream", "use web.route.route\n\n@route(\"/new\")\npub fn all() -> i64 { 2 }\n");
    write("main.dream", &main("people, books"));
    assert_eq!(succeeds(&dir, &["run"]), "7 -1 2\n");
    write("people.dream", "pub fn all() -> i64 { 2 }\n");
    assert_eq!(succeeds(&dir, &["run"]), "7 -1 3\n");
    write("main.dream", &main("people, bookz"));
    let failed = dream(&dir, &["check"]);
    assert!(String::from_utf8_lossy(&failed.stderr).contains("there is no such module"));
}

#[test]
fn a_variant_that_a_macro_names_is_the_one_of_its_module() {
    let dir = fresh("variants");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("src/parts.dream"),
        "use std.macros.{Code, Tokens}\n\npub trait Many { fn count(self) -> i64 }\npub enum Part { One(i64), Many(i64) }\npub fn read(part: Part) -> i64 { if part is Many(n) { n } else { 0 } }\npub macro many(input: Tokens) -> Code { quote { read(Many($(input.code()))) } }\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.dream"), "use parts.many\n\nenum Other { Many }\n\nfn main() needs Out {\n    let other = Other.Many\n    if other is Many { Out.println(\"{many! { 5 }}\") }\n}\n").unwrap();
    assert_eq!(succeeds(&dir, &["run"]), "5\n");
}

#[test]
fn a_type_that_a_macro_reads_from_a_module_keeps_the_names_of_its_module() {
    let programs = [
        [("a/other.dream", r#"pub struct Inner { pub n: i32 = 7 }
"#), ("a/kinds.dream", r#"use a.other.Inner
pub struct Outer { pub i: Inner = Inner {} }
"#), ("main.dream", r#"use a.kinds
macro names(input: Tokens) -> Code
    fails MacroError
{
    let m = Module.named("a.kinds") else { fail MacroError { msg: "no module", span: input[0].span } }
    var out = Code.empty()
    for i in m.items() { for f in i.fields { out = out + quote { fn made() -> $(f.ty) { $(f.ty) {} } } } }
    out
}
names! { x }
fn main() needs Out { Out.println("{made().n}") }
"#)],
        [("b/deep.dream", r#"pub struct Inner { pub n: i32 = 7 }
pub struct Held<T> { pub v: T }
pub struct Bad
pub const SIZE: usize = 3
"#), ("b/names.dream", r#"use b.deep.{Bad, Held, Inner, SIZE}
use b.deep

pub struct Outer { pub i: Inner = Inner {} }
pub struct Wide { pub a: Vec<Held<Inner>>, pub b: Inner?, pub c: (Inner, [Held<u8>; SIZE]), pub d: deep.Inner, pub e: Map<String, [Inner; 2]> }
pub struct Any<T> { pub t: Held<T> }
pub trait Spoken { fn spoken(self) -> Held<i32> }
pub fn twice(i: Inner, of: view Held<i32>, by: fn(i: Inner) -> i32) -> Held<i32>
    fails Bad
{
    if i.n == 0 { fail Bad }
    Held { v: i.n * 2 + of.v + by(i) }
}
impl Spoken for Inner { fn spoken(self) -> Held<i32> { Held { v: self.n } } }

pub struct T { pub odd: bool }
"#), ("main.dream", r#"use b.names
use b.names.Wide
use b.deep
use b.deep.{Bad, Held}

struct Inner { wrong: bool }

macro shapes(input: Tokens) -> Code
    fails MacroError
{
    let m = Module.named("b.names") else { fail MacroError { msg: "no module", span: input[0].span } }
    var out = Code.empty()
    for i in m.items() {
        if i.kind == Struct && i.generics.len() == 0 {
            let name = Code.ident("My{i.name}")
            out = out + quote { struct $name { $for f in i.fields { $f: $(f.ty), } } }
        }
        if i.kind == Struct && i.generics.len() == 1 {
            let name = Code.ident("My{i.name}")
            out = out + quote { struct $name<T> { $for f in i.fields { $f: $(f.ty), } } }
        }
        if i.kind == Fn {
            let name = Code.ident("my_{i.name}")
            out = out + quote {
                fn $name($for p in i.params { $p: $(p.ty), }) -> $(i.result) fails $(i.errors[0]) { $(i.path)($(i.arguments))? }
            }
        }
        if i.kind == Impl {
            out = out + quote { fn said(x: $(i.ty)) -> i32 where $(i.ty): $(i.of) { x.spoken().v } }
        }
    }
    out
}
shapes! { x }

fn main()
    needs Out, Alloc
    fails Bad
{
    let wide = MyWide { a: [Held { v: deep.Inner {} }], b: Some(deep.Inner { n: 1 }), c: (deep.Inner {}, [Held { v: 1u8 }; 3]), d: deep.Inner {}, e: Map.new() }
    let real = Wide { a: [], b: None, c: wide.c, d: wide.d, e: Map.new() }
    let any = MyAny { t: Held { v: "text" } }
    let made = my_twice(deep.Inner {}, Held { v: 1 }, |i| i.n)?
    Out.println("{wide.a[0].v.n} {wide.b.unwrap().n} {real.c.1.len()} {real.d.n} {any.t.v} {made.v} {said(deep.Inner { n: 9 })} {Inner { wrong: true }.wrong}")
}
"#)],
    ];
    for (i, (files, says)) in programs.iter().zip(["7\n", "7 1 3 7 text 22 9 true\n"]).enumerate() {
        let dir = fresh(&format!("types-of-modules-{i}"));
        for (name, text) in files {
            let path = dir.join("src").join(name);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        assert_eq!(succeeds(&dir, &["run"]), *says);
    }
}

#[test]
fn a_file_may_give_the_name_of_its_folder_to_something_else() {
    let dir = fresh("folder-names");
    std::fs::create_dir_all(dir.join("src/tools/mapper")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(dir.join("src").join(name), text).unwrap();
    write("tools/mapper/main.dream", "pub fn two() -> i32 { 2 }\n");
    write("tools.dream", "use tools.mapper.main as mapper\n\npub fn four() -> i32 { mapper.two() * 2 }\n");
    write("main.dream", "use tools\nuse tools.mapper.main as other\n\nfn main() needs Out { Out.println(\"{tools.four()} {other.two()} {tools.mapper.main.two()}\") }\n");
    assert_eq!(succeeds(&dir, &["run"]), "4 2 2\n");
    write("tools.dream", "pub use tools.mapper.main as mapper\n\npub fn four() -> i32 { mapper.two() * 2 }\n");
    let failed = dream(&dir, &["check"]);
    let said = String::from_utf8_lossy(&failed.stderr);
    assert!(said.contains("`pub use` gives others a second `mapper` beside the module `tools.mapper`"), "{said}");
}

#[test]
fn what_is_only_shown_leaves_no_program() {
    let dir = fresh("shown");
    std::fs::write(dir.join("hello.dream"), "fn main() needs Out { Out.println(\"hi\") }\n").unwrap();
    let there = || {
        let mut all: Vec<String> = std::fs::read_dir(&dir).unwrap().map(|f| f.unwrap().file_name().into_string().unwrap()).filter(|n| !n.starts_with('.')).collect();
        all.sort();
        all
    };
    let before = there();
    for kind in ["tokens", "ast", "thir", "ir", "asm", "checks"] {
        let shown = dream(&dir, &["build", &format!("--emit={kind}"), "hello.dream"]);
        let has_no_objdump = kind == "asm" && Command::new("objdump").arg("--version").output().is_err();
        assert!(shown.status.success() && !shown.stdout.is_empty() || has_no_objdump && String::from_utf8_lossy(&shown.stderr).contains("objdump"), "{kind}: {shown:?}");
        assert_eq!(there(), before, "{kind}");
    }
    succeeds(&dir, &["build", "--emit=ir", "--target=wasm32-web", "hello.dream"]);
    assert_eq!(there(), before);
    succeeds(&dir, &["build", "--emit=ir", "-o", "hello", "hello.dream"]);
    assert_eq!(there().len(), before.len() + 1);
}

#[test]
fn files_read_while_compiling_are_followed_and_lie_in_the_program_once() {
    let dir = fresh("files");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
        std::thread::sleep(Duration::from_millis(40));
    };
    let main = |body: &str| format!("const PAGE: str = file_text! {{ \"pages/a.html\" }}\nconst PAGES: [str] = Package.list(\"pages\")\n\nfn other() -> str {{ PAGE }}\n\nfn main() needs Out {{\n    Out.println(\"{{PAGE}} {{other()}} {{PAGES.len()}} {{comptime Package.has(\"pages/b.html\")}}{body}\")\n}}\n");
    let content = "a page that lies in the program once";
    write("pages/a.html", content);
    write("pages/.hidden", "");
    write("src/main.dream", &main(""));
    for mode in &modes(&["--debug", "--release"]) {
        write("pages/a.html", content);
        let _ = std::fs::remove_file(dir.join("pages/b.html"));
        std::thread::sleep(Duration::from_millis(40));
        let run = || succeeds(&dir, &["run", mode]);
        let is_current = || {
            let o = dream(&dir, &["build", mode, "--time", "-o", "program"]);
            assert!(o.status.success());
            !String::from_utf8_lossy(&o.stderr).contains("expand")
        };
        assert_eq!(run(), format!("{content} {content} 1 false\n"));
        is_current();
        assert!(is_current());
        let program = std::fs::read(dir.join("program")).unwrap();
        assert_eq!(program.windows(content.len()).filter(|w| *w == content.as_bytes()).count(), 1);
        write("pages/a.html", "new");
        assert!(!is_current());
        assert_eq!(run(), "new new 1 false\n");
        write("src/main.dream", &main("!"));
        assert_eq!(run(), "new new 1 false!\n");
        write("pages/a.html", "newer");
        assert_eq!(run(), "newer newer 1 false!\n");
        write("src/main.dream", &main(""));
        write("pages/b.html", "");
        assert!(!is_current());
        assert_eq!(run(), "newer newer 2 true\n");
        write("pages/.swp", "");
        assert!(is_current());
        std::fs::remove_file(dir.join("pages/b.html")).unwrap();
        assert!(!is_current());
        std::fs::remove_file(dir.join("pages/a.html")).unwrap();
        for command in ["run", "check"] {
            let failed = dream(&dir, &[command]);
            assert!(String::from_utf8_lossy(&failed.stderr).contains("there is no file `pages/a.html`"), "{}", String::from_utf8_lossy(&failed.stderr));
        }
    }
}

#[test]
fn a_text_that_macros_take_tokens_from_is_followed() {
    let dir = fresh("tokens");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
        std::thread::sleep(Duration::from_millis(40));
    };
    let main = |body: &str| format!("use std.macros.{{Code, MacroError, Parser, Tokens}}\nuse std.package.Package\n\nmacro page(input: Tokens) -> Code\n    fails MacroError\n{{\n    var p = Parser.new(Package.tokens(input[0].text))\n    p.expr()?\n}}\n\nfn first(n: i64) -> i64 {{ page! {{ \"a.txt\" }} }}\n\nfn second(n: i64) -> i64 {{ page! {{ \"b.txt\" }} }}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{first(1)}} {{second(2)}}{body}\")\n}}\n");
    write("a.txt", "n + 1");
    write("b.txt", "n * 5");
    write("src/main.dream", &main(""));
    let run = || succeeds(&dir, &["run"]);
    let fails = |parts: &[&str]| {
        let o = dream(&dir, &["run"]);
        let text = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(!o.status.success() && parts.iter().all(|p| text.contains(p)), "{text}");
    };
    assert_eq!(run(), "2 10\n");
    write("a.txt", "n +\n\n  2");
    assert_eq!(run(), "3 10\n");
    write("src/main.dream", &main("!"));
    assert_eq!(run(), "3 10!\n");
    write("b.txt", "n +\n  k");
    fails(&["b.txt:2:3", "there is no `k` in scope"]);
    write("src/main.dream", &main("?").replace("first(n: i64) -> i64 {", "first(n: i64) -> i64 {\n   "));
    fails(&["b.txt:2:3", "there is no `k` in scope"]);
    write("b.txt", "n / 0");
    write("a.txt", "\n  [n][n as usize]");
    fails(&["index out of bounds", "a.txt:2:3"]);
    write("src/more.dream", "pub fn more(list: [i64], at: usize) -> i64 { list[at] }\n");
    write("src/main.dream", &format!("use more.more\n\n{}", main("{more([1], 0)}")));
    fails(&["index out of bounds", "a.txt:2:3"]);
    write("a.txt", "n");
    write("b.txt", "\n\n  [n][n as usize]");
    fails(&["index out of bounds", "b.txt:3:3"]);
    write("src/main.dream", &main("?"));
    write("a.txt", "n");
    write("b.txt", "n");
    assert_eq!(run(), "1 2?\n");
    std::fs::remove_file(dir.join("b.txt")).unwrap();
    fails(&["there is no file `b.txt`"]);
}

#[test]
fn the_proofs_of_a_module_stand_in_a_file_of_their_own() {
    let dir = fresh("proof-files");
    let write = |name: &str, text: &str| std::fs::write(dir.join(name), text).unwrap();
    let says = |args: &[&str], words: &[&str]| {
        let o = dream(&dir, args);
        let text = String::from_utf8_lossy(&o.stderr);
        assert_eq!(o.status.code(), Some(1), "{text}");
        words.iter().for_each(|w| assert!(text.contains(w), "`{w}` is missing\n{text}"));
    };
    let shapes = r#"pub fn area(w: u32, h: u32) -> u64 { w as u64 * h as u64 }
fn secret(n: i64) -> i64 { if n <= 0 { 0 } else { secret(n - 1) + n } }
pub fn grown(n: i64) -> i64
    requires n >= 0 && n < 1000
    ensures result * 2 == triangle(n)
{
    var s = 0
    var i = 0
    while i < n
        invariant i <= n && i >= 0
        invariant s * 2 == triangle(i)
    {
        i += 1
        s += i
        assert s * 2 == triangle(i) by step(i)
    }
    s
}
"#;
    let proof = r#"use facts.even

ghost fn triangle(n: i64) -> i64 { n * (n + 1) }

law step {
    any i: i64
    i >= 1 implies triangle(i) == triangle(i - 1) + 2 * i
}
law area_turns {
    any w: u32, h: u32
    area(w, h) == area(h, w)
}
law hidden {
    any n: i64
    n <= 0 implies secret(n) == 0
}
law twice_is_even {
    any i: i64
    even(i + i)
}
"#;
    write("main.dream", r#"use shapes.{area, grown}
fn main()
    needs Out
{
    Out.println("{area(3, 4)} {grown(3)}")
}
"#);
    write("facts.dream", r#"pub ghost fn even(n: i64) -> bool { n % 2 == 0 }
"#);
    write("shapes.dream", shapes);
    says(&["check"], &["E0111", "`triangle`", "`step`"]);
    write("shapes.proof.dream", proof);
    assert_eq!(succeeds(&dir, &["run"]), "12 6\n");
    succeeds(&dir, &["check", "--check-proofs"]);
    succeeds(&dir, &["check", "shapes.proof.dream"]);

    write("shapes.proof.dream", &proof.replace("n * (n + 1)", "n * (n + 2)"));
    says(&["build"], &["E0704"]);
    write("shapes.proof.dream", &(proof.to_owned() + "law wrong {\n    any n: i64\n    triangle(n) == n * n\n}\n"));
    says(&["check"], &["shapes.proof.dream:", "E0704"]);
    write("shapes.proof.dream", &(proof.to_owned() + "test \"no\" { expect true }\nfn plain() {}\nghost fn area(w: u32) -> u32 { w }\n"));
    says(&["check"], &["E0711", "a test cannot", "an ordinary function cannot", "`area` is defined twice"]);
    write("shapes.proof.dream", proof);
    write("shapes.dream", &(shapes.to_owned() + "pub fn leak(n: i64) -> bool { assert even(n); true }\n"));
    says(&["check"], &["there is no `even`"]);
    write("shapes.dream", shapes);
    assert_eq!(succeeds(&dir, &["run"]), "12 6\n");
}

#[test]
fn assumptions_count_once_they_are_accepted() {
    let dir = fresh("assumptions");
    let source = |fact: &str| format!("fn known(n: u32) -> u32\n    ensures result < 7\n{{\n    let r = n\n    {fact}\n    r\n}}\n\nfn main()\n    needs Out\n{{\n    Out.println(\"{{known(3)}}\")\n}}\n");
    let write = |text: String| std::fs::write(dir.join("main.dream"), text).unwrap();
    let ledger = dir.join("dream.assume");
    let refused = |code: &str| {
        let o = dream(&dir, &["build", "main.dream", "-o", "program"]);
        let message = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(o.status.code() == Some(1) && message.contains(code), "{message}");
    };
    write(source(""));
    refused("E0701");
    write(source("assume r < 7"));
    refused("E0709");
    assert!(!ledger.exists());
    succeeds(&dir, &["build", "main.dream", "-o", "program", "--accept-assume"]);
    assert_eq!(std::fs::read_to_string(&ledger).unwrap(), "main.known: r < 7\n");
    std::thread::sleep(Duration::from_millis(40));
    for _ in 0..2 {
        assert_eq!(succeeds(&dir, &["run", "main.dream"]), "3\n");
        succeeds(&dir, &["build", "main.dream", "-o", "program"]);
    }
    std::fs::remove_file(&ledger).unwrap();
    refused("E0709");
    for changed in ["assume r < 6", "assume r < 7 && n > 0", "assume n < 7", "assume r < 7\n    assume r < 7"] {
        std::fs::write(&ledger, "main.known: r < 7\n").unwrap();
        write(source(changed));
        refused("E0709");
    }
    let same_but_for_what_was_not_said = [
        ("assume match n { x if x >= 7 => false, _ => true }", "assume match n { x if x == x => false, _ => true }"),
        ("assume match n { x @ 0..7 => x == r, _ => false }", "assume match n { 0..7 => x == r, _ => false }"),
        ("assume match [n, 1, 2] { [_, ..x] => x.len == 2 && r < 7 }", "assume match [n, 1, 2] { [_, ..] => x == 2 && r < 7 }"),
    ];
    for (accepted, changed) in same_but_for_what_was_not_said {
        let source = |fact: &str| source(&format!("let x = n\n    {fact}"));
        write(source(accepted));
        succeeds(&dir, &["build", "main.dream", "-o", "program", "--accept-assume"]);
        succeeds(&dir, &["build", "main.dream", "-o", "program"]);
        write(source(changed));
        refused("E0709");
    }
    std::fs::write(&ledger, "main.known 1\n").unwrap();
    write(source("assume r < 7"));
    refused("E0709");
    succeeds(&dir, &["build", "main.dream", "-o", "program", "--accept-assume"]);
    assert_eq!(std::fs::read_to_string(&ledger).unwrap(), "main.known: r < 7\n");
    write(source("if r >= 7 { return 0 }"));
    succeeds(&dir, &["build", "main.dream", "-o", "program", "--check-proofs"]);
    assert!(!ledger.exists());
}

#[test]
fn a_release_build_proves_only_what_changed() {
    let dir = fresh("proofs");
    let unchanged: String = (0..60).map(|k| format!("fn sum_{k}(xs: [u32]) -> u32 {{\n    var s = {k}u32\n    for i in 0..xs.len {{ s = s ^ xs[i] }}\n    s\n}}\n")).collect();
    let used: Vec<String> = (0..60).map(|k| format!("sum_{k}(xs)")).collect();
    let checks = |bound: u32| {
        std::fs::write(dir.join("main.dream"), format!("{unchanged}fn all(xs: [u32]) -> u32 {{ {} }}\nfn main()\n    needs Out\n{{\n    let xs = [1, 2, {bound}]\n    for i in 0..xs.len {{ Out.println(\"{{xs[i]}} {{all(xs)}}\") }}\n}}\n", used.join(" ^ "))).unwrap();
        let o = dream(&dir, &["build", "main.dream", "--release", "--target=x86_64-linux", "--time", "-o", "program"]);
        let report = String::from_utf8_lossy(&o.stderr).into_owned();
        assert!(o.status.success(), "{report}");
        let line = report.lines().find(|l| l.contains("prove")).unwrap();
        let count = line.split("checks").next().unwrap().split_whitespace().last().unwrap();
        count.parse::<u32>().unwrap_or_else(|_| panic!("{line}"))
    };
    let first = checks(3);
    wait_for_new_states(&dir);
    let second = checks(4);
    assert!(first > 50 && (1..10).contains(&second), "{first} then {second}");
}

#[test]
fn cached_programs_are_byte_identical_to_clean_ones() {
    let root = fresh("cached-programs");
    let mut programs = vec![];
    for directory in ["tests/run", "examples"] {
        let entries = std::fs::read_dir(repository().join(directory)).unwrap().flatten().map(|e| e.path());
        programs.extend(entries.filter(|p| p.extension().is_some_and(|e| e == "dream") && p.with_extension("expect").exists()));
    }
    programs.sort();
    assert!(programs.len() > 20);
    par_for(programs.len(), 1, |i| {
        let name = programs[i].file_stem().unwrap().to_str().unwrap();
        let dir = root.join(format!("{name}-{i}"));
        std::fs::create_dir_all(&dir).unwrap();
        let text = std::fs::read_to_string(&programs[i]).unwrap();
        for beside in programs.iter().filter(|p| p.parent() == programs[i].parent()) {
            let module = beside.file_stem().unwrap().to_str().unwrap();
            if text.lines().any(|l| l.strip_prefix("use ").and_then(|l| l.strip_prefix(module)).is_some_and(|l| l.starts_with('.'))) {
                std::fs::copy(beside, dir.join(format!("{module}.dream"))).unwrap();
            }
        }
        let build = |cache: &str, output: &str| {
            let _ = std::fs::remove_file(dir.join(output));
            succeeds(&dir, &["build", "--release", "--target=x86_64-linux", "main.dream", cache, "-o", output]);
            std::fs::read(dir.join(output)).unwrap()
        };
        let (head, rest) = text.split_at(if text.starts_with("@trusted\n") { "@trusted\n".len() } else { 0 });
        let added = format!("{head}\nfn added_before(x: i64) -> i64 {{ x * 3 + 1 }}\n\n{rest}");
        let build_text = |version: &str, cache: &str, output: &str| {
            std::fs::write(dir.join("main.dream"), version).unwrap();
            build(cache, output)
        };
        let clean = [&text, &added].map(|version| build_text(version, "--no-cache", "clean"));
        for (version, expected) in [(&text, &clean[0]), (&text, &clean[0]), (&added, &clean[1]), (&text, &clean[0])] {
            assert!(build_text(version, "--cache=store", "cached") == *expected, "{name}");
        }
    });
}

#[test]
fn expand_shows_what_was_made_on_a_line() {
    let dir = fresh("expand");
    let text = "macro one(input: Tokens) -> Code { quote { 1 + $input } }\nmacro two(input: Tokens) -> Code { quote { one! { $input } * 2 } }\n@derive(Eq)\nstruct P {\n    x: u32\n}\nfn main() {\n    let a = one! { 2 }\n    let b = two! { 3 }\n}\nfn plain() {}\n";
    std::fs::write(dir.join("main.dream"), text).unwrap();
    let names = |line: u32| -> Vec<String> {
        let shown = succeeds(&dir, &["expand", &format!("main.dream:{line}")]);
        shown.lines().filter_map(|l| l.strip_prefix("main.dream:")).map(str::to_owned).collect()
    };
    assert_eq!(names(8), ["8: one"]);
    assert_eq!(names(9), ["9: two", "9: one"]);
    assert_eq!(names(7), ["8: one", "9: two", "9: one"]);
    assert_eq!(names(3), ["3: @derive(Eq)"]);
    assert_eq!(names(5), ["3: @derive(Eq)"]);
    let nothing = dream(&dir, &["expand", "main.dream:11"]);
    assert!(nothing.status.success() && nothing.stdout.is_empty());
    assert_eq!(String::from_utf8(nothing.stderr).unwrap(), "nothing is expanded on line 11 of main.dream\n");
}

#[test]
#[cfg_attr(not(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd"))), ignore = "only x86-64 code can be validated")]
fn generated_code_is_validated_on_request() {
    let dir = fresh("validated");
    let program = repository().join("examples/crc_table.dream");
    std::fs::copy(&program, dir.join("main.dream")).unwrap();
    let expected = std::fs::read_to_string(program.with_extension("expect")).unwrap();
    for (options, backend) in [(&[][..], "fast"), (&["-O"][..], "optimizing")] {
        let out = dream(&dir, &[&["run"], options, &["--validate", "main.dream"]].concat());
        let (printed, report) = (String::from_utf8(out.stdout).unwrap(), String::from_utf8(out.stderr).unwrap());
        assert!(out.status.success(), "{report}");
        assert!(expected.contains(printed.trim_end()), "{printed}");
        let counts: Vec<&str> = report.lines().find(|l| l.starts_with(backend)).unwrap_or_else(|| panic!("no counts for {backend}: {report}")).split_whitespace().collect();
        assert!(counts[1].parse::<u32>().unwrap() > 0 && counts[4] == "0", "{report}");
    }
    std::fs::copy(repository().join("tests/emit/assembly.dream"), dir.join("main.dream")).unwrap();
    for options in [&[][..], &["-O"][..]] {
        let out = dream(&dir, &[&["build"], options, &["--validate", "main.dream"]].concat());
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    }
}

#[test]
fn tests_are_built_without_running_for_every_machine() {
    let dir = fresh("tests-built");
    std::fs::write(dir.join("main.dream"), "test \"holds\" { expect 1 + 1 == 2 }\ntest \"does not\" { expect 1 + 1 == 3 }\nfn main() {}\n").unwrap();
    for (target, machine) in [("x86_64-linux", 62), ("x86_64-freebsd", 62), ("aarch64-linux", 183), ("aarch64-freebsd", 183), ("riscv64-linux", 243)] {
        let built = dream(&dir, &["test", "main.dream", "--no-run", "--debug", &format!("--target={target}"), "-o", target]);
        assert!(built.status.success() && built.stdout.is_empty(), "{target}: {}", String::from_utf8_lossy(&built.stderr));
        assert_eq!(std::fs::read(dir.join(target)).unwrap()[18], machine);
    }
    let foreign = if cfg!(target_os = "macos") { "--target=x86_64-linux" } else { "--target=aarch64-macos" };
    assert!(!dream(&dir, &["test", "main.dream", "--debug", foreign, "--no-run", "--run"]).status.success());
    if cfg!(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd"))) {
        let run = Command::new(dir.join(if cfg!(target_os = "linux") { "x86_64-linux" } else { "x86_64-freebsd" })).output().unwrap();
        assert!(!run.status.success() && String::from_utf8_lossy(&[run.stdout, run.stderr].concat()).contains("1 passed, 1 failed"));
        assert!(!dream(&dir, &["test", "main.dream", "--target=aarch64-linux"]).status.success());
    }
    assert!(!dream(&dir, &["run", "--no-run", "main.dream"]).status.success());
}

#[test]
fn a_test_that_fails_and_then_panics_shows_both() {
    let dir = fresh("tests-both");
    std::fs::write(dir.join("main.dream"), "fn twice(f: fn()) { f(); f() }\ntest \"both\" {\n    let n = 3\n    twice(|| { expect n == 4 })\n    panic(\"the end\")\n}\nfn main() {}\n").unwrap();
    for mode in modes(&["--debug", "--release"]) {
        let run = dream(&dir, &["test", "main.dream", &mode]);
        let shown = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && shown.matches("expected n == 4").count() == 2 && shown.contains("the end") && shown.contains("0 passed, 1 failed"), "{mode}: {shown}");
    }
}

#[test]
fn a_test_that_calls_itself_without_end_says_so() {
    let dir = fresh("tests-deep");
    std::fs::write(dir.join("main.dream"), "fn deep(n: u64) -> u64 { if n == 0 { 0 } else { deep(n - 1) *% 3 +% deep(n / 2) } }\ntest \"deep\" { expect deep(1 << 40) == 7 }\nfn main() {}\n").unwrap();
    for mode in modes(&["--debug", "--release"]) {
        let run = dream(&dir, &["test", "main.dream", &mode]);
        let shown = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && shown.contains("panic: stack overflow") && shown.contains("0 passed, 1 failed"), "{mode}: {shown}");
    }
}

#[test]
fn a_file_of_a_program_is_looked_at_as_a_part_of_it() {
    let dir = fresh("part");
    let write = |name: &str, text: &str| {
        let path = dir.join(name);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    };
    write("src/main.dream", "use shapes.square.Square\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Square { side: 4 }.area()}\")\n}\n");
    write("src/shapes/square.dream", "pub struct Square { pub side: i64 }\n");
    write("src/shapes/area.dream", "use shapes.square.Square\n\nimpl Square {\n    pub fn area(self) -> i64 { self.side * self.side }\n}\n\ntest \"area\" { assert Square { side: 3 }.area() == 9 }\n");
    let tested = dream(&dir, &["test", "src/shapes/area.dream"]);
    assert!(tested.status.success() && String::from_utf8_lossy(&tested.stderr).contains("1 passed, 0 failed"), "{}", String::from_utf8_lossy(&tested.stderr));
    succeeds(&dir, &["check", "src/shapes/area.dream"]);
    succeeds(&dir.join("src/shapes"), &["check", "area.dream"]);
    succeeds(&dir.join("src/shapes"), &["check", "../shapes/area.dream"]);
    write("src/shapes/alone.dream", "use helper.two\n\nfn main()\n    needs Out\n{\n    Out.println(\"{two()}\")\n}\n");
    write("src/shapes/helper.dream", "pub fn two() -> i64 { 2 }\n");
    assert_eq!(succeeds(&dir, &["run", "src/shapes/alone.dream"]), "2\n");

    let missing = dream(&dir, &["check"]);
    let shown = String::from_utf8_lossy(&missing.stderr);
    assert!(!missing.status.success() && shown.contains("E0112") && shown.contains("add `use shapes.area`"), "{shown}");
    let fixed = dream(&dir, &["fix"]);
    assert!(fixed.status.success(), "{}", String::from_utf8_lossy(&fixed.stderr));
    assert_eq!(succeeds(&dir, &["run"]), "16\n");
}

#[test]
fn an_assert_that_is_checked_when_it_runs_is_listed() {
    let dir = fresh("asserts");
    std::fs::write(dir.join("main.dream"), "fn main(args: [str]) {\n    let n = args.len\n    assert n < 5\n    assert n < 9\n    assert n < 5 || n > 2\n}\n").unwrap();
    let told = succeeds(&dir, &["check", "-O", "--emit=checks", "main.dream"]);
    assert!(told.contains("main.dream:3:12 assert: n < 5\n") && told.contains("asserts        3 checks      2 proven      1 left"), "{told}");
    let told = succeeds(&dir, &["build", "-O", "--emit=checks", "main.dream", "-o", "main"]);
    assert!(told.contains("main.dream:3:12 assert: n < 5\n") && !told.contains("main.dream:4:"), "{told}");
}

fn fails(dir: &Path, args: &[&str], status: i32, says: &str) {
    let o = dream(dir, args);
    let told = String::from_utf8_lossy(&o.stderr);
    assert!(o.status.code() == Some(status) && told.contains(says), "dream {args:?} ended with {:?}: {told}", o.status);
}

const HELLO: &str = "fn main()\n    needs Out\n{\n    Out.println(\"hello\")\n}\n";

#[test]
fn clean_deletes_only_what_the_compiler_made() {
    let dir = fresh("cleaned");
    std::fs::write(dir.join("main.dream"), HELLO).unwrap();
    std::fs::create_dir_all(dir.join("mine/test")).unwrap();
    std::fs::write(dir.join("mine/test/notes"), "precious").unwrap();
    fails(&dir, &["clean", "--cache", "mine"], 1, "nothing is deleted");
    std::fs::write(dir.join("mine/keep"), "precious").unwrap();
    succeeds(&dir, &["run", "--cache", "mine", "main.dream"]);
    fails(&dir, &["clean", "--cache", "mine"], 1, "`keep` in it");
    assert!(dir.join("mine/keep").is_file() && dir.join("mine/test/notes").is_file());
    succeeds(&dir, &["run", "--cache", "store", "main.dream"]);
    succeeds(&dir, &["clean", "--cache", "store"]);
    assert!(!dir.join("store").exists());
    fails(&dir, &["clean", "nowhere"], 1, "nowhere is no folder");
    fails(&dir, &["clean", "mine", "store"], 2, "takes one directory");
}

#[test]
fn a_program_never_takes_the_place_of_a_source_or_of_a_file_of_the_user() {
    let dir = fresh("kept_sources");
    let holds = |name: &str, text: &str| assert_eq!(std::fs::read_to_string(dir.join(name)).unwrap(), text, "{name}");
    for name in ["main.dream", "other.dream", "plain", "tool.dream"] {
        std::fs::write(dir.join(name), HELLO).unwrap();
    }
    std::fs::write(dir.join("tool"), "#!/bin/sh\n").unwrap();
    fails(&dir, &["build", "main.dream", "-o", "main.dream"], 1, "is a source");
    fails(&dir, &["build", "main.dream", "-o", "other.dream"], 1, "is a source");
    if cfg!(windows) {
        succeeds(&dir, &["build", "plain"]);
        std::fs::write(dir.join("tool.exe"), "#!/bin/sh\n").unwrap();
    } else {
        fails(&dir, &["build", "plain"], 1, "is a source");
    }
    fails(&dir, &["build", "tool.dream"], 1, "is no program");
    ["main.dream", "other.dream", "plain", "tool.dream"].iter().for_each(|name| holds(name, HELLO));
    holds("tool", "#!/bin/sh\n");
    let _ = std::fs::remove_file(dir.join("tool.exe"));
    std::fs::remove_file(dir.join("tool")).unwrap();
    succeeds(&dir, &["build", "tool.dream"]);
    std::fs::write(dir.join("tool.dream"), HELLO.replace("hello", "again")).unwrap();
    succeeds(&dir, &["build", "tool.dream"]);
    assert_eq!(Command::new(dir.join("tool")).output().unwrap().stdout, b"again\n");
}

#[test]
fn a_command_line_that_names_too_little_or_too_much_ends_with_2() {
    let dir = fresh("named");
    std::fs::write(dir.join("main.dream"), HELLO).unwrap();
    for args in [&["new"][..], &["new", ""], &["new", "a", "b"], &["add"], &["add", "html", "http"], &["remove"], &["reduce"], &["highlight", "main.dream", "main.dream"], &["update", "--commit=v1"]] {
        fails(&dir, args, 2, "`dream help` shows how to use it");
    }
    assert!(!dir.join("dream.toml").exists() && !dir.join("src").exists());
    fails(&dir, &["trust", "nowhere.dream"], 1, "no module `nowhere.dream`");
    if Path::new("/dev/full").exists() {
        for args in [&["help"][..], &["--version"], &["guide"], &["explain", "E0001"]] {
            let full = std::fs::OpenOptions::new().write(true).open("/dev/full").unwrap();
            let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).stdout(full).output().unwrap();
            assert!(o.status.code() == Some(1) && String::from_utf8_lossy(&o.stderr).contains("cannot be written"), "{args:?}: {o:?}");
        }
    }
}

#[test]
fn a_compiler_between_two_releases_says_its_commit_and_a_release_only_its_number() {
    let said = succeeds(&fresh("version"), &["--version"]);
    let rest = said.strip_prefix(concat!("dream ", env!("CARGO_PKG_VERSION"))).unwrap_or_else(|| panic!("{said}")).trim_end();
    let commit = rest.strip_prefix(" (").and_then(|r| r.strip_suffix(')'));
    let is_between = env!("CARGO_PKG_VERSION").contains('-');
    assert!(rest.is_empty() || is_between && commit.is_some_and(|c| c.len() >= 8 && c.bytes().all(|b| b.is_ascii_hexdigit())), "{said}");
}

#[test]
fn what_new_writes_is_formatted() {
    let dir = fresh("new_is_formatted");
    succeeds(&dir, &["new", "hello"]);
    succeeds(&dir, &["new", "--package", "numbers"]);
    assert_eq!(succeeds(&dir, &["fmt", "--check", "hello", "numbers"]), "");
    assert_eq!(succeeds(&dir.join("hello"), &["run"]), "Hello, world!\n");
}

#[cfg(unix)]
#[test]
fn reduce_works_beside_folders_that_nobody_may_read_and_in_the_folder_for_passing_files() {
    use std::os::unix::fs::PermissionsExt;
    let dir = fresh("reduced");
    let text = "fn main() {\n    let x = missing\n}\n\nfn other() {}\n";
    std::fs::write(dir.join("bad.dream"), text).unwrap();
    std::fs::create_dir(dir.join("locked")).unwrap();
    std::fs::set_permissions(dir.join("locked"), std::fs::Permissions::from_mode(0)).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["reduce", "bad.dream", "--", "dream", "check", "bad.dream"]).current_dir(&dir).env("TMPDIR", &dir).output().unwrap();
    std::fs::set_permissions(dir.join("locked"), std::fs::Permissions::from_mode(0o755)).unwrap();
    assert!(o.status.success() && !String::from_utf8_lossy(&o.stdout).contains("other"), "{o:?}");
    fails(&dir, &["reduce", "bad.dream", "-o", "bad.dream", "--", "dream", "check", "bad.dream"], 1, "it stays as it is");
    for _ in 0..2 {
        succeeds(&dir, &["reduce", "bad.dream", "-o", "small.dream", "--", "dream", "check", "bad.dream"]);
    }
    assert_eq!(std::fs::read_to_string(dir.join("bad.dream")).unwrap(), text);
}

#[test]
fn what_another_machine_cannot_have_is_said_as_it_is() {
    let dir = fresh("another-machine");
    std::fs::write(dir.join("main.dream"), "test \"holds\" { expect 1 + 1 == 2 }\nfn main() {}\n").unwrap();
    let other = if cfg!(target_arch = "aarch64") { "x86_64-linux" } else { "aarch64-linux" };
    let cases = [
        (vec!["build", "-O", "--cpu=native", "--target=wasm32-web"], "`native` is the CPU of this machine, and a program for wasm32-web runs on another one; choose from wasm"),
        (vec!["test", "--no-run", "--target=x86_64-none"], "tests need a system"),
        (vec!["build", "-O", "--validate", "--target=x86_64-windows"], "`--validate` does not know the machine code of x86_64-windows yet"),
        (vec!["run", "--trace=main", "--target=wasm32-wasi"], "`--trace` watches programs for this machine"),
    ];
    for (args, wanted) in cases {
        let out = dream(&dir, &[&args[..], &["main.dream"]].concat());
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && said.contains(wanted), "{args:?}: {said}");
    }
    let shown = dream(&dir, &["build", "--emit=asm", &format!("--target={other}"), "main.dream"]);
    let (text, said) = (String::from_utf8_lossy(&shown.stdout), String::from_utf8_lossy(&shown.stderr));
    assert!(shown.status.success() == text.contains(">:\n") && (shown.status.success() || said.contains("objdump")), "{text}{said}");
}
