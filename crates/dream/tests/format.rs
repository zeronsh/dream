#[path = "common/patient.rs"]
mod patient;

use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn dream(directory: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_DIAGNOSTICS", "text").current_dir(directory).args(args).output().unwrap()
}

#[test]
fn fmt_rewrites_only_what_is_not_formatted() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("format");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src/deep")).unwrap();
    std::fs::create_dir_all(root.join(".hidden")).unwrap();
    let write = |name: &str, text: &str| std::fs::write(root.join(name), text).unwrap();
    let read = |name: &str| std::fs::read_to_string(root.join(name)).unwrap();
    write("src/main.dream", "fn main() {}\n");
    write("src/deep/a.dream", "fn  a( ){ }");
    write("src/broken.dream", "fn  a( ){ }\nfn  b( {");
    write("src/notes.txt", "fn  a( ){ }");
    write(".hidden/b.dream", "fn  a( ){ }");

    let check = dream(&root, &["fmt", "--check"]);
    assert!(!check.status.success());
    assert_eq!(String::from_utf8_lossy(&check.stdout), "./src/broken.dream\n./src/deep/a.dream\n");
    assert!(String::from_utf8_lossy(&check.stderr).contains("src/broken.dream"));
    assert_eq!(read("src/deep/a.dream"), "fn  a( ){ }");

    assert!(!dream(&root, &["fmt"]).status.success());
    assert_eq!(read("src/deep/a.dream"), "fn a() {}\n");
    assert_eq!(read("src/main.dream"), "fn main() {}\n");
    assert_eq!(read("src/broken.dream"), "fn a() {}\nfn  b( {");
    assert_eq!(read("src/notes.txt"), "fn  a( ){ }");
    assert_eq!(read(".hidden/b.dream"), "fn  a( ){ }");
    assert_eq!(std::fs::read_dir(root.join("src/deep")).unwrap().count(), 1);

    std::fs::remove_file(root.join("src/broken.dream")).unwrap();
    assert!(dream(&root, &["fmt", "--check", "src"]).status.success());
}

fn piped(args: &[&str], text: &str) -> (bool, String, String) {
    let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_DIAGNOSTICS", "text").arg("fmt").args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    let o = patient::output(child);
    (o.status.success(), String::from_utf8(o.stdout).unwrap(), String::from_utf8(o.stderr).unwrap())
}

#[test]
fn fmt_reads_standard_input() {
    assert_eq!(piped(&["-"], "fn  a( ){ }"), (true, "fn a() {}\n".into(), String::new()));
    assert_eq!(piped(&["-", "--range=2:2"], "fn  a( ){ }\nfn  b( ){ }\nfn  c( ){ }\n"), (true, "fn  a( ){ }\nfn b() {}\nfn  c( ){ }\n".into(), String::new()));
    assert_eq!(piped(&["-", "--check"], "fn  a( ){ }").0, false);
    let (accepted, text, errors) = piped(&["-"], "fn  a( ){ }\nfn  b( ){ let }\n");
    assert_eq!((accepted, text.as_str()), (false, "fn a() {}\nfn  b( ){ let }\n"));
    assert!(errors.contains("--> <stdin>:2:"), "{errors}");
}

const LAYS_OUT: &str = "@format\npub macro page(input: Tokens) -> Code {\n    input\n}\n";
const CALLS: &str = "fn main() {\n    page! {\n        f(  1 )\n    }\n}\n";
const LAID_OUT: &str = "fn main() {\n    page! {\n        f(1)\n    }\n}\n";

#[test]
fn fmt_finds_the_macro_whose_body_it_lays_out() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("format-macros");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        std::fs::create_dir_all(root.join(name).parent().unwrap()).unwrap();
        std::fs::write(root.join(name), text).unwrap();
    };
    let read = |name: &str| std::fs::read_to_string(root.join(name)).unwrap();
    write("app/pages.dream", LAYS_OUT);
    write("app/plain.dream", &LAYS_OUT.replace("@format\n", ""));
    write("app/again.dream", "pub use pages.page as shown\n");
    write("app/main.dream", &format!("use pages.page\n\n{CALLS}"));
    write("app/deep/other.dream", &format!("use again.{{shown as page}}\n\n{CALLS}"));
    write("app/unmarked.dream", &format!("use plain.page\n\n{CALLS}"));
    write("app/nowhere.dream", &format!("use missing.page\n\n{CALLS}"));
    write("app/whole.dream", "use pages\n\npages.page! {\n  f(  1 )\n}\n");
    write("marks/dream.toml", "[package]\nname = \"marks\"\nversion = \"0.1.0\"\n");
    write("marks/src/marks.dream", "pub use marks.inside.page\n");
    write("marks/src/marks/inside.dream", LAYS_OUT);
    write("user/dream.toml", "[package]\nname = \"user\"\nversion = \"0.1.0\"\n\n[dependencies]\nmarks = { path = \"../marks\" }\n");
    write("user/src/user.dream", &format!("use marks.page\n\n{CALLS}"));

    let checked = dream(&root, &["fmt", "--check", "app", "user"]);
    let listed = String::from_utf8(checked.stdout).unwrap();
    assert_eq!(listed, "app/deep/other.dream\napp/main.dream\napp/whole.dream\nuser/src/user.dream\n");
    let done = dream(&root, &["fmt", "app", "user"]);
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    assert_eq!(read("app/main.dream"), format!("use pages.page\n\n{LAID_OUT}"));
    assert_eq!(read("app/deep/other.dream"), format!("use again.{{shown as page}}\n\n{LAID_OUT}"));
    assert_eq!(read("app/whole.dream"), "use pages\n\npages.page! {\n    f(1)\n}\n");
    assert_eq!(read("user/src/user.dream"), format!("use marks.page\n\n{LAID_OUT}"));
    assert!(read("app/unmarked.dream").contains("f(  1 )") && read("app/nowhere.dream").contains("f(  1 )"));
    assert!(dream(&root, &["fmt", "--check"]).status.success());

    let text = format!("use pages.page\n\n{CALLS}");
    for (args, wanted) in [(&["fmt", "-"][..], LAID_OUT), (&["fmt", "-", "--range=5:5"], LAID_OUT), (&["fmt", "-", "--range=1:1"], CALLS)] {
        let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).current_dir(root.join("app")).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
        let out = patient::output(child);
        assert_eq!(String::from_utf8(out.stdout).unwrap(), format!("use pages.page\n\n{wanted}"), "{args:?}");
    }
}

fn given(directory: &Path, args: &[&str], text: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_dream")).env("DREAM_DIAGNOSTICS", "text").current_dir(directory).args(args).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
    child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    patient::output(child)
}

const LINES: &str = "use std.macros.Tokens\nuse HOME.words.apart\n\n@format(lines)\npub macro page(input: Tokens) -> Code {\n    quote { $input }\n}\n\ncomptime fn lines(input: Tokens, width: usize) -> String { apart(input) }\n";
const WORDS: &str = "use std.macros.Tokens\n\npub comptime fn apart(input: Tokens) -> String {\n    var out = String.new()\n    for i in 0..input.len() {\n        if i > 0 { out.push_str(\"\\n\") }\n        for c in input.comments(i) { out.push_str(\"{c.text}\\n\") }\n        out.push_str(input[i].raw)\n    }\n    out\n}\n";

#[test]
fn fmt_asks_the_function_that_a_macro_names() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("format-functions");
    let _ = std::fs::remove_dir_all(&root);
    let write = |name: &str, text: &str| {
        std::fs::create_dir_all(root.join(name).parent().unwrap()).unwrap();
        std::fs::write(root.join(name), text).unwrap();
    };
    let read = |name: &str| std::fs::read_to_string(root.join(name)).unwrap();
    const BEFORE: &str = "fn f() {\n    page! {a  b // 1\n    c }\n}\n\nfn g() {\n    page! { d\n e }\n}\n";
    const AFTER: &str = "fn f() {\n    page! {\n        a\n        b\n        // 1\n        c\n    }\n}\n\nfn g() {\n    page! {\n        d\n        e\n    }\n}\n";
    write("marks/dream.toml", "[package]\nname = \"marks\"\nversion = \"0.1.0\"\n");
    write("marks/src/marks.dream", "pub use marks.inside.page\n");
    write("marks/src/marks/inside.dream", &LINES.replace("HOME", "marks"));
    write("marks/src/marks/words.dream", WORDS);
    write("user/dream.toml", "[package]\nname = \"user\"\nversion = \"0.1.0\"\n\n[dependencies]\nmarks = { path = \"../marks\" }\n");
    write("user/src/user.dream", &format!("use marks.page\n\n{BEFORE}"));
    write("user/src/user/other.dream", "use marks\n\nmarks.page! {a  b // 1\nc }\n");
    let own = LINES.replace("use HOME.words.apart\n", "") + "\n" + &WORDS.replace("use std.macros.Tokens\n\n", "") + "\n";
    write("alone/all.dream", &format!("{own}{BEFORE}"));

    let checked = dream(&root, &["fmt", "--check", "user", "alone"]);
    assert_eq!(String::from_utf8_lossy(&checked.stdout), "alone/all.dream\nuser/src/user/other.dream\nuser/src/user.dream\n", "{}", String::from_utf8_lossy(&checked.stderr));
    assert!(!checked.status.success());
    let done = dream(&root, &["fmt", "user", "alone"]);
    assert!(done.status.success() && done.stderr.is_empty(), "{}", String::from_utf8_lossy(&done.stderr));
    assert_eq!(read("user/src/user.dream"), format!("use marks.page\n\n{AFTER}"));
    assert_eq!(read("user/src/user/other.dream"), "use marks\n\nmarks.page! {\n    a\n    b\n    // 1\n    c\n}\n");
    assert_eq!(read("alone/all.dream"), format!("{own}{AFTER}"));
    assert!(dream(&root, &["fmt", "--check"]).status.success());

    let half = AFTER.split_inclusive("}\n").take(2).collect::<String>() + &BEFORE[BEFORE.find("\nfn g").unwrap()..];
    let wanted = [(&["fmt", "-"][..], AFTER), (&["fmt", "-", "--range=4:4"], &half), (&["fmt", "-", "--range=1:1"], BEFORE)];
    for (args, wanted) in wanted {
        let out = given(&root.join("user/src"), args, &format!("use marks.page\n\n{BEFORE}"));
        assert_eq!(String::from_utf8(out.stdout).unwrap(), format!("use marks.page\n\n{wanted}"), "{args:?}");
        assert!(out.status.success());
    }
    write("marks/a.txt", "\n\n    words");
    let reads = "{ if Package.tokens(\"a.txt\").rest().raw() == \"words\" { input[0].raw.to_string() } else { panic(\"another text\") } }";
    write("marks/src/marks/inside.dream", &LINES.replace("HOME", "marks").replace("{ apart(input) }", reads));
    let out = given(&root.join("user/src"), &["fmt", "-"], "use marks.page\n\npage! {\nabcdefghijk\n}\n");
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    assert_eq!(String::from_utf8(out.stdout).unwrap(), "use marks.page\n\npage! {\n    abcdefghijk\n}\n");
    let out = given(&root, &["fmt", "-"], &format!("{own}{BEFORE}"));
    assert_eq!(String::from_utf8(out.stdout).unwrap(), format!("{own}{AFTER}"));
}

#[test]
fn a_call_stays_when_the_function_of_its_macro_goes_wrong() {
    let root = Path::new(env!("CARGO_TARGET_TMPDIR")).join("format-wrong");
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();
    const CALL: &str = "fn main() {\n    let a = 1\n    page! { a - b /* 1 */ c\n        /* 2 */ d }\n}\n";
    let wrong = [
        ("panic(\"not today\")", "`lines` stopped: the macro panicked: not today"),
        ("loop {}", "`lines` takes too many steps"),
        ("lines(input, width + 1)", "`lines` stopped: "),
        ("\"\\\"\".to_string()", "its text cannot be read"),
        ("Package.text(\"other.txt\").to_string()", "there is no package to read files from"),
        ("fail MacroError { msg: \"no\", span: input.span() }", "no"),
        ("input[1..].raw().to_string()", "it has other tokens, or the same in another order"),
        ("input.raw().replace(\"/* 1 */\", \"\")", "a comment is lost, changed or moved"),
        ("input.raw().replace(\"1\", \"3\").replace(\"2\", \"1\").replace(\"3\", \"2\")", "a comment is lost, changed or moved"),
        ("input.raw().replace(\"a - b\", \"a -b\")", "`-` and `b` stood apart, and touch now"),
        ("\"{input.raw()}\\n{\"\\n\".repeat(input.breaks(input.len()))}\".replace(\"c\\n\", \"c\\n \")", "it lays out what it has laid out differently"),
    ];
    for (i, (body, _)) in wrong.iter().enumerate() {
        std::fs::write(root.join(format!("wrong{i}.dream")), format!("@format(lines)\nmacro page(input: Tokens) -> Code {{\n    quote {{ $input }}\n}}\n\ncomptime fn lines(input: Tokens, width: usize) -> String\n    fails MacroError\n{{\n    {body}\n}}\n\n{}", CALL.replace("let a = 1", "let a=1"))).unwrap();
    }
    std::fs::write(root.join("lost.dream"), format!("@format(lines)\nmacro page(input: Tokens) -> Code {{\n    quote {{ $input }}\n}}\n\n{CALL}")).unwrap();
    let done = dream(&root, &["fmt"]);
    let said = String::from_utf8(done.stderr).unwrap();
    assert!(done.status.success(), "{said}");
    for (i, (_, why)) in wrong.iter().enumerate() {
        let text = std::fs::read_to_string(root.join(format!("wrong{i}.dream"))).unwrap();
        assert!(text.ends_with(CALL), "{why}\n{text}");
        assert!(said.contains(&format!("note: ./wrong{i}.dream:14: what stands in `page!` was not laid out: {why}")), "{why}\n{said}");
    }
    assert!(said.contains("./lost.dream:8: what stands in `page!` was not laid out: there is no function `lines` in `lost`"), "{said}");
    assert_eq!(said.lines().count(), wrong.len() + 1, "{said}");
}
