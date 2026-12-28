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
    let o = child.wait_with_output().unwrap();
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
        let out = child.wait_with_output().unwrap();
        assert_eq!(String::from_utf8(out.stdout).unwrap(), format!("use pages.page\n\n{wanted}"), "{args:?}");
    }
}
