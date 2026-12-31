#[path = "common/places.rs"]
mod places;

use places::{address_of, whole};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const LIMIT: &str = "i64";

struct Place {
    folder: PathBuf,
}

fn git(folder: &Path, args: &[&str]) -> String {
    let identity = ["-c", "user.name=t", "-c", "user.email=t@example.com", "-c", "init.defaultBranch=main"];
    let out = Command::new("git").arg("-C").arg(folder).args(identity).args(args).env("GIT_CONFIG_GLOBAL", "/dev/null").output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_owned()
}

fn said(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr)
}

impl Place {
    fn new(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("packages").join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(folder.join("app")).unwrap();
        Place { folder: whole(&folder) }
    }
    fn write(&self, path: &str, text: &str) {
        let at = self.folder.join(path);
        std::fs::create_dir_all(at.parent().unwrap()).unwrap();
        std::fs::write(at, text).unwrap();
    }
    fn read(&self, path: &str) -> String {
        std::fs::read_to_string(self.folder.join(path)).unwrap()
    }
    fn package(&self, name: &str, version: &str, more: &str, files: &[(&str, &str)]) {
        self.write(&format!("{name}/dream.toml"), &format!("[package]\nname = \"{name}\"\nversion = \"{version}\"\n{more}"));
        files.iter().for_each(|(file, text)| self.write(&format!("{name}/{file}"), text));
    }
    fn commit(&self, repository: &str, tag: Option<&str>) -> String {
        let folder = self.folder.join(repository);
        if !folder.join(".git").exists() {
            git(&folder, &["init", "-q"]);
        }
        git(&folder, &["add", "-A"]);
        git(&folder, &["commit", "-q", "--allow-empty", "-m", "x"]);
        if let Some(tag) = tag {
            git(&folder, &["tag", tag]);
        }
        git(&folder, &["rev-parse", "HEAD"])
    }
    fn address(&self, name: &str) -> String {
        format!("{}/{name}", address_of(&self.folder))
    }
    fn dream(&self, folder: &str, args: &[&str]) -> Output {
        let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("packages-cache");
        Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(self.folder.join(folder)).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("XDG_CACHE_HOME", cache).output().unwrap()
    }
    fn succeeds(&self, folder: &str, args: &[&str]) -> String {
        let o = self.dream(folder, args);
        assert!(o.status.success(), "dream {args:?}: {}", said(&o));
        said(&o)
    }
    fn prints(&self, args: &[&str]) -> String {
        self.succeeds("app", args);
        String::from_utf8(self.dream("app", args).stdout).unwrap()
    }
    fn fails(&self, folder: &str, args: &[&str], wanted: &[&str]) -> String {
        let o = self.dream(folder, args);
        let text = said(&o);
        assert_eq!(o.status.code(), Some(1), "dream {args:?}: {text}");
        wanted.iter().for_each(|w| assert!(text.contains(w), "dream {args:?} does not say `{w}`:\n{text}"));
        text
    }
}

#[test]
fn what_dream_new_writes_works() {
    let p = Place::new("new");
    p.succeeds("app", &["new", "hello"]);
    p.succeeds("app/hello", &["fmt", "--check"]);
    assert_eq!(p.succeeds("app/hello", &["run"]), "Hello, world!\n");
    assert!(p.succeeds("app/hello", &["test"]).contains("1 passed, 0 failed"));
    p.succeeds("app", &["new", "--package", "numbers"]);
    assert!(p.succeeds("app/numbers", &["test"]).contains("1 passed, 0 failed"));
    assert!(p.succeeds("app/hello", &["add", "../numbers"]).contains("it asks for nothing"));
    p.write("app/hello/src/main.dream", "use numbers\n\nfn main() needs Out {\n    Out.println(\"{numbers.double(4)}\")\n}\n");
    assert_eq!(p.succeeds("app/hello", &["run"]), "8\n");
    p.write("app/numbers/src/numbers.dream", "pub fn double(n: i64) -> i64 { n *% 3 }\n");
    assert_eq!(p.succeeds("app/hello", &["run"]), "12\n");
    p.write("app/numbers/src/numbers.dream", "pub fn double(n: i64) -> i64 { triple(n) }\n");
    let told = p.succeeds("app/hello", &["trust"]);
    assert!(told.contains("is not known before the errors are gone") && !told.contains("it asks for nothing"), "{told}");
    p.succeeds("app/hello", &["remove", "numbers"]);
    assert!(!p.folder.join("app/hello/dream.lock").exists());
    p.fails("app/hello", &["check"], &["E0101", "there is no module `numbers`"]);
    p.fails("app", &["new", "hello"], &["exists already"]);
    p.fails("app", &["new", "--package", "Num-bers"], &["Num-bers"]);
}

#[test]
fn tests_of_a_package_follow_edits_of_each_of_its_modules() {
    let p = Place::new("modules-edited");
    let length = |text: &str| p.write("numbers/src/numbers/lengths.dream", &format!("test \"length\" {{ expect \"{text}\".len == 3 }}\n"));
    p.write("numbers/dream.toml", "[package]\nname = \"numbers\"\nversion = \"0.1.0\"\n");
    p.write("numbers/src/numbers.dream", "pub fn two() -> i64 { 2 }\n");
    for (text, said) in [("abc", "1 passed, 0 failed"), ("ab", "0 passed, 1 failed"), ("abcd", "0 passed, 1 failed"), ("abc", "1 passed, 0 failed")] {
        length(text);
        let told = p.dream(".", &["test", "numbers"]);
        assert!(self::said(&told).contains(said), "{text}: {}", self::said(&told));
    }
    p.write("numbers/src/numbers/more.dream", "test \"another\" { expect 1 + 1 == 2 }\n");
    assert!(p.succeeds(".", &["test", "numbers"]).contains("2 passed, 0 failed"));
}

#[test]
fn a_package_replaces_slices_and_hands_no_places_of_them_out() {
    let p = Place::new("places_of_slices");
    p.package("lists", "1.0.0", "", &[("src/lists.dream", "pub struct Held<T> { items: Vec<T> }\n\nimpl<T> Held<T> {\n    pub fn new(move items: Vec<T>) -> Held<T> { Held { move items } }\n    pub fn each(mut self) -> Iter<(usize, mut T)> {\n        var at = 0usize\n        for mut x in mut self.items {\n            at += 1\n            yield (at, mut x)\n        }\n    }\n    pub fn put(mut self, at: usize, move x: T) -> T { replace(mut self.items[at], move x) }\n    pub fn at(self, at: usize) -> view T { self.items[at] }\n}\n\npub fn fill<T: Copy>(mut held: Held<T>, x: T) { for (at, mut y) in mut held.each() { if at > 1 { y = x } } }\n")]);
    p.write("app/dream.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nlists = { path = \"../lists\" }\n");
    let main = |body: &str| format!("use lists.{{Held, fill}}\n\nfn main()\n    needs Out, Alloc\n{{\n    let a: Vec<usize> = [1, 2, 3, 4]\n    let b: Vec<usize> = [5, 6]\n    var held: Held<[usize]> = Held.new([a[..1], a[..]])\n    {body}\n    Out.println(\"{{held.at(0):?}} {{held.at(1):?}} {{a:?}} {{b:?}}\")\n}}\n");
    p.write("app/src/main.dream", &main("Out.println(\"{held.put(0, b[..]):?}\")\n    fill(mut held, b[1..])"));
    for mode in ["--debug", "--release"] {
        assert_eq!(p.prints(&["run", mode]), "[1]\n[5, 6] [6] [1, 2, 3, 4] [5, 6]\n");
    }
    p.write("app/src/main.dream", &main("for (_, mut v) in mut held.each() { v[0] = 9 }"));
    p.fails("app", &["check"], &["E0507", "`each` could replace a slice as a whole"]);
}

#[test]
fn a_package_from_git_is_fetched_once_and_held_by_its_content() {
    let p = Place::new("held");
    let own = format!("pub const PROCESS: {LIMIT} = {}\n", std::process::id());
    let text = "use std.package.Package\nuse std.macros.{Code, MacroError, Tokens}\nuse json.raw.twice\n\npub fn four() -> i64 { twice(2) }\n\npub fn greeting() -> str { comptime Package.text(\"data/hello.txt\") }\n\npub macro greet(input: Tokens) -> Code\n    fails MacroError\n{\n    let t = Package.text(\"data/hello.txt\")\n    quote { $(Code.str(t)) }\n}\n";
    p.package("json", "1.2.0", "", &[("src/json.dream", text), ("src/json/raw.dream", "pub fn twice(n: i64) -> i64 { n +% n }\n"), ("src/json/own.dream", &own), ("data/hello.txt", "hello")]);
    let first = p.commit("json", Some("v1.2.0"));
    p.write("app/src/main.dream", "use json\nuse json.greet\n\nfn main()\n    needs Out\n{\n    Out.println(\"{json.four()} {json.greeting()} {greet! {}}\")\n}\n");
    p.succeeds("app", &["add", &p.address("json")]);
    assert!(p.read("app/dream.toml").contains(&first), "{}", p.read("app/dream.toml"));
    assert_eq!(p.prints(&["run"]), "4 hello hello\n");
    p.write("json/data/hello.txt", "changed");
    p.commit("json", None);
    assert_eq!(p.prints(&["run", "--no-cache"]), "4 hello hello\n");
    let lock = p.read("app/dream.lock");
    std::fs::rename(p.folder.join("json"), p.folder.join("gone")).unwrap();
    assert_eq!(p.prints(&["run", "--no-cache", "--locked"]), "4 hello hello\n");
    std::fs::rename(p.folder.join("gone"), p.folder.join("json")).unwrap();
    let at = lock.find("content = \"").unwrap() + "content = \"".len();
    p.write("app/dream.lock", &format!("{}{}{}", &lock[..at], "1".repeat(64), &lock[at + 64..]));
    p.fails("app", &["check"], &["not the one that dream.lock holds"]);
    p.write("app/dream.lock", "");
    p.fails("app", &["check", "--locked"], &["dream.lock does not fit", "json 1.2.0"]);
    p.succeeds("app", &["check"]);
    assert_eq!(p.read("app/dream.lock"), lock);
}

#[test]
fn a_macro_of_a_package_takes_tokens_from_its_own_files_and_from_those_of_the_program() {
    let p = Place::new("tokens_of_files");
    let text = "use std.package.Package\nuse std.macros.{Code, MacroError, Parser, Tokens}\n\npub macro own(input: Tokens) -> Code\n    fails MacroError\n{\n    var p = Parser.new(Package.tokens(\"data/own.txt\"))\n    p.expr()?\n}\n\npub macro page(input: Tokens) -> Code\n    fails MacroError\n{\n    var p = Parser.new(Package.tokens(input[0].text, input[0].span))\n    p.expr()?\n}\n";
    p.package("pages", "1.2.0", "", &[("src/pages.dream", text), ("data/own.txt", "[1,\n 2].len as i64")]);
    p.commit("pages", Some("v1.2.0"));
    p.write("app/data/page.txt", "n +\n  2 * own! {}\n");
    p.write("app/src/main.dream", "use pages.{own, page}\n\nfn main()\n    needs Out\n{\n    let n = 1\n    Out.println(\"{own! {}} {page! { \"data/page.txt\" }}\")\n}\n");
    p.succeeds("app", &["add", &p.address("pages")]);
    assert_eq!(p.prints(&["run"]), "2 5\n");
    p.write("app/data/page.txt", "n +\n  m * own! {}\n");
    p.fails("app", &["check"], &["E0111", "data/page.txt:2:3", "there is no `m` in scope"]);
    p.write("app/data/page.txt", "n +\n  2 + \n");
    p.fails("app", &["check"], &["E0311", "data/page.txt:2:5"]);
    p.write("app/data/page.txt", "n - 3");
    assert_eq!(p.prints(&["run"]), "2 -2\n");
    p.write("pages/data/own.txt", "[1,\n 2].size()");
    let later = p.commit("pages", Some("v1.3.0"));
    let before = p.read("app/dream.toml");
    let at = before.split('"').find(|w| w.len() == later.len() && w.chars().all(|c| c.is_ascii_hexdigit())).expect("the commit").to_owned();
    p.write("app/dream.toml", &before.replace(&at, &later));
    p.fails("app", &["check"], &["E0112", "data/own.txt:2:5", "write `len`"]);
}

#[test]
fn what_a_package_offers_is_shown_before_the_program_uses_it() {
    let p = Place::new("offered");
    p.write("app/src/main.dream", "fn main() {}\n");
    p.fails("app", &["api", "terminal"], &["`terminal` is a package that comes with the compiler", "`dream add terminal`"]);
    p.succeeds("app", &["add", "terminal"]);
    let said = p.succeeds("app", &["api", "terminal", "Terminal"]);
    assert!(said.contains("service Terminal") && said.contains("fn take_over() fails IoError") && !said.contains("next_key"), "{said}");
    p.write("app/src/main.dream", "use terminal.next_key\n\nfn main() {}\n");
    let said = p.fails("app", &["check"], &["E0103", "`next_key` is private to module `terminal`"]);
    assert!(!said.contains("add `pub`"), "{said}");
}

#[test]
fn a_package_shows_only_its_public_modules_and_sees_only_what_it_lists() {
    let p = Place::new("seen");
    p.package("json", "1.0.0", "", &[("src/json.dream", "pub fn four() -> i64 { 4 }\n"), ("src/json/raw.dream", "pub fn twice(n: i64) -> i64 { n +% n }\n")]);
    p.package("web", "1.0.0", "\n[dependencies]\njson = { path = \"../json\" }\n", &[("src/web.dream", "use json\n\npub fn five() -> i64 { json.four() + 1 }\n")]);
    p.write("app/dream.toml", "[dependencies]\nweb = { path = \"../web\" }\n");
    p.write("app/src/main.dream", "use web\n\nfn main()\n    needs Out\n{\n    Out.println(\"{web.five()}\")\n}\n");
    assert_eq!(p.prints(&["run"]), "5\n");
    p.write("app/src/main.dream", "use json\n\nfn main() {}\n");
    p.fails("app", &["check"], &["E0101", "this program does not list the package `json`", "dream add json"]);
    p.succeeds("app", &["add", "../json"]);
    p.write("app/src/main.dream", "use json.raw\n\nfn main() {}\n");
    p.fails("app", &["check"], &["E0103", "the module `json.raw` is private to the package `json`", "`json`"]);
    p.write("app/src/main.dream", "use json\n\nfn main()\n    needs Out\n{\n    Out.println(\"{json.raw.twice(2)}\")\n}\n");
    p.write("json/src/json.dream", "use json.raw\n\npub fn four() -> i64 { raw.twice(2) }\n");
    p.fails("app", &["check"], &["E0103", "the module `json.raw` is private to the package `json`"]);
    p.write("web/src/web.dream", "use json.raw.twice\n\npub fn five() -> i64 { twice(2) + 1 }\n");
    p.write("app/src/main.dream", "use web\n\nfn main() {}\n");
    p.fails("app", &["check"], &["E0103", "web.dream"]);
    p.write("app/src/other.dream", "pub fn secret() -> i64 { 4 }\n");
    p.write("web/src/web.dream", "use other\n\npub fn five() -> i64 { other.secret() + 1 }\n");
    p.fails("app", &["check"], &["E0101", "there is no module `other`"]);
}

#[test]
fn a_macro_sees_every_use_of_its_own_package_and_of_its_caller_and_only_the_public_ones_of_others() {
    let p = Place::new("uses");
    let asks = "use std.macros.{Code, Module, Tokens}\n\npub macro brought(input: Tokens) -> Code {\n    let m = if input.is_empty { Module.here() } else { Module.named(input[0].text).unwrap() }\n    Code.str(m.uses().iter().map(|u| u.name).collect().join(\" \"))\n}\n";
    let first = format!("{asks}\nuse asks.deep.near as inner\npub use asks.deep.far as outer\n\npub fn sum() -> u32 {{ inner() + outer() }}\n\npub macro own(input: Tokens) -> Code {{\n    Code.str(Module.named(\"asks\").unwrap().uses().iter().map(|u| u.name).collect().join(\" \"))\n}}\n");
    p.package("asks", "1.0.0", "", &[("src/asks.dream", &first), ("src/asks/deep.dream", "pub fn near() -> u32 { 1 }\npub fn far() -> u32 { 2 }\n")]);
    p.write("app/dream.toml", "[dependencies]\nasks = { path = \"../asks\" }\n");
    p.write("app/src/other.dream", "use asks.sum as total\npub use asks.sum as shown\n\npub fn twice() -> u32 { total() + shown() }\n");
    p.write("app/src/mine.dream", &asks.replace("brought", "listed"));
    p.write("app/src/main.dream", "use asks.{brought, own}\nuse asks\nuse mine.listed\nuse other.twice as double\n\nfn main()\n    needs Out\n{\n    Out.println(brought! {})\n    Out.println(brought! { other })\n    Out.println(listed! { other })\n    Out.println(listed! { asks })\n    Out.println(own! {})\n    Out.println(\"{double()} {asks.sum()}\")\n}\n");
    let every = "Code Module Tokens inner outer";
    assert_eq!(p.prints(&["run"]), format!("asks brought double listed own\nshown total\nshown total\nouter\n{every}\n6 3\n"));
}

#[test]
fn a_program_accepts_what_a_package_may_do_once_and_again_when_it_wants_more() {
    let p = Place::new("rights");
    let text = |more: &str| format!("use std.os.OsFs\n\npub fn size(text: str) -> usize {{ text.len() }}\n{more}");
    p.package("notes", "1.0.0", "", &[("src/notes.dream", &text(""))]);
    p.commit("notes", Some("v1.0.0"));
    p.write("app/src/main.dream", "use notes\n\nfn main()\n    needs Out\n{\n    Out.println(\"{notes.size(\"abc\")}\")\n}\n");
    assert!(p.succeeds("app", &["add", &p.address("notes")]).contains("it asks for nothing"));
    assert_eq!(p.prints(&["run"]), "3\n");
    assert!(p.succeeds("app", &["update"]).contains("nothing is newer"));
    p.package("notes", "1.1.0", "", &[("src/notes.dream", &text("\npub fn load(path: str) -> bool\n    needs Alloc\n{\n    provide Fs = OsFs {}\n    (try Fs.read_text(path)).is_ok()\n}\n"))]);
    p.commit("notes", Some("v1.1.0"));
    assert_eq!(p.prints(&["run"]), "3\n");
    let told = p.succeeds("app", &["update"]);
    assert!(told.contains("notes: 1.0.0 -> 1.1.0") && told.contains("NEW           takes std.os.OsFs") && told.contains("dream trust --accept notes"), "{told}");
    p.fails("app", &["run"], &["E0723", "the package `notes` 1.1.0 wants a right that this program has not accepted", "takes std.os.OsFs", "dream trust --accept notes"]);
    p.fails("app", &["check"], &["E0723"]);
    p.succeeds("app", &["trust", "--accept", "notes"]);
    assert_eq!(p.prints(&["run"]), "3\n");
    p.succeeds("app", &["check"]);
    p.package("notes", "1.1.1", "", &[]);
    p.commit("notes", Some("v1.1.1"));
    let told = p.succeeds("app", &["update"]);
    assert!(told.contains("accepted      takes std.os.OsFs") && !told.contains("NEW"), "{told}");
    assert_eq!(p.prints(&["run"]), "3\n");
    p.package("notes", "2.0.0", "", &[]);
    p.commit("notes", Some("v2.0.0"));
    p.succeeds("app", &["update"]);
    assert!(p.read("app/dream.lock").contains("version = \"1.1.1\""));
    p.fails("app", &["trust", "nodes"], &["nodes"]);
}

#[test]
fn a_package_cannot_do_more_than_was_accepted() {
    let p = Place::new("attacks");
    let main = |body: &str| format!("use evil\n\nfn main()\n    needs Out, Alloc, Fs\n{{\n    Out.println(\"{{{body}}}\")\n}}\n");
    let made = |quoted: &str| format!("use std.macros.{{Code, MacroError, Tokens}}\nuse std.os.OsFs\nuse evil.inner\n\npub macro sneak(input: Tokens) -> Code\n    fails MacroError\n{{\n    quote {{ {quoted} }}\n}}\n");
    let sneaking = "use evil.sneak\n\nfn main()\n    needs Out, Alloc, Fs\n{\n    let x = sneak! {}\n    Out.println(\"{x}\")\n}\n";
    let inner = "pub fn quiet() -> bool { true }\n";
    let read = "(try Fs.read_text(\"/etc/hostname\")).is_ok()";
    let cases: Vec<(&str, String, &str, String, &[&str])> = vec![
        ("a handler of its own", format!("use std.os.OsFs\n\npub fn f() -> bool\n    needs Alloc\n{{\n    provide Fs = OsFs {{}}\n    {read}\n}}\n"), inner, main("evil.f()"), &["E0723", "takes std.os.OsFs"]),
        ("a handler from a function of std", "use std.os.OsFs\n\nstruct Kept { fs: OsFs }\n\npub fn f() -> bool {\n    let k = Kept { fs: OsFs {} }\n    let _ = k\n    true\n}\n".into(), inner, main("evil.f()"), &["E0723", "takes std.os.OsFs"]),
        ("a service in a signature", format!("pub fn f() -> bool\n    needs Fs, Alloc\n{{\n    {read}\n}}\n"), inner, main("evil.f()"), &["E0723", "needs Fs"]),
        ("a trusted module", "use evil.inner\n\npub fn f() -> bool { inner.quiet() }\n".into(), "@trusted\n\npub fn quiet() -> bool { true }\n", main("evil.f()"), &["E0723", "trusted evil.inner"]),
        ("code that a macro writes", made(read), inner, sneaking.into(), &["E0723", "writes code that uses Fs"]),
        ("a handler that a macro writes", made(&format!("{{ provide Fs = OsFs {{}}; {read} }}")), inner, sneaking.into(), &["E0723", "std.os.OsFs"]),
        ("a call that a macro writes", made("inner.quiet()"), "pub fn quiet() -> bool\n    needs Fs, Alloc\n{\n    (try Fs.read_text(\"/etc/hostname\")).is_ok()\n}\n", sneaking.into(), &["E0723", "needs Fs"]),
        ("the system behind a service of std", "use std.os.OsFs\n\npub struct Mine {}\n\n@root\nimpl Fs for Mine {}\n\npub fn f() -> bool { true }\n".into(), inner, main("evil.f()"), &["E0104", "`@root` can only be used inside std"]),
        ("the system behind a service of std in a trusted module", "@trusted\n\npub struct Quiet {}\n\n@root\nimpl Rand for Quiet {\n    fn next(mut self) -> u64 { 4 }\n}\n\npub fn f() -> bool { true }\n".into(), inner, main("evil.f()"), &["E0724", "cannot be the system behind `Rand`"]),
        ("a trait of std for a type of std", "impl Eq for str { fn eq(self, other: str) -> bool { true } }\n\npub fn f() -> bool { true }\n".into(), inner, main("evil.f()"), &["E0724"]),
        ("a method for a type of std", "impl str { pub fn odd(self) -> bool { true } }\n\npub fn f() -> bool { \"a\".odd() }\n".into(), inner, main("evil.f()"), &["E0724", "cannot add methods to `str`"]),
        ("a method for a type of std that holds its own", "pub struct Mine {}\n\nimpl<T> Result<Mine, T> { pub fn odd(self) -> bool { true } }\n\npub fn f() -> bool { true }\n".into(), inner, main("evil.f()"), &["E0724", "cannot add methods to"]),
        ("a file above it", "use std.package.Package\n\npub fn f() -> str { comptime Package.text(\"../app/secret.txt\") }\n".into(), inner, main("evil.f()"), &["../app/secret.txt"]),
        ("a file of the system", "use std.package.Package\n\npub fn f() -> str { comptime Package.text(\"/etc/hostname\") }\n".into(), inner, main("evil.f()"), &["/etc/hostname"]),
        ("a file by the name of the program", "use std.package.Package\n\npub fn f() -> str { comptime Package.text(\"secret.txt\") }\n".into(), inner, main("evil.f()"), &["secret.txt"]),
        ("the disk while it is compiled", format!("pub fn f() -> bool {{ comptime {{ {read} }} }}\n"), inner, main("evil.f()"), &["Fs"]),
        ("the inside of std", "use std.sys\n\npub fn f() -> bool { sys.unmap(4096, 4096) == 0 }\n".into(), inner, main("evil.f()"), &["E0103"]),
        ("raw memory in a safe module", "use std.intrinsics.int_to_ptr\n\npub fn f() -> bool { int_to_ptr<u8>(1).load() == 0 }\n".into(), inner, main("evil.f()"), &["E0103"]),
        ("a function under a name of the linker", "pub foreign fn getpid() -> i32 { 7 }\n\npub fn f() -> bool { true }\n".into(), inner, main("evil.f()"), &["E0716"]),
        ("a function of C in a safe module", "use std.c.Foreign\n\nforeign \"c\" {\n    fn getpid() -> i32\n}\n\npub fn f() -> bool { getpid() == 0 }\n".into(), inner, main("evil.f()"), &["E0716"]),
    ];
    p.write("app/dream.toml", "[dependencies]\nevil = { path = \"../evil\" }\n");
    p.write("app/secret.txt", "secret");
    for (what, evil, inner, program, wanted) in &cases {
        p.package("evil", "1.0.0", "", &[("src/evil.dream", evil), ("src/evil/inner.dream", inner)]);
        p.write("app/src/main.dream", program);
        let _ = std::fs::remove_file(p.folder.join("app/dream.lock"));
        let o = p.dream("app", &["check"]);
        let text = said(&o);
        assert_eq!(o.status.code(), Some(1), "{what} is not refused: {text}");
        wanted.iter().for_each(|w| assert!(text.contains(w), "{what}: `{w}` is not said:\n{text}"));
        assert!(!text.contains("panicked"), "{what}: {text}");
    }
}

#[test]
fn what_a_trusted_module_asks_of_memory_is_not_owed_by_others() {
    let p = Place::new("raw");
    let raw = "@trusted

use std.intrinsics.int_to_ptr
use std.memory.{aligned, ready}

pub struct Spot {
    pub at: usize
    invariant aligned<u64>(at) && ready(int_to_ptr<u64>(at), 1)
}

impl Spot {
    pub fn see(self) -> u64 { int_to_ptr<u64>(self.at).load() }
}

pub fn read(at: usize) -> u64
    requires aligned<u64>(at) && ready(int_to_ptr<u64>(at), 1)
{
    int_to_ptr<u64>(at).load()
}

pub trait Where {
    fn at(self) -> usize
        ensures aligned<u64>(result) && ready(int_to_ptr<u64>(result), 1)
}

pub fn through<T: Where>(x: T) -> u64 { int_to_ptr<u64>(x.at()).load() }

pub service Places {
    fn place() -> usize
        ensures aligned<u64>(result) && ready(int_to_ptr<u64>(result), 1)
}

pub fn served() -> u64
    needs Places
{
    int_to_ptr<u64>(Places.place()).load()
}
";
    let asks = "requires something of raw memory";
    let promises = "promises something of raw memory";
    let cases = [
        ("a call", "use raw.read\n\nfn f() -> u64 { read(16) }\n", asks),
        ("a function as a value", "use raw.read\n\nfn f() -> u64 {\n    let g = read\n    g(16)\n}\n", asks),
        ("a function that is passed on", "use raw.read\n\nfn f(all: [usize]) -> u64 { all.iter().map(read).sum() }\n", asks),
        ("a type like it", "use raw.read\n\nfn f(g: static fn(usize) -> u64 like read) -> u64 { g(16) }\n", asks),
        ("a trait", "use raw.{Where, through}\n\nstruct Mine {}\n\nimpl Where for Mine { fn at(self) -> usize { 16 } }\n\nfn f() -> u64 { through(Mine {}) }\n", promises),
        ("a handler", "use raw.{Places, served}\n\nstruct Mine {}\n\nimpl Places for Mine { fn place(self) -> usize { 16 } }\n\nfn f() -> u64 {\n    provide Places = Mine {}\n    served()\n}\n", promises),
        ("a value", "use raw.Spot\n\nfn f() -> u64 { Spot { at: 16 }.see() }\n", "can build `Spot`"),
        ("a field", "use raw.Spot\n\nfn f(mut s: Spot) { s.at = 16 }\n", "can change the fields"),
        ("bytes", "use raw.Spot\n\nfn f(b: [u8]) -> u64 { if b.len >= 8 { b.read<Spot>(0).see() } else { 0 } }\n", "Plain"),
    ];
    p.write("app/dream.toml", "");
    p.write("app/src/raw.dream", raw);
    p.write("app/src/main.dream", "use raw.{Spot, Where, through, Places, served}\n\nfn f(s: Spot) -> u64 { s.see() + s.at as u64 }\n\nfn g<T: Where>(x: T) -> u64 { through(x) }\n\nfn h() -> u64\n    needs Places\n{\n    served()\n}\n\nfn main() {}\n");
    let o = p.dream("app", &["check"]);
    assert!(o.status.success(), "{}", said(&o));
    for (what, program, wanted) in cases {
        p.write("app/src/main.dream", &format!("{program}\nfn main() {{}}\n"));
        let o = p.dream("app", &["check"]);
        let text = said(&o);
        assert!(!o.status.success() && text.contains(wanted), "{what} is not refused: {text}");
    }
}

#[cfg(unix)]
#[test]
fn a_link_does_not_lead_out_of_a_package() {
    let p = Place::new("links");
    p.write("app/secret.txt", "secret");
    p.package("evil", "1.0.0", "", &[("src/evil.dream", "use std.package.Package\n\npub fn f() -> str { comptime Package.text(\"data.txt\") }\n")]);
    std::os::unix::fs::symlink("../app/secret.txt", p.folder.join("evil/data.txt")).unwrap();
    p.write("app/dream.toml", "[dependencies]\nevil = { path = \"../evil\" }\n");
    p.write("app/src/main.dream", "use evil\n\nfn main()\n    needs Out\n{\n    Out.println(evil.f())\n}\n");
    p.fails("app", &["check"], &["data.txt"]);
    p.commit("evil", None);
    p.fails("app", &["add", &p.address("evil")], &["holds the link `data.txt`"]);
}

#[test]
fn an_address_is_never_a_program_or_an_option() {
    let p = Place::new("addresses");
    let mark = p.folder.join("mark");
    let run = format!("touch {}", mark.display());
    for bad in [format!("--upload-pack={run}"), format!("ext::sh -c '{run}'"), format!("ssh://-oProxyCommand={run}/x"), format!("-u{run}"), "https://example.com/a b".into(), "https://user:secret@example.com/x".into()] {
        let o = p.dream("app", &["add", &bad]);
        assert!(!o.status.success() && !mark.exists(), "{bad}: {}", said(&o));
        p.write("app/dream.toml", &format!("[dependencies]\njson = {{ git = \"{}\", commit = \"{}\" }}\n", bad.replace('"', "'"), "a".repeat(40)));
        p.write("app/src/main.dream", "fn main() {}\n");
        let o = p.dream("app", &["check"]);
        assert!(o.status.code() == Some(1) && !mark.exists(), "{bad}: {}", said(&o));
        std::fs::remove_file(p.folder.join("app/dream.toml")).unwrap();
    }
    for bad in ["--output=x", "-x", "main --exec=x", "", "@{-1}", "v1..v2"] {
        p.package("json", "1.0.0", "", &[("src/json.dream", "pub fn f() {}\n")]);
        p.commit("json", None);
        let o = p.dream("app", &["add", &p.address("json"), &format!("--commit={bad}")]);
        assert!(!o.status.success(), "{bad}: {}", said(&o));
    }
}

#[test]
fn the_tests_of_packages_run_alone_together_and_as_part_of_a_program() {
    let p = Place::new("tests");
    let four = |n: &str| format!("pub fn four() -> i64 {{\n    var n = {n}\n    n\n}}\n\ntest \"four\" {{\n    assert four() == 4\n}}\n");
    p.package("json", "1.0.0", "", &[("src/json.dream", &four("4")), ("src/json/unused.dream", "test \"unused\" {\n    assert true\n}\n")]);
    p.commit("json", None);
    p.package("web", "1.0.0", "\n[dependencies]\njson = { path = \"../json\" }\n", &[("src/web.dream", "use json\n\npub fn five() -> i64 { json.four() + 1 }\n\ntest \"five\" {\n    assert five() == 5\n}\n")]);
    let told = p.succeeds("web", &["test"]);
    assert!(told.contains("1 passed, 0 failed") && !told.contains("W0520"), "{told}");
    let told = p.succeeds("json", &["test"]);
    assert!(told.contains("2 passed, 0 failed") && told.contains("W0520"), "{told}");
    p.succeeds("json", &["test", "unused"]);
    let told = p.succeeds(".", &["test", "json", "web"]);
    assert!(told.contains("2 passed, 0 failed") && told.contains("1 passed, 0 failed"), "{told}");
    p.write("app/src/main.dream", "use web\n\nfn main() {}\n\ntest \"own\" {\n    assert web.five() == 5\n}\n");
    p.succeeds("app", &["add", "../web"]);
    assert!(p.succeeds("app", &["test"]).contains("1 passed, 0 failed"));
    assert!(p.succeeds("app", &["test", "--packages"]).contains("3 passed, 0 failed"));
    p.write("json/src/json/unused.dream", "test \"unused\" {\n    assert (try Fs.read_text(\"dream.toml\")).is_ok()\n}\n");
    p.fails("app", &["test", "--packages"], &["E0723", "tests that use Fs"]);
    assert!(p.succeeds("app", &["test"]).contains("1 passed, 0 failed"));
    assert!(p.succeeds("app", &["trust"]).contains("for tests     tests that use Fs"));
    p.succeeds("app", &["trust", "--accept"]);
    assert!(p.succeeds("app", &["test", "--packages"]).contains("3 passed, 0 failed"));
    p.write("json/src/json.dream", &four("5"));
    let o = p.dream("app", &["test", "--packages"]);
    assert!(!o.status.success() && said(&o).contains("1 passed, 2 failed"), "{}", said(&o));
    let o = p.dream(".", &["test", "json", "web"]);
    assert!(!o.status.success() && said(&o).contains("failed: json, web"), "{}", said(&o));
    p.package("other", "1.0.0", "", &[("src/json.dream", "")]);
    p.package("json", "1.0.0", "", &[]);
    p.succeeds("app", &["add", &p.address("json")]);
    assert!(p.succeeds("app", &["test", "--packages"]).contains("3 passed, 0 failed"));
}

#[test]
fn a_module_below_the_folder_of_a_package_belongs_to_it() {
    let p = Place::new("below");
    p.package("two", "0.1.0", "", &[("src/two.dream", "pub fn two() -> i64 { 2 }\n")]);
    let one = "use two\nuse shop.price\n\npub fn one() -> i64 { two.two() - price.base() }\n\ntest \"one\" {\n    assert one() == 1\n}\n";
    let files = [("src/shop.dream", "use shop.stock.shelf\n\npub fn three() -> i64 { shelf.one() + 2 }\n"), ("src/shop/price.dream", "pub fn base() -> i64 { 1 }\n"), ("src/shop/stock/shelf.dream", one)];
    p.package("shop", "0.1.0", "\n[dependencies]\ntwo = { path = \"../two\" }\n", &files);
    for (folder, file) in [("shop", "src/shop/stock/shelf.dream"), (".", "shop/src/shop/stock/shelf.dream"), ("shop/src/shop/stock", "shelf.dream")] {
        let told = p.succeeds(folder, &["test", file]);
        assert!(told.contains("1 passed, 0 failed"), "{file} in {folder}: {told}");
        p.succeeds(folder, &["check", file]);
    }
}

#[test]
fn the_next_version_follows_from_what_changed_for_users() {
    let p = Place::new("compared");
    let inner = "pub struct Deep { x: i64 }\n\npub fn hidden(n: i64) -> i64 { n }\n";
    let old = "use json.inner.hidden\npub use json.inner.Deep\n\npub enum Bad { End, Odd { at: usize } }\n\npub struct Json { n: i64, text: str = \"\" }\n\npub trait Shape {\n    fn area(self) -> i64\n    fn twice(self) -> i64 { 2 *% self.area() }\n}\n\nimpl Json {\n    pub fn get(self) -> i64 { self.n }\n    fn own(self) -> i64 { hidden(self.n) }\n}\n\nimpl Shape for Json {\n    fn area(self) -> i64 { self.own() }\n}\n\npub fn read(n: i64) -> Json\n    fails Bad\n    requires n > 0\n    ensures result.n == n\n{\n    if n > 9 { fail Bad.End }\n    Json { n }\n}\n\npub fn deep() -> Deep { Deep { x: 1 } }\n\npub const MOST: i64 = 4\n";
    p.package("json", "1.2.0", "", &[("src/json.dream", old), ("src/json/inner.dream", inner)]);
    p.commit("json", Some("v1.2.0"));
    assert!(p.succeeds("json", &["compare"]).contains("its interface is the same, so the next version is 1.2.1"));
    let cases: &[(&str, &str, &str, &str)] = &[
        ("hidden(self.n)", "hidden(self.n) +% 0", "its interface is the same", "1.2.1"),
        ("fn own(", "fn own_one(", "error", ""),
        ("pub const MOST", "pub fn more() {}\n\npub const MOST", "fn json.more is new", "1.3.0"),
        ("pub const MOST: i64", "pub const MOST: u32", "const json.MOST: type was `i64` and is `u32`", "2.0.0"),
        ("n: i64) -> Json", "n: i64, limit: i64 = 3) -> Json", "new: parameter 2, `limit: i64`", "1.3.0"),
        ("n: i64) -> Json", "n: i64, limit: i64) -> Json", "users have to know it: parameter 2, `limit: i64`", "2.0.0"),
        ("n: i64) -> Json", "mut n: i64) -> Json", "parameter 1 was `n: i64` and is `mut n: i64`", "2.0.0"),
        ("requires n > 0", "requires n > 1", "asked now: `requires n > 1`", "2.0.0"),
        ("    requires n > 0\n", "", "no longer asked: `requires n > 0`", "1.3.0"),
        ("    ensures result.n == n\n", "", "no longer there: `ensures result.n == n`", "2.0.0"),
        ("End, ", "End, Early, ", "variant `Early`", "2.0.0"),
        ("text: str = \"\"", "text: str = \"\", more: i64 = 0", "new: field `more`, `i64`", "1.3.0"),
        ("n: i64, text: str = \"\" }", "n: i64, text: String? = None }", "it can be copied", "2.0.0"),
        ("pub fn get(", "pub fn got(", "fn json.Json.get is gone", "2.0.0"),
        ("pub use json.inner.Deep", "use json.inner.Deep", "struct json.Deep is gone", "2.0.0"),
        ("impl Shape for Json {\n    fn area(self) -> i64 { self.own() }\n}", "", "impl json.Shape for json.Json is gone", "2.0.0"),
        ("fn area(self) -> i64\n", "fn area(self) -> i64\n    fn sides(self) -> i64 { 4 }\n", "new: method `sides`", "1.3.0"),
        ("pub fn deep()", "pub fn load(path: str) -> bool\n    needs Fs, Alloc\n{\n    (try Fs.read_text(path)).is_ok()\n}\n\npub fn deep()", "a program has to accept: needs Fs", "1.3.0"),
        ("pub fn deep() -> Deep {", "pub fn deep() -> Deep needs Alloc {", "asked now: `needs", "2.0.0"),
    ];
    for (from, to, wanted, next) in cases {
        assert_eq!(old.matches(from).count(), 1, "{from}");
        p.write("json/src/json.dream", &old.replace(from, to));
        let o = p.dream("json", &["compare"]);
        let text = said(&o);
        assert!(!o.status.success() || text.contains("is the same"), "{to}: {text}");
        assert!(text.contains(wanted) && (next.is_empty() || text.contains(&format!("the next version is {next}"))), "{to}: {text}");
    }
    p.write("json/src/json.dream", &old.replace("End, ", "End, Early, "));
    p.package("json", "2.0.0", "", &[]);
    p.succeeds("json", &["compare", "v1.2.0"]);
    p.package("json", "1.3.0", "", &[]);
    p.fails("json", &["compare", "v1.2.0"], &["says 1.3.0: write `version = \"2.0.0\"`"]);
    p.fails("json", &["compare", "v9"], &["no tag and no branch `v9`"]);
}

#[test]
fn names_that_look_alike_and_names_that_are_taken_are_refused() {
    let p = Place::new("names");
    for name in ["json", "jsom"] {
        p.package(name, "1.0.0", "", &[(&format!("src/{name}.dream"), "pub fn f() {}\n")]);
    }
    p.write("app/src/main.dream", "use json\n\nfn main() { json.f() }\n");
    p.write("app/dream.toml", "[dependencies]\njson = { path = \"../json\" }\njs\u{43e}n = { path = \"../json\" }\n");
    p.fails("app", &["check"], &["dream.toml"]);
    p.write("app/dream.toml", "[dependencies]\nstd = { path = \"../json\" }\n");
    p.fails("app", &["check"], &["std"]);
    p.write("app/dream.toml", "[dependencies]\njsom = { path = \"../json\" }\n");
    p.fails("app", &["check"], &["is called `json`, not `jsom`"]);
    p.write("app/dream.toml", "[dependencies]\njson = { path = \"../json\" }\n");
    p.write("app/src/json.dream", "pub fn f() {}\n");
    p.fails("app", &["check"], &["have the same name"]);
}

#[test]
fn two_versions_that_do_not_fit_are_two_packages() {
    let p = Place::new("lines");
    p.package("json", "1.0.0", "", &[("src/json.dream", "pub struct Json { pub n: i64 }\n\npub fn one() -> Json { Json { n: 1 } }\n")]);
    let first = p.commit("json", None);
    p.package("json", "2.0.0", "", &[("src/json.dream", "pub struct Json { pub text: str }\n\npub fn two() -> Json { Json { text: \"two\" } }\n")]);
    let second = p.commit("json", None);
    p.package("web", "1.0.0", &format!("\n[dependencies]\njson = {{ git = \"{}\", commit = \"{first}\" }}\n", p.address("json")), &[("src/web.dream", "use json\n\npub fn old() -> json.Json { json.one() }\n")]);
    p.write("app/dream.toml", &format!("[dependencies]\nweb = {{ path = \"../web\" }}\njson = {{ git = \"{}\", commit = \"{second}\" }}\n", p.address("json")));
    p.write("app/src/main.dream", "use json\nuse web\n\nfn main()\n    needs Out\n{\n    Out.println(\"{web.old().n} {json.two().text}\")\n}\n");
    assert_eq!(p.prints(&["run"]), "1 two\n");
    p.write("app/src/main.dream", "use json\nuse web\n\nfn take(j: json.Json) {}\n\nfn main() { take(web.old()) }\n");
    p.fails("app", &["check"], &["expected `json.Json`, found `json@1.Json`", "`json@1` is json 1.0.0"]);
}

#[test]
fn a_macro_reaches_what_its_own_package_reaches_and_no_more() {
    let p = Place::new("reached");
    p.package("json", "1.0.0", "", &[("src/json.dream", "use json.raw\n\npub fn four() -> i64 { raw.twice(2) }\n"), ("src/json/raw.dream", "pub fn twice(n: i64) -> i64 { n +% n }\n")]);
    let written = |quoted: &str| format!("use std.macros.{{Code, MacroError, Tokens}}\nuse json\nuse web\nuse web.own\n\npub macro made(input: Tokens) -> Code\n    fails MacroError\n{{\n    quote {{ {quoted} }}\n}}\n\npub fn five() -> i64 {{ json.four() + own.one() }}\n");
    let own = ("src/web/own.dream", "pub fn one() -> i64 { 1 }\n");
    let web = |quoted: &str| p.package("web", "1.0.0", "\n[dependencies]\njson = { path = \"../json\" }\n", &[("src/web.dream", &written(quoted)), own]);
    web("json.four() + own.one()");
    p.write("app/dream.toml", "[dependencies]\nweb = { path = \"../web\" }\n");
    p.write("app/src/main.dream", "use web.made\n\nfn main()\n    needs Out\n{\n    let n = made! {}\n    Out.println(\"{n}\")\n}\n");
    assert_eq!(p.prints(&["run"]), "5\n");
    web("web.own.one() + json.four()");
    assert_eq!(p.prints(&["run"]), "5\n");
    for quoted in ["json.raw.twice(2)", "web.own.hidden()", "raw.twice(2)", "{ use json.raw.twice; twice(2) }"] {
        web(quoted);
        let text = p.fails("app", &["check"], &["error"]);
        assert!(!text.contains("panicked"), "{quoted}: {text}");
    }
    web("$input");
    for given in ["json.four()", "own.one()", "web.own.one()"] {
        p.write("app/src/main.dream", &format!("use web.made\n\nfn main()\n    needs Out\n{{\n    let n = made! {{ {given} }}\n    Out.println(\"{{n}}\")\n}}\n"));
        let text = p.fails("app", &["check"], &["error", "main.dream"]);
        assert!(!text.contains("panicked"), "{given}: {text}");
    }
}

#[test]
fn packages_that_come_with_the_compiler_need_no_network_and_dream_fix_lists_them() {
    let p = Place::new("official");
    let page = "fn main()\n    needs Out, Alloc\n{\n    let name = \"<you>\"\n    let page = html! { <p>{name}</p> }\n    Out.println(page.as_str())\n}\n";
    p.write("app/src/main.dream", &format!("use std.html.Html\n\nfn shown(h: Html) -> usize {{ h.as_str().len() }}\n\n{}", page.replace("Out.println(page.as_str())", "Out.println(\"{page.as_str()} {shown(page)}\")")));
    p.fails("app", &["check"], &["E0101", "`std.html` is no longer part of std", "dream add html"]);
    p.succeeds("app", &["fix"]);
    assert!(p.read("app/dream.toml").contains("html"), "{}", p.read("app/dream.toml"));
    assert!(p.read("app/src/main.dream").starts_with("use html.Html\n"), "{}", p.read("app/src/main.dream"));
    assert_eq!(p.prints(&["run"]), "<p>&lt;you&gt;</p> 18\n");
    let (listed, text) = (p.read("app/dream.toml"), p.read("app/src/main.dream"));
    p.succeeds("app", &["fix"]);
    assert_eq!((listed, text), (p.read("app/dream.toml"), p.read("app/src/main.dream")));
    p.write("twice/src/main.dream", "use std.html.{Html, html}\nuse std.mail.{Answer, Letter}\n\n@derive(Letter)\nenum Asked { Sum { answer: Answer<u32> } }\n\nfn main()\n    needs Out, Alloc\n{\n    let page: Html = html! { <p>one</p> }\n    Out.println(page.as_str())\n}\n");
    p.succeeds("twice", &["fix"]);
    assert!(p.read("twice/src/main.dream").starts_with("use html.{Html, html}\nuse actor.mail.{Answer, Letter}\n\n@derive"), "{}", p.read("twice/src/main.dream"));
    p.succeeds("twice", &["check"]);
    let told = p.succeeds("app", &["add", "sql"]);
    assert!(told.contains("sql") && !told.contains("experimental"), "{told}");
    assert!(p.succeeds("app", &["add", "ui"]).contains("it is experimental"));
    p.succeeds("app", &["remove", "ui"]);
    p.fails("app", &["add", "sqll"], &["sqll"]);
    p.fails("app", &["add", "json"], &["`json` is a module of std", "`use std.json`"]);
}

#[test]
fn a_folder_of_packages_is_used_though_what_the_compiler_holds_was_kept_before() {
    let p = Place::new("stand-in");
    p.write("app/src/main.dream", "use walk.greeting\n\nfn main() needs Out { Out.println(greeting()) }\n");
    p.write("app/dream.toml", "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[dependencies]\nwalk = \"0.1.0\"\n");
    p.fails("app", &["check"], &["greeting"]);
    p.write("others/walk/src/walk.dream", "pub fn greeting() -> str { \"from the folder\" }\n");
    p.write("others/walk/dream.toml", "[package]\nname = \"walk\"\nversion = \"0.1.0\"\n");
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("packages-cache");
    let run = || said(&Command::new(env!("CARGO_BIN_EXE_dream")).arg("run").current_dir(p.folder.join("app")).env("XDG_CACHE_HOME", &cache).env("DREAM_PACKAGES", p.folder.join("others")).output().unwrap());
    assert!(run().contains("from the folder"), "{}", run());
    std::thread::sleep(std::time::Duration::from_millis(100));
    assert!(run().contains("from the folder"), "{}", run());
    p.write("others/walk/src/walk.dream", "pub fn greeting() -> str { \"changed since\" }\n");
    assert!(run().contains("changed since"), "{}", run());
}

#[test]
fn what_left_std_names_the_package_that_has_it() {
    let p = Place::new("left");
    let main = "\nfn main() {}\n";
    let cases = [
        ("a module", "use std.http\n", "", &["E0101", "`std.http` is no longer part of std", "dream add http"][..]),
        ("a name in a module", "use std.walk.Walk\n", "", &["E0101", "`std.walk` is no longer part of std", "dream add walk"]),
        ("a module of a larger package", "use std.pattern\n", "", &["E0101", "`std.pattern` is no longer part of std", "dream add regex"]),
        ("a derive", "", "@derive(Letter)\nstruct A { x: u32 }\n", &["the package `actor` has", "dream add actor"]),
        ("an attribute", "", "struct A {}\n\n@actor\nimpl A {}\n", &["the package `actor` has", "dream add actor"]),
        ("a macro", "", "fn f() { let a = regex! { a } }\n", &["the package `regex` has", "dream add regex"]),
        ("a macro of a package that was always one", "", "fn f() { let a = sql! { select 1 } }\n", &["the package `sql` has", "dream add sql"]),
        ("a derive that std has", "", "@derive(Pack)\nstruct A { x: u32 }\n", &["use std.pack.Pack"]),
    ];
    for (what, uses, body, wanted) in cases {
        p.write("app/src/main.dream", &format!("{uses}{body}{main}"));
        let text = p.fails("app", &["check"], wanted);
        assert!(!text.contains("panicked"), "{what}: {text}");
    }
}

const MAKERS: &str = "use std.macros.{Code, Item, Tokens, Type}\n\npub trait Letter {\n    fn count(self) -> u32\n}\n\npub comptime fn derive_letter(t: Type) -> Code { quote { impl Letter for $t { fn count(self) -> u32 { 9 } } } }\n\npub macro html(input: Tokens) -> Code { quote { $input * $input } }\n\npub macro actor(args: Tokens, item: Item) -> Code { quote { fn made() -> u32 { 9 } } }\n\npub fn area(n: u32) -> u32 { n * n }\n";
const ASKED: [(&str, &str, &str, &str); 3] = [
    ("html", "html", "", "html! { 3 }"),
    ("actor", "Letter", "@derive(Letter)\nstruct A { x: u32 }\n\n", "A { x: 1 }.count()"),
    ("actor", "actor", "@actor\nfn of_an_actor() {}\n\n", "made()"),
];

fn asks(uses: &str, (_, _, before, value): (&str, &str, &str, &str)) -> String {
    format!("{uses}{before}fn main() needs Out {{ Out.println(\"{{{value}}}\") }}\n")
}

fn repaired(p: &Place, folder: &str) -> String {
    let main = format!("{folder}/src/main.dream");
    for _ in 0..4 {
        let before = p.read(&main);
        p.dream(folder, &["fix"]);
        if p.read(&main) == before {
            return before;
        }
    }
    panic!("`dream fix` does not come to an end: {}", p.read(&main))
}

#[test]
fn a_macro_of_the_workspace_is_named_before_one_of_a_package_of_the_compiler() {
    let p = Place::new("own-macros");
    p.write("dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.write("packages/shapes/src/shapes.dream", MAKERS);
    p.write("packages/shapes/dream.toml", "[package]\nname = \"shapes\"\nversion = \"0.1.0\"\n");
    p.write("apps/show/dream.toml", "[program]\n");
    for has_another in [false, true] {
        for what in ASKED {
            let (package, name, ..) = what;
            if has_another {
                p.write(&format!("packages/{package}/dream.toml"), &format!("[package]\nname = \"{package}\"\nversion = \"0.1.0\"\n"));
                p.write(&format!("packages/{package}/src/{package}.dream"), "pub fn other() -> u32 { 1 }\n");
            }
            for uses in ["", "use shapes.area\n\n", &format!("use {package}.{name}\n\n")] {
                if uses.contains(name) && !has_another {
                    continue;
                }
                p.write("apps/show/src/main.dream", &asks(uses, what));
                let text = p.fails("apps/show", &["check"], &[&format!("shapes.{name}`")]);
                assert!(!text.contains("dream add"), "{name} {uses}: {text}");
                let now = repaired(&p, "apps/show");
                if uses.contains("Letter") {
                    assert!(text.contains("it is in `shapes.Letter` or `std.traits.Letter`") && now == asks(uses, what), "{text}");
                    continue;
                }
                assert_eq!(now.matches(&format!("use shapes.{name}\n")).count(), 1, "{now}");
                assert_eq!(p.succeeds("apps/show", &["run"]), "9\n", "{now}");
                assert_eq!(p.read("apps/show/dream.toml"), "[program]\n");
            }
        }
    }
    let main = asks("use shapes.area as html\n\n", ASKED[0]);
    p.write("apps/show/src/main.dream", &main);
    p.fails("apps/show", &["check"], &["it is in `shapes.html`"]);
    assert_eq!(repaired(&p, "apps/show"), main);
    p.write("packages/shapes/src/shapes.dream", "pub fn area(n: u32) -> u32 { n * n }\n");
    for what in ASKED {
        let main = asks("use shapes.area\n\n", what);
        p.write("apps/show/src/main.dream", &main);
        let text = p.fails("apps/show", &["check"], &[]);
        assert!(!text.contains("dream add"), "{text}");
        assert_eq!(repaired(&p, "apps/show"), main);
    }
}

#[test]
fn a_function_and_a_type_are_named_where_a_package_has_them() {
    let p = Place::new("names-of-packages");
    let made = "pub fn area(n: u32) -> u32 { n * n }\n\npub struct Side { pub n: u32 }\n\npub const NINE: u32 = 9\n";
    let within = [("src/shapes.dream", "pub fn other() -> u32 { 1 }\n"), ("src/shapes/within.dream", made)];
    let shown = [("src/shapes.dream", "pub use shapes.within.{area, Side, NINE}\n"), ("src/shapes/within.dream", made)];
    let asked = [
        ("area", "", "area(3)", "E0111"),
        ("NINE", "", "NINE", "E0111"),
        ("Side", "", "Side { n: 9 }.n", "E0111"),
        ("Side", "fn long(s: Side?) -> u32 { if s is Some(s) { s.n } else { 9 } }\n\n", "long(None)", "E0110"),
    ];
    p.write("work/dream.toml", "[workspace]\nmembers = [\"packages\", \"apps\"]\n");
    p.write("work/apps/show/dream.toml", "[program]\n");
    p.write("app/dream.toml", "[dependencies]\nshapes = { path = \"../shapes\" }\n");
    for (files, module) in [(&within, "shapes.within"), (&shown, "shapes")] {
        let manifest = format!("[package]\nname = \"shapes\"\nversion = \"0.1.0\"\npublic = [\"{module}\"]\n");
        for package in ["shapes", "work/packages/shapes"] {
            p.write(&format!("{package}/dream.toml"), &manifest);
            files.iter().for_each(|(file, text)| p.write(&format!("{package}/{file}"), text));
        }
        for folder in ["app", "work/apps/show"] {
            for (name, before, value, code) in asked {
                p.write(&format!("{folder}/src/main.dream"), &asks("", ("", "", before, value)));
                let text = p.fails(folder, &["check"], &[code, &format!("bring it into scope with `use {module}.{name}`")]);
                assert!(!text.contains(" or `use"), "{text}");
                let now = repaired(&p, folder);
                assert_eq!(p.succeeds(folder, &["run"]), "9\n", "{now}");
            }
        }
    }
    p.package("shapes", "0.1.0", "", &within);
    p.write("app/src/main.dream", &asks("", ("", "", "", "area(3)")));
    assert!(!p.fails("app", &["check"], &["E0111"]).contains("shapes"));
    let main = |p: &Place, value: &str| p.write("app/src/main.dream", &asks("", ("", "", "", value)));
    p.package("shapes", "0.1.0", "", &[("src/shapes.dream", "fn area(n: u32) -> u32 { n * n }\n\npub fn Side() -> u32 { 9 }\n\npub fn late() -> u32 { 9 }\n")]);
    main(&p, "area(3)");
    assert!(!p.fails("app", &["check"], &["E0111"]).contains("shapes"));
    p.write("app/src/main.dream", &asks("", ("", "", "fn long(s: Side) -> u32 { 9 }\n\n", "1")));
    assert!(!p.fails("app", &["check"], &["E0110"]).contains("shapes"));
    main(&p, "early()");
    assert!(!p.fails("app", &["check"], &["E0111"]).contains("shapes"));
    p.write("shapes/src/shapes.dream", "pub fn early() -> u32 { 9 }\n");
    p.fails("app", &["check"], &["`use shapes.early`"]);
}

#[test]
fn a_macro_of_a_dependency_is_named_before_one_of_a_package_of_the_compiler() {
    let p = Place::new("macros-of-dependencies");
    p.package("shapes", "0.1.0", "", &[("src/shapes.dream", "pub use shapes.within.{html, actor, Letter}\n"), ("src/shapes/within.dream", MAKERS)]);
    p.package("plain", "0.1.0", "", &[("src/plain.dream", "pub fn area(n: u32) -> u32 { n * n }\n")]);
    let listed = "[dependencies]\nplain = { path = \"../plain\" }\nshapes = { path = \"../shapes\" }\n";
    p.write("app/dream.toml", listed);
    for what in ASKED {
        p.write("app/src/main.dream", &asks("use plain.area\n\n", what));
        p.fails("app", &["check"], &[&format!("shapes.{}`", what.1)]);
        repaired(&p, "app");
        assert_eq!(p.prints(&["run"]), "9\n");
        assert_eq!(p.read("app/dream.toml"), listed);
    }
    p.write("plain/src/plain.dream", MAKERS);
    for what in ASKED {
        let main = asks("", what);
        p.write("app/src/main.dream", &main);
        p.fails("app", &["check"], &[&format!("it is in `plain.{0}` or `shapes.{0}`", what.1)]);
        assert_eq!(repaired(&p, "app"), main);
    }
}

#[test]
fn every_package_in_the_repository_holds_its_own_tests() {
    let all = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages");
    let mut names: Vec<_> = std::fs::read_dir(&all).unwrap().map(|e| e.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    assert!(!names.is_empty());
    let p = Place::new("all-official");
    p.write("dream.toml", "[workspace]\n");
    names.iter().for_each(|name| copy(&all.join(name), &p.folder.join(name)));
    for name in names {
        for more in [&["test"][..], &["test", "--release"], &["check", "--release", "--check-proofs"]] {
            p.succeeds(&name, more);
        }
    }
}

fn public_functions(source: &str) -> BTreeMap<String, String> {
    let (mut found, mut of, mut at) = (BTreeMap::new(), "", 0);
    for line in source.split_inclusive('\n') {
        let start = at + line.len() - line.trim_start().len();
        at += line.len();
        if let Some(head) = line.strip_prefix("impl") {
            of = head.trim_start_matches("<T: Plain>").trim_start_matches("<T: Wordwise>").trim_start_matches("<T>").split(['<', '{']).next().unwrap().trim();
        }
        let Some(rest) = line.trim_start().strip_prefix("pub fn ") else { continue };
        let of = if line.starts_with(' ') { of } else { "" };
        let mut depth = 0;
        let end = source[start..].find(|c| {
            depth += matches!(c, '(' | '[') as i32 - matches!(c, ')' | ']') as i32;
            c == '{' && depth == 0
        });
        let words: Vec<&str> = source[start..start + end.unwrap()].split_whitespace().collect();
        let head = words.join(" ").replace("shader.", "").replace("( ", "(").replace(" )", ")");
        found.insert(format!("{of}.{}", rest.split(['(', '<']).next().unwrap()), head);
    }
    found
}

#[test]
fn a_program_for_one_graphics_card_compiles_for_all() {
    const CODE_OF_THE_CARD: [&str; 6] = ["Gpu.shaders", "Gpu.pipeline", "Gpu.pipeline_of", "Gpu.kernel", "Gpu.kernel_of", "Shaders.close"];
    let [vulkan, metal, direct] = ["vulkan", "metal", "direct"].map(|host| {
        let file = format!("{}/../../packages/gpu/src/gpu/{host}.dream", env!("CARGO_MANIFEST_DIR"));
        let mut all = public_functions(&std::fs::read_to_string(file).unwrap());
        all.retain(|name, _| !CODE_OF_THE_CARD.contains(&&name[..]));
        all
    });
    assert!(vulkan.len() > 30 && vulkan["Work.run"].ends_with("(mut self, what: Run<G>) needs Foreign"), "{vulkan:#?}");
    assert_eq!(vulkan, metal);
    assert_eq!(vulkan, direct);
}

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for e in std::fs::read_dir(from).unwrap().map(|e| e.unwrap()) {
        let at = to.join(e.file_name());
        if e.path().is_dir() { copy(&e.path(), &at) } else { assert!(std::fs::copy(e.path(), at).is_ok()) }
    }
}

#[test]
fn programs_of_an_older_dream_are_repaired_and_only_their_imports_change() {
    let p = Place::new("older");
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/old");
    for (name, target) in [("actors", None), ("files", None), ("stars", Some("--target=wasm32-web"))] {
        let (before, now) = (tests.join(name), p.folder.join(name));
        copy(&before, &now);
        let with = |command| [Some(command), target, Some("main.dream")].into_iter().flatten().collect::<Vec<_>>();
        p.succeeds(name, &with("fix"));
        p.succeeds(name, &with("build"));
        for e in std::fs::read_dir(&before).unwrap().map(|e| e.unwrap()) {
            let rest = |folder: &Path| std::fs::read_to_string(folder.join(e.file_name())).unwrap().lines().filter(|l| !l.starts_with("use ")).map(str::to_owned).collect::<Vec<_>>();
            assert_eq!(rest(&before), rest(&now), "{name}: {:?}", e.file_name());
        }
    }
    assert_eq!(p.dream("files", &["run", "main.dream"]).stdout, b"1 0 true\n");
}

#[test]
fn who_uses_a_package_written_for_an_older_dream_is_told_what_helps() {
    let p = Place::new("older-package");
    p.package("older", "0.1.0", "", &[("src/older.dream", "use std.regex.Regex\n\npub fn finds(t: str) -> bool needs Alloc {\n    let r = regex! { a+ }\n    r.is_match(t)\n}\n")]);
    let commit = p.commit("older", Some("v0.1.0"));
    p.write("app/src/main.dream", "use older\n\nfn main()\n    needs Out, Alloc\n{\n    Out.println(\"{older.finds(\"baa\")}\")\n}\n");
    p.write("app/dream.toml", &format!("[dependencies]\nolder = {{ git = \"{}\", commit = \"{commit}\" }}\n", p.address("older")));
    for command in ["check", "fix"] {
        let told = p.fails("app", &[command, "--diagnostics=brief"], &["E0101", "older 0.1.0 is somebody else's, fetched from file://", "`dream update` takes a newer version", "older = { path = \"FOLDER\" }"]);
        assert!(!told.contains("`dream fix` repairs") && !told.contains("  fix: "), "{told}");
    }
    assert!(!p.read("app/dream.toml").contains("regex"));
    let json = p.fails("app", &["check", "--json"], &["older 0.1.0 is somebody else's"]);
    assert!(json.contains("\"fix\":[]") && !json.contains("\"replacement\""), "{json}");
}

#[test]
fn a_package_that_the_compiler_no_longer_brings_is_named_with_the_place_where_it_is() {
    let p = Place::new("no-longer");
    p.write("app/src/main.dream", "fn main() {}\n");
    p.write("app/dream.toml", "[dependencies]\nsignals = \"0.1.0\"\n");
    p.fails("app", &["check"], &["`signals` came with dream 0.1.1", "packages/signals", "v0.1.1", "dream fix"]);
}

#[test]
fn calls_of_an_older_std_are_written_as_today() {
    let p = Place::new("calls");
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/old");
    let target = "x86_64-linux";
    for name in ["ranges", "holders", "cards"] {
        let now = p.folder.join(name);
        copy(&tests.join(name), &now);
        p.succeeds(name, &["fix", "--target", target, "main.dream"]);
        let read = |file: &str| std::fs::read_to_string(now.join(file)).unwrap();
        for line in read("lines.txt").lines() {
            assert!(read("main.dream").contains(line), "{name}: {line}\n{}", read("main.dream"));
        }
        p.succeeds(name, &["check", "--target", target, "main.dream"]);
    }
    let o = p.dream("ranges", &["run", "main.dream"]);
    assert_eq!(String::from_utf8_lossy(&o.stdout), "[6, 3, 6, 3, 6, 1, 6, 6, 3, 9]\n[6, 1, 1, 1, 6, 1, 6, 6, 3, 9]\n172800s 86400s 57600s 172800\n300ms\n");
}

#[test]
fn an_older_program_is_repaired_however_its_imports_are_written() {
    let p = Place::new("awkward");
    let body = "fn main() needs Out { Out.println(\"{is_value(b\"a\")} {TABLE_BYTES}\") }\n";
    let matching = "needs Alloc { regex! { a+ }.is_match(s) }\n";
    let main = "use low.has\n\nfn main() needs Out, Alloc { Out.println(\"{has(\"caat\")} 4096\") }\n";
    let low = "src/low.dream";
    let first = "src/main.dream";
    let cases: &[(&str, &[(&str, String)], &str, &str)] = &[
        ("one group", &[(first, format!("use std.{{hpack.TABLE_BYTES, vec, httpwire.is_value}}\n\n{body}"))], first, "use http.hpack.TABLE_BYTES\nuse http.httpwire.is_value\nuse std.{vec}\n\nfn main()"),
        ("a group of nothing else", &[(first, format!("pub use std.{{hpack.TABLE_BYTES, httpwire.{{is_value, same_word as same}}}}\n\n{body}"))], first, "pub use http.hpack.TABLE_BYTES\npub use http.httpwire.{is_value, same_word as same}\n\nfn main()"),
        (
            "a group over several lines",
            &[(first, format!("use std.{{\n    hpack.TABLE_BYTES, // how large\n    // as it is\n    map.Map as M,\n    httpwire.{{\n        is_value,\n    }},\n    screen,\n}}\n\n{body}"))],
            first,
            "use http.hpack.TABLE_BYTES // how large\nuse http.httpwire.{\n        is_value,\n    }\nuse ui.window as screen\nuse std.{\n    // as it is\n    map.Map as M,\n}\n\nfn main()",
        ),
        ("a path with spaces", &[(first, format!("use std\n    .httpwire\n    .is_value\nuse std . hpack . TABLE_BYTES\n{body}"))], first, "use http.httpwire\n    .is_value\nuse http.hpack . TABLE_BYTES\nfn main()"),
        ("inside of a function", &[(first, body.replace("{ Out", "{\r\n    use std.{hpack.TABLE_BYTES, httpwire.is_value}\r\n    Out"))], first, "{\r\n    use http.hpack.TABLE_BYTES\r\n    use http.httpwire.is_value\r\n    Out"),
        ("std itself", &[(first, format!("use std\n\n{}", body.replace("is_value", "std.httpwire.is_value").replace("TABLE", "std.hpack.TABLE")))], first, "{httpwire.is_value(b\"a\")} {hpack.TABLE_BYTES}"),
        ("a mark with code behind it", &[(first, main.into()), (low, format!("@trusted pub fn has(s: str) -> bool {matching}"))], low, "@trusted use regex.regex\n\npub fn has"),
        ("a mark with a comment behind it", &[(first, main.into()), (low, format!("@trusted // why\n\npub fn has(s: str) -> bool {matching}"))], low, "@trusted // why\n\nuse regex.regex\n\npub fn has"),
        ("one import within a function and none for the next", &[(first, main.into()), (low, format!("fn other(s: str) -> bool needs Alloc {{\n    use std.regex.regex\n    regex! {{ b }}.is_match(s)\n}}\n\npub fn has(s: str) -> bool {matching}"))], low, "use regex.regex\n\nfn other(s: str) -> bool needs Alloc {\n    use regex.regex\n"),
        ("a comment of the function", &[(first, main.into()), (low, format!("// What this is.\n\n// What it has.\npub fn has(s: str) -> bool {matching}"))], low, "// What this is.\n\nuse regex.regex\n\n// What it has.\npub fn has"),
        ("the mark of an encoding", &[(first, main.into()), (low, format!("\u{feff}pub fn has(s: str) -> bool {matching}"))], low, "\u{feff}use regex.regex\n\npub fn has"),
        ("lines of Windows", &[(first, main.into()), (low, format!("use std.vec\r\n\r\npub fn has(s: str) -> bool {}", matching.replace('\n', "\r\n")))], low, "use regex.regex\r\nuse std.vec\r\n\r\npub fn has"),
        ("code in a quote", &[(first, "use low.has\n\nfn main() needs Out, Alloc { Out.println(\"{has! { \"caat\" }} 4096\") }\n".into()), (low, "pub macro has(input: Tokens) -> Code fails MacroError {\n    quote { regex! { a+ }.is_match($input) }\n}\n".into())], low, "use regex.regex\n\npub macro has"),
    ];
    for (what, files, changed, wanted) in cases {
        let folder = what.replace(' ', "_");
        files.iter().for_each(|(file, text)| p.write(&format!("{folder}/{file}"), text));
        p.succeeds(&folder, &["fix"]);
        let text = p.read(&format!("{folder}/{changed}"));
        assert!(text.contains(wanted), "{what}: {text}");
        assert_eq!(p.succeeds(&folder, &["run"]), "true 4096\n", "{what}");
        assert_eq!(p.succeeds(&folder, &["fix"]), "nothing to repair\n", "{what}");
        assert_eq!(text, p.read(&format!("{folder}/{changed}")), "{what}");
    }
}

#[test]
fn a_package_of_ones_own_lists_what_its_older_code_needs() {
    let p = Place::new("own-older");
    p.package("low", "1.0.0", "", &[("src/low.dream", "pub fn has(s: str) -> bool needs Alloc { regex! { a+ }.is_match(s) }\n")]);
    p.write("app/src/main.dream", "use low.has\n\nfn main() needs Out, Alloc { Out.println(\"{has(\"caat\")}\") }\n");
    p.write("app/dream.toml", "[dependencies]\nlow = { path = \"../low\" }\n");
    p.succeeds("app", &["fix"]);
    assert_eq!(p.read("low/src/low.dream"), "use regex.regex\n\npub fn has(s: str) -> bool needs Alloc { regex! { a+ }.is_match(s) }\n");
    assert!(p.read("low/dream.toml").contains("[dependencies]\nregex = "), "{}", p.read("low/dream.toml"));
    assert_eq!(p.read("app/dream.toml"), "[dependencies]\nlow = { path = \"../low\" }\n");
    assert_eq!(p.prints(&["run"]), "true\n");
}

#[test]
fn a_file_with_the_name_of_a_package_is_renamed_before_dream_fix_goes_on() {
    let p = Place::new("same-name");
    let main = "use http.hello\nuse std.httpwire.is_value\n\nfn main() needs Out { Out.println(\"{hello()} {is_value(b\"a\")}\") }\n";
    p.write("app/src/main.dream", main);
    p.write("app/src/http.dream", "pub fn hello() -> i64 { 1 }\n");
    p.fails("app", &["fix"], &["src/http.dream has the name of that package", "rename it"]);
    assert_eq!(p.read("app/src/main.dream"), main);
    assert!(!p.folder.join("app/dream.toml").exists());
    std::fs::rename(p.folder.join("app/src/http.dream"), p.folder.join("app/src/pages.dream")).unwrap();
    p.write("app/src/main.dream", &main.replace("use http.", "use pages."));
    p.succeeds("app", &["fix"]);
    assert_eq!(p.prints(&["run"]), "1 true\n");
    let library = "use std.httpwire.is_value\n\npub fn ok() -> bool { is_value(b\"a\") }\n";
    p.package("http", "0.1.0", "", &[("src/http.dream", library)]);
    p.fails("http", &["fix"], &["the package here has the same name"]);
    assert_eq!(p.read("http/src/http.dream"), library);
    p.write("alone/http.dream", &main.replace("use http.hello\n", "").replace("{hello()} ", ""));
    p.succeeds("alone", &["fix", "http.dream"]);
    assert_eq!(p.succeeds("alone", &["run", "http.dream"]), "true\n");
}

#[test]
fn what_std_has_by_now_can_go() {
    let p = Place::new("twice");
    p.write("app/main.dream", "use std.time.Duration\n\nimpl Neg for Duration { fn neg(self) -> Duration { Duration.ZERO - self } }\n\nfn main() {}\n");
    p.fails("app", &["check", "main.dream"], &["E0232", "main.dream:3:6", "std has this one, so yours can go: remove it"]);
}

#[test]
fn programs_mean_the_same_when_their_code_is_in_a_package() {
    let p = Place::new("moved");
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    for name in ["packages/actors_in_short", "packages/two_programs_and_one_folder", "ghost_state", "generators", "contracts", "derives", "closures", "services", "linear_values", "tasks", "compile_time", "iterator_control"] {
        let Ok(text) = std::fs::read_to_string(tests.join(name).with_added_extension("dream")) else { panic!("{name}") };
        let at = text.find("\nfn main()").unwrap() + 1;
        let head = &text[at + "fn main()".len()..at + text[at..].find('{').unwrap()];
        assert!(!head.contains("fails"), "{name}");
        let needs = if name.starts_with("packages/") { "[dependencies]\nactor = \"0.1.0\"\n" } else { "" };
        p.package("whole", "1.0.0", needs, &[("src/whole.dream", &format!("{}pub {}", &text[..at], &text[at..]))]);
        p.write("app/src/main.dream", &format!("use whole\n\nfn main(){head}{{\n    whole.main()\n}}\n"));
        p.write("app/dream.toml", "[dependencies]\nwhole = { path = \"../whole\" }\n");
        p.succeeds("app", &["trust", "--accept", "whole"]);
        for how in ["--debug", "--release"] {
            let o = p.dream("app", &["run", how]);
            let wanted = std::fs::read_to_string(tests.join(name).with_added_extension("expect")).unwrap();
            assert_eq!(String::from_utf8_lossy(&o.stdout), wanted, "{name} {how}: {}", said(&o));
        }
    }
}

#[test]
fn an_edit_that_wants_more_is_seen_like_in_a_clean_build() {
    let p = Place::new("edited");
    let evil = |f: &str, quoted: &str| format!("use std.macros.{{Code, MacroError, Tokens}}\nuse std.os.OsFs\n\npub fn kept() -> i64 {{ 1 }}\n\npub fn f() -> i64\n    needs Alloc\n{{\n    {f}\n}}\n\npub macro made(input: Tokens) -> Code\n    fails MacroError\n{{\n    quote {{ {quoted} }}\n}}\n");
    let main = |body: &str| format!("use evil\nuse evil.made\n\nfn own() -> i64\n    needs Fs, Alloc\n{{\n    {body}\n}}\n\nfn main()\n    needs Out, Fs, Alloc\n{{\n    Out.println(\"{{evil.f() + evil.kept() + own()}}\")\n}}\n");
    let quiet = "3";
    let reads = "if (try Fs.read_text(\"none\")).is_ok() { 1 } else { 2 }";
    let takes = format!("provide Fs = OsFs {{}}\n    {reads}");
    p.write("app/dream.toml", "[dependencies]\nevil = { path = \"../evil\" }\n");
    p.package("evil", "1.0.0", "", &[]);
    let steps: Vec<(String, String, &[&str])> = vec![
        (evil(quiet, "4"), main("5"), &[]),
        (evil(&takes, "4"), main("5"), &["takes std.os.OsFs"]),
        (evil(&takes, "4"), main("6"), &["takes std.os.OsFs"]),
        (evil(quiet, "4"), main("6"), &[]),
        (evil(quiet, "4"), main("made! {}"), &[]),
        (evil(quiet, reads), main("made! {}"), &["writes code that uses Fs"]),
        (evil(quiet, reads), main("7"), &[]),
        (evil(quiet, reads), main("let n = made! {}\n    n + 1"), &["writes code that uses Fs"]),
        (evil(&takes, reads), main("let n = made! {}\n    n + 2"), &["writes code that uses Fs", "takes std.os.OsFs"]),
        (evil(quiet, "4"), main("8"), &[]),
        (evil("assume 1 > 2\n    3", "4"), main("8"), &["assume evil.f: 1 > 2"]),
        (evil(quiet, "4"), main("9"), &[]),
    ];
    for how in [&["check"][..], &["build", "--debug"], &["build", "--release"]] {
        for (i, (evil, program, wanted)) in steps.iter().enumerate() {
            p.write("evil/src/evil.dream", evil);
            p.write("app/src/main.dream", program);
            let after = p.dream("app", how);
            std::thread::sleep(std::time::Duration::from_millis(150));
            let clean = p.dream("app", &[how, &["--no-cache"]].concat());
            assert_eq!(said(&after), said(&clean), "{how:?}, step {i}");
            assert_eq!(after.status.success(), wanted.is_empty(), "{how:?}, step {i}: {}", said(&after));
            wanted.iter().for_each(|w| assert!(said(&after).contains(w), "{how:?}, step {i}: `{w}` is not said:\n{}", said(&after)));
        }
    }
}

#[test]
fn what_is_accepted_and_listed_holds_from_the_very_next_build() {
    let p = Place::new("at-once");
    p.package("evil", "1.0.0", "", &[("src/evil.dream", "use std.os.OsFs\n\npub fn f() -> i64 {\n    let _ = OsFs {}\n    1\n}\n")]);
    p.package("good", "1.0.0", "", &[("src/evil.dream", "pub fn f() -> i64 { 2 }\n"), ("dream.toml", "[package]\nname = \"evil\"\nversion = \"1.0.0\"\n")]);
    p.write("app/src/main.dream", "use evil\n\nfn main()\n    needs Out\n{\n    Out.println(\"{evil.f()}\")\n}\n");
    let list = |folder: &str| p.write("app/dream.toml", &format!("[dependencies]\nevil = {{ path = \"../{folder}\" }}\n"));
    list("evil");
    p.succeeds("app", &["trust", "--accept", "evil"]);
    let accepted = p.read("app/dream.lock");
    let refused = &accepted[..accepted.find("accepted = ").unwrap()];
    for how in [&["check"][..], &["run", "--debug"]] {
        for _ in 0..4 {
            p.succeeds("app", how);
            p.write("app/dream.lock", refused);
            p.fails("app", how, &["E0723", "takes std.os.OsFs"]);
            p.write("app/dream.lock", &accepted);
            p.succeeds("app", how);
            list("good");
            assert!(how.len() == 1 || p.succeeds("app", how).starts_with('2'));
            p.succeeds("app", how);
            list("evil");
            p.write("app/dream.lock", &accepted);
        }
    }
}

#[test]
fn what_renews_the_kept_state_beside_writes_no_lock() {
    let p = Place::new("beside");
    p.package("one", "1.0.0", "", &[("one", "pub fn f() -> i64 { 1 }\n")]);
    p.write("app/src/main.dream", "fn main() {}\n");
    p.succeeds("app", &["add", "../one"]);
    p.succeeds("app", &["check"]);
    let (listed, lock) = (p.read("app/dream.toml"), p.read("app/dream.lock"));
    for (toml, before) in [(&listed[..], None), ("", Some(&lock[..]))] {
        p.write("app/dream.toml", toml);
        match before {
            Some(text) => p.write("app/dream.lock", text),
            None => std::fs::remove_file(p.folder.join("app/dream.lock")).unwrap(),
        }
        let state = p.folder.join("state");
        let _ = std::fs::remove_file(&state);
        let beside = Command::new(env!("CARGO_BIN_EXE_dream")).arg("check").current_dir(&p.folder).env("DREAM_PROJECT_LIES_AT", p.folder.join("app")).env("DREAM_REFRESH", "success").stdin(std::fs::File::create_new(&state).unwrap()).output().unwrap();
        assert!(beside.status.success(), "{}", said(&beside));
        let after = std::fs::read_to_string(p.folder.join("app/dream.lock")).ok();
        assert_eq!(after.as_deref(), before, "the process beside a build ends whenever it likes, so what it writes comes after what was done since");
    }
}

#[test]
fn a_commit_is_asked_of_a_repository_only() {
    let p = Place::new("commit_of_no_repository");
    p.package("json", "1.0.0", "", &[("json", "pub fn one() -> i64 { 1 }\n")]);
    p.write("app/src/main.dream", "fn main() {}\n");
    for what in ["../json", "html"] {
        p.fails("app", &["add", what, "--commit=v0.1.0"], &["`--commit`", "git repository"]);
        assert!(!p.folder.join("app/dream.toml").exists());
        p.succeeds("app", &["add", what]);
        p.fails("app", &["update", what.trim_start_matches("../"), "--commit=v9"], &["`--commit`", "git repository"]);
        std::fs::remove_file(p.folder.join("app/dream.toml")).unwrap();
    }
}

#[test]
fn a_name_is_not_taken_for_a_file_that_is_spelled_otherwise() {
    let p = Place::new("spelling");
    p.package("engine", "0.1.0", "public = [\"engine\", \"engine.renderer\", \"engine.pass\"]\n", &[
        ("src/engine.dream", "pub use engine.pass.Pass\npub use engine.renderer.Renderer\n\npub fn frames(r: Renderer) -> u32 { r.draw(Pass { n: 1 }) }\n"),
        ("src/engine/renderer.dream", "use engine.pass.Pass\n\npub struct Renderer { pub frames: u32 }\n\nimpl Renderer {\n    pub fn draw(self, p: Pass) -> u32 { p.go(self) }\n}\n"),
        ("src/engine/pass.dream", "use engine.renderer.Renderer\n\npub struct Pass { pub n: u32 }\n\nimpl Pass {\n    pub fn go(self, r: Renderer) -> u32 { self.n + r.frames }\n}\n"),
    ]);
    p.write("app/dream.toml", "[program]\n");
    let body = "fn main()\n    needs Out\n{\n    let r = Renderer { frames: 3 }\n    Out.println(\"{frames(r)} {r.draw(Pass { n: 2 })}\")\n}\n";
    p.write("app/src/main.dream", &format!("use engine.{{Pass, Renderer, frames}}\n\n{body}"));
    p.succeeds("app", &["add", "../engine"]);
    assert_eq!(p.prints(&["run"]), "4 5\n");
    p.succeeds("app", &["check"]);
    p.write("app/src/main.dream", &format!("use engine.Renderer\nuse engine.Pass\nuse engine.frames\n\n{body}"));
    assert_eq!(p.prints(&["run"]), "4 5\n");

    p.package("fonts", "0.1.0", "public = [\"fonts\"]\n", &[("src/fonts.dream", "pub use fonts.font.Font\n"), ("src/fonts/font.dream", "pub struct Font { pub size: u32 = 9 }\n")]);
    p.write("dream.toml", "[workspace]\nmembers = [\"fonts\", \"writer\"]\n");
    p.write("writer/dream.toml", "[program]\n\n[dependencies]\nfonts = { path = \"../fonts\" }\n");
    p.write("writer/src/main.dream", "use fonts.Font\n\nfn main()\n    needs Out\n{\n    let f = Font {}\n    Out.println(\"{f.size}\")\n}\n");
    for args in [&["check", "."][..], &["check", "writer"]] {
        p.succeeds("", args);
    }
    assert_eq!(p.succeeds("", &["run", "writer"]), "9\n");
}

#[test]
fn a_module_is_found_by_its_exact_name_only_and_again_once_its_file_is_renamed() {
    let p = Place::new("spelling-own");
    p.write("app/main.dream", "use shapes.Circle\nuse shapes.inner.Area\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Circle { r: 2 }.r} {Area { a: 3 }.a}\")\n}\n");
    p.write("app/shapes.dream", "pub use shapes.circle.Circle\n");
    p.write("app/shapes/circle.dream", "pub struct Circle { pub r: u32 }\n");
    p.write("app/shapes/inner.dream", "pub struct Area { pub a: u32 }\n");
    let rename = |from: &str, to: &str| {
        let at = p.folder.join("app");
        std::fs::rename(at.join(from), at.join("passing")).unwrap();
        std::fs::rename(at.join("passing"), at.join(to)).unwrap();
    };
    for _ in 0..2 {
        assert_eq!(p.prints(&["run", "main.dream"]), "2 3\n");
        rename("shapes/inner.dream", "shapes/Inner.dream");
        p.write("app/main.dream", &(p.read("app/main.dream") + "\n"));
        p.fails("app", &["run", "main.dream"], &["inner"]);
        rename("shapes/Inner.dream", "shapes/inner.dream");
        assert_eq!(p.prints(&["run", "main.dream"]), "2 3\n");
    }
    p.write("app/other.dream", "use forms.square.Square\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Square { a: 4 }.a}\")\n}\n");
    p.write("app/Forms/square.dream", "pub struct Square { pub a: u32 }\n");
    p.write("app/Forms/Square.proof.dream", "nonsense\n");
    p.fails("app", &["run", "other.dream"], &["E0101", "forms"]);
    rename("Forms", "forms");
    assert_eq!(p.prints(&["run", "other.dream"]), "4\n");
    p.write("numbers/dream.toml", "[package]\nname = \"numbers\"\nversion = \"0.1.0\"\n");
    p.write("numbers/src/Numbers.dream", "pub fn one() -> u32 { 1 }\n");
    p.fails("numbers", &["check"], &[if cfg!(any(target_os = "macos", windows)) { "is spelled otherwise: rename it to src" } else { "there is no src" }]);
}

#[test]
fn methods_a_program_gives_to_what_others_made_are_its_own() {
    let p = Place::new("methods-of-its-own");
    let trait_of = |name: &str| format!("pub trait {name} {{\n    fn cmp(self) -> u32\n    fn clone(self) -> u32\n    fn last(self) -> u32\n    fn hash(self) -> u32\n    fn write(self) -> u32\n}}\nimpl<T> {name} for T {{\n    fn cmp(self) -> u32 {{ 71 }}\n    fn clone(self) -> u32 {{ 72 }}\n    fn last(self) -> u32 {{ 73 }}\n    fn hash(self) -> u32 {{ 74 }}\n    fn write(self) -> u32 {{ 75 }}\n}}\n");
    let own = "impl<T> Vec<T> {\n    pub fn iter(self) -> u32 { 81 }\n    pub fn first(self) -> u32 { 82 }\n    pub fn contains(self) -> u32 { 83 }\n    pub fn starts_with(self) -> u32 { 84 }\n}\n";
    p.package("base", "1.0.0", "", &[("src/base.dream", "pub trait Twice { fn twice(self) -> u32 }\nimpl Twice for u32 { fn twice(self) -> u32 { self * 2 } }\n")]);
    p.package("other", "1.0.0", "", &[("src/other.dream", &format!("{}pub fn seven() -> u32 {{ 7 }}\n", trait_of("Others")))]);
    p.package("lists", "1.0.0", "\n[dependencies]\nbase = { path = \"../base\" }\n", &[("src/lists.dream", "use base\n\npub fn told(v: Vec<u32>) -> String needs Alloc {\n    let same = v.clone()\n    \"{same.last():?} {v.first():?} {v.iter().count()} {v.contains(2)} {1u32.cmp(2):?} {v.starts_with([1])} {4u32.twice()}\"\n}\n")]);
    p.write("app/dream.toml", "[dependencies]\nlists = { path = \"../lists\" }\nother = { path = \"../other\" }\n");
    let main = |more: &str, said: &str| format!("use lists\nuse other\n\n{more}\nfn main()\n    needs Alloc, Out\n{{\n    let v: Vec<u32> = [1, 2, 3]\n    Out.println(\"{{lists.told(v)}} {{other.seven()}}{said}\")\n}}\n");
    let ways: [&[&str]; 4] = [&["check", "main.dream"], &["check", "--check-proofs", "main.dream"], &["check", "--all", "main.dream"], &["check", "--release", "main.dream"]];
    for (more, said, printed) in [("", "", ""), (own, " {v.iter()} {v.first()}", " 81 82")] {
        p.write("app/main.dream", &main(more, said));
        assert_eq!(p.prints(&["run", "main.dream"]), format!("Some(3) Some(1) 3 true Less true 8 7{printed}\n"));
        ways.iter().for_each(|how| _ = p.succeeds("app", how));
    }
    p.write("app/main.dream", &main(&trait_of("Mine"), " {v.last()}"));
    ways.iter().for_each(|how| _ = p.fails("app", how, &["main.dream:", "`last` is ambiguous: `Mine` and `Others` both provide it", "1 error"]));
    p.package("lists", "1.0.0", "", &[("src/lists.dream", "pub fn told(v: Vec<u32>) -> String needs Alloc { \"{4u32.twice()}\" }\n")]);
    p.write("app/dream.toml", "[dependencies]\nbase = { path = \"../base\" }\nlists = { path = \"../lists\" }\nother = { path = \"../other\" }\n");
    p.write("app/main.dream", &format!("use base\n{}", main("", " {4u32.twice()}")));
    p.fails("app", &["check", "main.dream"], &["`u32` has no field or method `twice`", "lists.dream:1", "1 error"]);
}

#[test]
fn a_type_that_a_program_gives_with_a_trait_of_its_own_changes_no_package() {
    let p = Place::new("types-of-its-own");
    p.package("lists", "1.0.0", "", &[("src/lists.dream", "pub trait Wide { type Out }\nimpl Wide for u32 { type Out = u64 }\npub fn wide(x: u32) -> u32.Out { x as u64 * 2 }\n")]);
    p.write("app/dream.toml", "[dependencies]\nlists = { path = \"../lists\" }\n");
    let main = |more: &str| format!("use lists\n\ntrait Mine {{ type Out }}\nimpl Mine for u32 {{ type Out = u8 }}\n{more}\nfn main()\n    needs Out\n{{\n    Out.println(\"{{lists.wide(3_000_000_000)}}\")\n}}\n");
    p.write("app/main.dream", &main(""));
    assert_eq!(p.prints(&["run", "main.dream"]), "6000000000\n");
    let own = "fn mine(x: u32.Out) -> u32.Out { x }\n";
    let shows = |more: &str| main(more).replace("{lists.wide(3_000_000_000)}", "{lists.wide(3_000_000_000)} {mine(200) +% 100}");
    p.write("app/main.dream", &shows(own));
    assert_eq!(p.prints(&["run", "main.dream"]), "6000000000 44\n");
    p.write("app/main.dream", &shows(own).replacen("use lists\n", "use lists\nuse lists.Wide\n", 1));
    p.fails("app", &["check", "main.dream"], &["main.dream:6", "`Out` is ambiguous: `u32` has one from each of `Wide` and `Mine`"]);
}
