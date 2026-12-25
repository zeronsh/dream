mod common;

use common::cases::{Verdict, belongs_to_a_program, cases, repository, summarize};
use std::path::{Path, PathBuf};
use std::process::Command;

const THE_REST: &str = "not checked: `dream check` looks at all of them";

struct Place(PathBuf);

impl Place {
    fn new(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("reached").join(name);
        let _ = std::fs::remove_dir_all(&folder);
        std::fs::create_dir_all(&folder).unwrap();
        Place(folder)
    }
    fn with(name: &str, files: &[(&str, &str)]) -> Place {
        let place = Place::new(name);
        for (path, text) in files {
            let at = place.0.join(path);
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            std::fs::write(at, text).unwrap();
        }
        place
    }
}

#[derive(PartialEq, Eq)]
struct Made {
    program: Option<Vec<u8>>,
    said: String,
}

fn made(from: &Path, args: &[&str], to: &Path, with_everything: bool) -> Made {
    std::fs::create_dir_all(to).unwrap();
    let output = to.join("program");
    let _ = std::fs::remove_file(&output);
    let mut c = Command::new(env!("CARGO_BIN_EXE_dream"));
    c.args(args).args(["--no-cache", "--locked", "-o"]).arg(&output).current_dir(from).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("DREAM_EVERYTHING", if with_everything { "1" } else { "0" });
    let ran = c.output().unwrap();
    let said = String::from_utf8_lossy(&ran.stderr).lines().filter(|l| !l.ends_with(THE_REST)).map(|l| format!("{l}\n")).collect();
    Made { program: ran.status.success().then(|| std::fs::read(&output).unwrap()), said }
}

fn both(from: &Path, args: &[&str], at: &Path) -> (Made, Made) {
    (made(from, args, &at.join("reached"), false), made(from, args, &at.join("all"), true))
}

#[test]
fn a_program_is_the_same_when_all_of_its_modules_are_looked_at() {
    const MODES: [&[&str]; 4] = [&["--debug"], &["--release", "--target=x86_64-linux"], &["--small", "--target=aarch64-linux"], &["--debug", "--target=wasm32-wasi"]];
    let all: Vec<PathBuf> = ["tests/run", "tests/programs", "examples"].into_iter().flat_map(|d| cases(d, "dream", true)).filter(|p| !belongs_to_a_program(p)).collect();
    let place = Place::new("programs");
    summarize("programs of what is reached", &all, |path| {
        let i = all.iter().position(|p| p == path).unwrap();
        let relative = path.strip_prefix(repository()).unwrap().to_str().unwrap();
        let at = place.0.join(i.to_string());
        let (reached, whole) = both(&repository(), &[&["build", relative], MODES[i % MODES.len()]].concat(), &at);
        let _ = std::fs::remove_dir_all(&at);
        if reached.program != whole.program {
            return Verdict::Failed(format!("{relative} {:?}: another program, or none\n{}\n---\n{}", MODES[i % MODES.len()], reached.said, whole.said));
        }
        if reached.said == whole.said { Verdict::Passed } else { Verdict::Failed(format!("{relative}: it says\n{}\n--- instead of\n{}", reached.said, whole.said)) }
    });
}

const WAYS: [(&str, &str, &[(&str, &str)]); 18] = [
    ("an implementation in a module that is only imported", "use shapes.{Square}\nuse areas\nfn main() needs Out { Out.println(\"{Square { side: 3 }.area()}\") }\n", &[
        ("shapes.dream", "pub struct Square { pub side: u32 }\npub trait Area { fn area(self) -> u32 }\n"),
        ("areas.dream", "use shapes.{Square, Area}\nimpl Area for Square { fn area(self) -> u32 { self.side *% self.side } }\n"),
    ]),
    ("a method named by a word of the language", "use words.Word\nfn main() needs Out { Out.println(\"{Word { n: 2 }.is(2)}\") }\n", &[("words.dream", "pub struct Word { pub n: u32 }\nimpl Word {\n    pub fn is(self, n: u32) -> bool { self.n == n }\n    pub fn has(self) -> bool { nowhere() }\n}\n")]),
    ("a variant without its enum", "use colors.pick\nfn main() needs Out { Out.println(\"{match pick() { Red => 1, Green => 2 }}\") }\n", &[("colors.dream", "pub enum Color { Red, Green }\npub fn pick() -> Color { Green }\nenum Never { One(Nowhere) }\n")]),
    ("a function through two modules", "use front.shown\nfn main() needs Out { Out.println(\"{shown()}\") }\n", &[("front.dream", "pub use back.{shown, hidden}\n"), ("back.dream", "pub fn shown() -> u32 { helper() }\npub fn hidden() -> u32 { nowhere() }\nfn helper() -> u32 { 7 }\n")]),
    ("a constant made by a function", "use tables.SQUARES\nfn main() needs Out { Out.println(\"{SQUARES[3]}\") }\n", &[("tables.dream", "pub const SQUARES: [u32; 8] = squares()\ncomptime fn squares() -> [u32; 8] {\n    var out = [0; 8]\n    for i in 0..8 { out[i] = (i *% i) as u32 }\n    out\n}\n")]),
    ("a type with a method nobody asks for", "use lists.List\nfn main() needs Out { var l = List.new()\n    l.add(4)\n    Out.println(\"{l.sum}\") }\n", &[("lists.dream", "pub struct List { pub sum: u32 }\nimpl List {\n    pub fn new() -> List { List { sum: 0 } }\n    pub fn add(mut self, n: u32) { self.sum = self.sum +% n }\n    pub fn never(self) -> Nothing { gone }\n}\n")]),
    ("a promise that a lemma keeps", "use sums.twice\nfn main() needs Out { Out.println(\"{twice(4)}\") }\n", &[("sums.dream", "ghost fn double(n: u32) -> i64 { n as i64 + n as i64 }\npub fn twice(n: u32) -> u32\n    requires n < 1000\n    ensures result as i64 == double(n)\n{\n    n + n\n}\npub fn thrice(n: u32) -> u32 { n + n + n }\n")]),
    ("a macro with braces around its name", "use makers.{answer}\nfn main() needs Out { Out.println(\"{answer! {}}\") }\n", &[("makers.dream", "use std.macros.{Tokens, Code}\npub macro answer(args: Tokens) -> Code { quote { 42 } }\npub macro never(args: Tokens) -> Code { gone }\n")]),
    ("an ordinary module of packages of names", "use net.http.client.get\nfn main() needs Out { Out.println(\"{get()}\") }\n", &[("net/http/client.dream", "pub fn get() -> u32 { 5 }\npub fn put() -> u32 { \"no number\" }\n"), ("net/http.dream", "pub fn other() -> u32 { \"no number\" }\n")]),
    ("a module by its own name", "use net.http\nfn main() needs Out { Out.println(\"{http.get()}\") }\n", &[("net/http.dream", "pub fn get() -> u32 { 6 }\npub fn put() -> u32 { \"no number\" }\n")]),
    ("a derived trait", "use points.Point\nfn main() needs Out { Out.println(\"{Point { x: 1, y: 2 } == Point { x: 1, y: 2 }}\") }\n", &[("points.dream", "@derive(Eq)\npub struct Point { pub x: u32, pub y: u32 }\n@derive(Eq, Display)\npub struct Other { pub p: Point }\n")]),
    ("a macro that lists the items of its module", "use lister.count\nfn one() {}\nfn two() {}\nfn main() needs Out { Out.println(\"{count! {}}\") }\n", &[("lister.dream", "use std.macros.{Tokens, Code, Module}\npub macro count(args: Tokens) -> Code {\n    let n = Module.here().items().len\n    quote { $n }\n}\n")]),
    ("a macro that asks for a module by its name", "use lister.count\nuse others\nfn main() needs Out { Out.println(\"{count! {}}\") }\n", &[("lister.dream", "use std.macros.{Tokens, Code, Module}\npub macro count(args: Tokens) -> Code {\n    let n = match Module.named(\"others\") { Some(m) => m.items().len, None => 100 }\n    quote { $n }\n}\n"), ("others.dream", "pub fn one() {}\npub fn two() {}\n")]),
    ("an import inside of a function", "fn main() needs Out {\n    use net.http.client.get\n    use net.http.{client as c, other}\n    Out.println(\"{get() + c.put() + other()}\")\n}\n", &[("net/http/client.dream", "pub fn get() -> u32 { 5 }\npub fn put() -> u32 { 6 }\npub fn gone() -> u32 { nowhere() }\n"), ("net/http.dream", "pub fn other() -> u32 { 7 }\n")]),
    ("an import inside of a method of another module", "use shapes.Square\nfn main() needs Out { Out.println(\"{Square { side: 3 }.area()}\") }\n", &[
        ("shapes.dream", "pub struct Square { pub side: u32 }\nimpl Square { pub fn area(self) -> u32 { if self.side > 1 { use sums\n return sums.times(self.side) }\n 1 } }\n"),
        ("sums.dream", "pub fn times(n: u32) -> u32 { n *% n }\npub fn gone() -> u32 { nowhere() }\n"),
    ]),
    ("an import in code of a macro that nobody follows", "use makers.asked\nfn main() needs Out { Out.println(\"{asked! {}}\") }\n", &[("makers.dream", "use std.macros.{Tokens, Code}\npub macro asked(args: Tokens) -> Code { quote { { use sums.five\n five() } } }\n"), ("sums.dream", "pub fn five() -> u32 { 5 }\n")]),
    ("an import that only a comment and a text speak of", "// use sums.five\nfn main() needs Out { Out.println(\"use sums.five\") // we use sums\n}\n", &[("sums.dream", "pub fn five() -> u32 { nowhere() }\n")]),
    ("a file whose brackets do not close", "use one\nfn main() needs Out { Out.println(\"1\") }\n", &[("one.dream", "pub fn open() {\n")]),
];

#[test]
fn whatever_leads_to_a_piece_of_a_module_it_is_there() {
    let mut wrong = vec![];
    for (i, (what, main, others)) in WAYS.iter().enumerate() {
        let place = Place::with(&format!("way-{i}"), &[&[("main.dream", *main)], *others].concat());
        let (reached, whole) = both(&place.0, &["build", "main.dream"], &place.0);
        let is_wrong = what.ends_with("nobody follows") || what.ends_with("do not close");
        let is_same = whole.program == reached.program || whole.program.is_none() && !is_wrong;
        let is_built = reached.program.is_some() != is_wrong && (!is_wrong || reached.said == whole.said);
        if !is_same || !is_built {
            wrong.push(format!("{what}\n{}\n--- all of it\n{}", reached.said, whole.said));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n\n"));
}

fn dream(at: &Path, args: &[&str]) -> (bool, String) {
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(at).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env("DREAM_EVERYTHING", "0").output().unwrap();
    (ran.status.success(), String::from_utf8_lossy(&ran.stderr).into_owned())
}

#[test]
fn a_mistake_that_is_not_reached_is_never_silent() {
    const MAIN: &str = "use other.good\nfn main() needs Out { Out.println(\"{good()}\") }\nfn unused() -> u32 { 5 }\n";
    let place = Place::with("mistakes", &[
        ("main.dream", MAIN),
        ("other.dream", "pub fn good() -> u32 { 1 }\npub fn bad() -> u32 { absent() }\nimpl u32 { fn odd(self) -> u32 { gone } }\n"),
        ("alone.dream", "pub fn nobody_imports_this() {}\n"),
    ]);
    let write = |file: &str, text: &str| std::fs::write(place.0.join(file), text).unwrap();
    let build = || dream(&place.0, &["build", "main.dream", "--cache=store", "-o", "program"]);
    let two = format!("note: 2 items in 1 file are not reached from `main` and were {THE_REST}\n");
    for when in ["at first", "when nothing changed"] {
        assert_eq!(build(), (true, two.clone()), "{when}");
    }
    write("main.dream", &MAIN.replace('5', "6"));
    assert_eq!(build(), (true, two.clone()), "after an edit of what is reached");
    write("other.dream", "pub fn good() -> u32 { 1 }\npub fn bad() -> u32 { absent() }\n");
    assert_eq!(build(), (true, format!("note: 1 item in 1 file is not reached from `main` and was {THE_REST}\n")), "after an edit of what is not reached");
    for command in ["check", "test"] {
        let (is_fine, said) = dream(&place.0, &[command, "main.dream", "--cache=store"]);
        assert!(!is_fine && said.contains("`absent`"), "{command}: {said}");
    }
    write("other.dream", "pub fn good() -> u32 { 1 }\n");
    assert_eq!(build(), (true, String::new()), "nothing is left");
}

#[test]
fn the_file_that_is_built_is_looked_at_whole() {
    let other = ("other.dream", "pub fn good() -> u32 { 1 }\npub struct Shape { pub n: u32 }\n");
    let wrong = [
        "fn main() {}\nfn unused() -> u32 { missing() }\n",
        "fn main() {}\nstruct Own { n: Missing }\n",
        "fn main() {}\nstruct Own { n: u32 }\nimpl Own { fn odd(self) -> u32 { self.m } }\n",
        "fn main() {}\nfn needs_more(n: u32) requires n > 3 { _ = n }\nfn unused() { needs_more(1) }\n",
        "fn main() {}\nconst UNUSED: u32 = missing\n",
        "use other.missing\nfn main() {}\n",
        "use other.good\nfn main() {}\nfn unused() -> Shape { Shape { n: good() } }\n",
    ];
    for (i, main) in wrong.into_iter().enumerate() {
        let place = Place::with(&format!("whole-{i}"), &[("main.dream", main), other]);
        let (reached, whole) = both(&place.0, &["build", "main.dream"], &place.0);
        assert!(!whole.said.is_empty() && reached == whole, "{main}{}\n--- all of it\n{}", reached.said, whole.said);
    }
}

#[test]
fn an_error_knows_what_was_not_reached() {
    let other = "use std.macros.{Type, Code}\npub trait Drawn {}\npub comptime fn derive_drawn(t: Type) -> Code { quote { impl Drawn for $t {} } }\npub fn parts() -> u32 { 1 }\npub struct Shape { pub n: u32 }\nimpl Shape { pub fn sides(self) -> u32 { self.n } }\n";
    let wrong = [
        ("use other.{parts, Shape}\nfn main() { _ = part() }\n", "`parts`"),
        ("use other.part\nfn main() { _ = part() }\n", "`parts`"),
        ("use other.Shape\nfn main() { _ = parts() }\n", "other.parts"),
        ("use other.Shape\nfn main() { _ = Shape { n: 1 }.side() }\n", "`sides`"),
        ("use other.Shape\n@derive(Drawn)\nstruct Own { n: u32 }\nfn main() { _ = Own { n: 1 } }\n", "other.Drawn"),
    ];
    for (i, (main, wanted)) in wrong.into_iter().enumerate() {
        let place = Place::with(&format!("hints-{i}"), &[("main.dream", main), ("other.dream", other)]);
        let (reached, whole) = both(&place.0, &["build", "main.dream"], &place.0);
        assert!(reached.program.is_none() && reached.said == whole.said && whole.said.contains(wanted), "{}\n--- all of it\n{}", reached.said, whole.said);
    }
}

#[test]
fn modules_that_nothing_reaches_are_hardly_read() {
    let filler: String = (0..20_000).map(|i| format!("pub fn number_{i}(n: u32) -> u32 {{ n +% {i} }}\n")).collect();
    let place = Place::with("filler", &[("main.dream", "use many.number_7\nfn main() needs Out { Out.println(\"{number_7(1)}\") }\n"), ("many.dream", &filler)]);
    let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "main.dream", "--no-cache", "--time", "-o", "program"]).current_dir(&place.0).env("DREAM_EVERYTHING", "0").output().unwrap();
    let said = String::from_utf8_lossy(&ran.stderr).into_owned();
    let bodies = said.lines().find(|l| l.starts_with("check ")).and_then(|l| l.split_whitespace().nth(3)?.parse::<usize>().ok());
    assert!(ran.status.success() && bodies.is_some_and(|n| n < 10_000), "{said}");
}

#[test]
fn what_is_not_reached_is_only_left_out_where_that_saves_more_than_it_costs() {
    const PARTS: usize = 48;
    const LETTERS: usize = 100_000;
    let parts = |many: usize, letters: usize| -> String { (0..many).map(|i| format!("pub fn part_{i}() -> str {{ \"{}\" }}\n", "x".repeat(letters))).collect() };
    let main = |used: usize, n: usize| {
        let names: Vec<String> = (0..used).map(|i| format!("part_{i}")).collect();
        let sum: Vec<String> = names.iter().map(|n| format!("{n}().len")).collect();
        format!("use many.{{{}}}\nfn main() needs Out {{ Out.println(\"{{{} + {n}}}\") }}\n", names.join(", "), sum.join(" + "))
    };
    let cases = [("in-the-file-of-main", PARTS, LETTERS, 1, false), ("small", PARTS, 10, 1, false), ("large", PARTS, LETTERS, 1, true), ("large-and-reached", PARTS, LETTERS, PARTS, false), ("large-and-mostly-reached", PARTS, LETTERS, PARTS - 10, false)];
    for (name, many, letters, used, is_left_out) in cases {
        let is_one = name == "in-the-file-of-main";
        let main = |n: usize| if is_one { main(used, n).split_once('\n').unwrap().1.to_string() + &parts(many, letters) } else { main(used, n) };
        let place = Place::with(&format!("where-{name}"), &[("main.dream", &main(0)), ("many.dream", &parts(if is_one { 0 } else { many }, letters))]);
        let build = |cache: &str, output: &str| {
            let ran = Command::new(env!("CARGO_BIN_EXE_dream")).args(["build", "main.dream", "--locked", cache, "-o", output]).current_dir(&place.0).env("NO_COLOR", "1").env("DREAM_DIAGNOSTICS", "text").env_remove("DREAM_EVERYTHING").output().unwrap();
            let said = String::from_utf8_lossy(&ran.stderr).into_owned();
            assert!(ran.status.success(), "{name}: {said}");
            assert!(said.contains(THE_REST) == is_left_out, "{name}: {said}");
            std::fs::read(place.0.join(output)).unwrap()
        };
        for n in 0..3 {
            std::fs::write(place.0.join("main.dream"), main(n)).unwrap();
            assert!(build("--cache=store", "program") == build("--no-cache", "clean"), "{name}, edit {n}");
        }
    }
}
