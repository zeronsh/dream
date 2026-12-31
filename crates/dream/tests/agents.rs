use dream_base::json::Json;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const DO_NOT_HOLD: usize = 48;

fn fresh(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("agents").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn dream(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(dir).env_remove("DREAM_DIAGNOSTICS").output().unwrap()
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}
fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn with(name: &str, text: &str) -> PathBuf {
    let dir = fresh(name);
    std::fs::write(dir.join("main.dream"), text).unwrap();
    dir
}

const THREE_PHASES: &str = "fn syntax() {\n    let mut x = missing\n}\n\nfn types() -> u32 {\n    \"text\"\n}\n\nfn ownership(move v: Vec<u32>) -> usize {\n    let w = move v\n    v.len + w.len\n}\n\nfn contract(i: usize) -> usize\n    ensures result > i\n{\n    i\n}\n\nfn main() needs Alloc {\n    types()\n    ownership([1])\n    contract(1)\n}\n";

#[test]
fn errors_of_every_phase_are_reported_at_once() {
    let dir = with("phases", THREE_PHASES);
    let o = dream(&dir, &["check", "main.dream"]);
    let text = stderr(&o);
    let codes: Vec<&str> = text.lines().filter(|l| l.starts_with("main.dream:")).map(|l| l.split(' ').nth(2).unwrap()).collect();
    assert_eq!(codes, ["E0024:", "E0200:", "E0500:", "E0701:"], "{text}");
    assert!(!text.contains("there is no"), "{text}");
}

#[test]
fn a_file_without_main_can_be_checked_whatever_it_declares() {
    let dir = with("without_main", "fn ones() -> Iter<i32> {\n    yield 1\n}\n\nfn twice<T>(f: fn(T) -> T, x: T) -> T {\n    f(f(x))\n}\n\nfn four() -> i32 {\n    twice(|x| x * 2, 1)\n}\n");
    let o = dream(&dir, &["check", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
}

#[test]
fn a_function_is_not_blamed_for_the_error_in_another_one_it_relies_on() {
    let working = "fn least(n: usize) -> usize\n    ensures result <= n\n{\n    n / 2\n}\n\nfn relies(n: usize) -> usize\n    ensures result <= n\n{\n    least(n)\n}\n\nfn wrong(n: usize) -> usize\n    ensures result <= n\n{\n    n\n}\n\nfn main() {\n    relies(3)\n    wrong(3)\n}\n";
    let broken = working.replace("n / 2", "\"half\"").replace("{\n    n\n}", "{\n    n / 1 | 1\n}");
    let dir = with("blame", working);
    for _ in 0..2 {
        assert_eq!(dream(&dir, &["build", "-o", "program", "main.dream"]).status.code(), Some(0));
        let _ = std::fs::remove_file(dir.join("program"));
    }
    std::fs::write(dir.join("main.dream"), broken).unwrap();
    for how in [&["check", "main.dream"][..], &["build", "-o", "program", "main.dream"], &["build", "--no-cache", "-o", "program", "main.dream"]] {
        let text = stderr(&dream(&dir, how));
        let shown: Vec<&str> = text.lines().filter(|l| l.starts_with("main.dream:")).collect();
        assert!(shown.len() == 2 && shown.iter().any(|l| l.contains(":4:5: error E0200")) && shown.iter().any(|l| l.contains("E0701")) && !text.contains("relies"), "{how:?}: {text}");
    }
}

#[test]
fn fixes_are_applied_until_none_is_left() {
    let dir = with(
        "fix",
        "fn find(text: &str) -> usize {\n    let mut n = 0;\n    if text::is_empty() { fail Empty }\n    n = 2\n    n\n}\n\nstruct Empty\n\nfn show(x: usize) { Out.println(\"{x}\") }\n\nfn main() {\n    show(find(\"a\"))\n}\n",
    );
    let text = std::fs::read_to_string(dir.join("main.dream")).unwrap().replace("text::is_empty()", "text.is_empty");
    std::fs::write(dir.join("main.dream"), text).unwrap();
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert!(stdout(&o).contains("main.dream:2: E0024 var n = 0;\n"), "{}", stdout(&o));
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(
        fixed,
        "fn find(text: str) -> usize\n    fails Empty\n{\n    var n = 0;\n    if text.is_empty { fail Empty }\n    n = 2\n    n\n}\n\nstruct Empty\n\nfn show(x: usize) needs Out { Out.println(\"{x}\") }\n\nfn main()\n    needs Out\n    fails Empty\n{\n    show(find(\"a\")?)\n}\n"
    );
    assert_eq!(dream(&dir, &["run", "main.dream"]).stdout, b"2\n");
}

#[test]
fn what_renews_the_kept_state_beside_leaves_the_files_alone() {
    let text = "fn main()\n    needs Out\n{\n    let mut n = 1\n    n += 1\n    Out.println(\"{n}\")\n}\n";
    let dir = with("beside", text);
    let state = std::fs::File::create_new(dir.join("state")).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["fix", "main.dream"]).current_dir(std::env::temp_dir()).env("DREAM_PROJECT_LIES_AT", &dir).env("DREAM_REFRESH", "success").stdin(state).output().unwrap();
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text, "{}{}", stdout(&o), stderr(&o));
    assert_eq!(dream(&dir, &["fix", "main.dream"]).status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text.replace("let mut", "var"));
}

#[test]
fn a_clause_that_names_too_much_leaves_no_wider_promise_behind() {
    let main = "fn main()\n    needs Out, Alloc\n{\n    let text = \"a b\".to_string()\n    var last: Option<str> = None\n    if text.len > 1 {\n        provide Alloc = Arena(1.kib)\n        keep(text.as_str(), mut last)\n    }\n    Out.println(\"{last.is_none()}\")\n}\n";
    for (needs, kept) in [("\n    needs Alloc\n", " from out"), (" ", "")] {
        let keep = |from: &str| format!("fn keep(line: str, mut out: Option<str>{from}){needs}{{\n    if line.len > 2 {{ out = None }}\n}}\n\n{main}");
        let dir = with("wide", &keep(" from line"));
        let o = dream(&dir, &["fix", "main.dream"]);
        assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
        assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), keep(kept));
        assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "true\n");
    }
}

#[test]
fn programs_of_older_versions_are_brought_up_to_date() {
    let shown = "use std.json.{Value, parse}\n\nstruct Record { inner: Option<Value>, name: Option<String> }\n\nfn told(r: Record) -> i64\n    needs Out\n{\n    let inner = r.inner else { return 0 }\n    let name = r.name else {\n        Out.println(\"nobody\")\n        return 1\n    }\n    Out.println(\"{name}\")\n    if inner is Int(n) { n } else { 2 }\n}\n\nstruct Deep { record: Option<Record> }\n\nfn deep(all: [Deep]) -> usize {\n    var n = 0\n    for d in all.iter() {\n        let record = d.record else { continue }\n        let name = record.name else { continue }\n        n += name.len\n    }\n    n\n}\n\nfn sum(all: [Record]) -> i64 {\n    var sum = 0\n    for r in all.iter() {\n        let inner = r.inner else { continue }\n        if inner is Int(n) { sum += n }\n    }\n    sum\n}\n\nfn main()\n    needs Out, Alloc\n{\n    Out.println(\"{sum([])} {deep([])}\")\n    let inner = parse<Value>(\"7\") else { panic(\"no number\") }\n    Out.println(\"{told(Record { inner: Some(inner), name: Some(\"x\") })}\")\n}\n";
    let owned = "fn upper(s: str) -> str\n    needs Alloc\n{\n    s.to_upper()\n}\n\nfn twice(all: [u32]) -> [u32]\n    needs Alloc\n{\n    copied(all)\n}\n\nfn copied(all: [u32]) -> [u32]\n    needs Alloc\n{\n    all.to_vec()\n}\n\nfn main()\n    needs Out, Alloc\n{\n    Out.println(\"{upper(\"q\")} {twice([4]):?}\")\n}\n";
    let card = "use std.shader\nuse std.shader.At\n\n@shader.kernel(4)\nfn moved_by(at: At, s: f32) { let x = s }\n\nfn main()\n    needs Out, Alloc\n{\n    let ready = MovedBy.with(2, 2.5)\n    Out.println(\"{ready.count}\")\n}\n";
    let bound = "fn first<T>(b: [u8]) -> T { b.read(0) }\n\nfn main()\n    needs Out\n{\n    let n: u32 = first([1, 0, 0, 0])\n    Out.println(\"{n}\")\n}\n";
    let programs = [
        ("bound", bound, &["use std.mem.Plain\n", "fn first<T: Plain>(b: [u8]) -> T {"][..], "1\n"),
        ("card", card, &["let ready = moved_by.times(2, 2.5)\n"][..], "2\n"),
        ("shown", shown, &["let Some(inner) = r.inner else { return 0 }", "let Some(name) = r.name else {\n", "let Some(inner) = r.inner else { continue }", "let Some(name) = record.name else { continue }"][..], "0 0\nx\n7\n"),
        ("owned", owned, &["fn upper(s: str) -> String\n", "fn copied(all: [u32]) -> Vec<u32>\n", "fn twice(all: [u32]) -> Vec<u32>\n"], "Q [4]\n"),
    ];
    for (name, text, parts, says) in programs {
        let dir = with(name, text);
        let o = dream(&dir, &["fix", "main.dream"]);
        let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
        assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
        for part in parts {
            assert!(fixed.contains(part), "{part}: {fixed}");
        }
        assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), says);
    }
    let part = "fn first(s: str, plain: bool) -> str\n    needs Alloc\n{\n    if plain { s } else { s.to_upper() }\n}\n\nfn cut(s: str) -> str\n    needs Alloc\n{\n    s.to_upper().trim()\n}\n\nfn main() {}\n";
    let dir = with("part", part);
    assert_ne!(dream(&dir, &["fix", "main.dream"]).status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), part);
}

#[test]
fn a_result_that_is_made_owned_is_taken_back_where_a_caller_does_not_fit() {
    let text = |ret: &str, from: &str, twice: &str| format!("fn upper(s: str) -> {ret}\n    needs Alloc\n{{\n    s.to_upper()\n}}\n\nfn joined(parts: [str]) -> String\n    needs Alloc\n{{\n    parts.join(\", \")\n}}\n\nfn told(n: i32) -> String\n    needs Alloc\n{{\n    if n == 0 {{ return \"none\".to_string() }}\n    match n {{\n        1 => {{\n            let one = \"one\".to_string()\n            one\n        }}\n        _ => if n < 0 {{ \"less\".to_upper() }} else {{ \"more\".to_upper() }}\n    }}\n}}\n\nfn add(mut all: Vec<str> from {from}, s: str)\n    needs Alloc\n{{\n    all.push({twice})\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n    var all: Vec<str> = []\n    add(mut all, \"a\")\n    Out.println(\"{{all:?}} {{joined([\"b\", \"c\"])}} {{told(0)}} {{told(1)}} {{told(-1)}} {{told(2)}}\")\n}}\n");
    let old = |t: String| t.replace("(parts: [str]) -> String", "(parts: [str]) -> str").replace("(n: i32) -> String", "(n: i32) -> str");
    let dir = with("fits", &old(text("str", "s", "s")));
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text("String", "s", "s"));
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "[\"a\"] b, c none one LESS MORE\n");
    let dir = with("fits_not", &old(text("str", "Alloc", "upper(s)")));
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_ne!(o.status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text("str", "Alloc", "upper(s)"), "{}{}", stdout(&o), stderr(&o));
    assert!(stdout(&o).contains("E0504 taken back, its caller at main.dream:29 ") && stderr(&o).contains("write `-> String`") && !stderr(&o).contains("repairs"), "{}{}", stdout(&o), stderr(&o));
}

#[test]
fn a_bound_is_only_asked_for_where_all_callers_fit() {
    let text = |bound: &str, given: &str| format!("struct Ui<M> {{ items: Vec<M> = [] }}\n\nimpl<M: Clone{bound}> Ui<M> {{\n    fn arena(mut self, inside: fn(mut Ui<M>))\n        needs Alloc\n    {{\n        provide Alloc = Arena(4096)\n        var part: Ui<M> = Ui {{}}\n        for item in self.items {{ part.items.push(item.clone()) }}\n        inside(mut part)\n    }}\n}}\n\nfn main()\n    needs Out, Alloc\n{{\n    var ui = Ui {{ items: [{given}] }}\n    ui.arena() |mut part| {{ Out.println(\"{{part.items:?}}\") }}\n}}\n");
    for (given, bound) in [("1u32", " + Owned"), ("\"a\"", "")] {
        let dir = with("bound", &text("", given));
        assert_eq!(stderr(&dream(&dir, &["check", "main.dream"])).contains("repairs"), !bound.is_empty());
        let o = dream(&dir, &["fix", "main.dream"]);
        assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text(bound, given), "{}{}", stdout(&o), stderr(&o));
        assert!(!stdout(&o).contains("taken back"), "{}{}", stdout(&o), stderr(&o));
    }
    let main = "fn length(s: str) -> usize { s.len }\n\nfn main()\n    needs Out, Alloc\n{\n    var all: Vec<move fn() -> usize> = []\n    keep(mut all, \"one\", \"three\", length)\n    Out.println(\"{all[1]()}\")\n}\n";
    let keep = |from: &str| format!("fn keep<T: Copy>(mut all: Vec<move fn() -> usize>{from}, x: T, y: T, f: static fn(T) -> usize)\n    needs Alloc\n{{\n    all.push(move || f(x))\n    all.push(move || f(y))\n}}\n\n{main}");
    let dir = with("two_views", &keep(""));
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), keep(" from (x, y)"), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "5\n");
}

struct Mistake {
    code: String,
    msg: String,
    is_error: bool,
    at: std::ops::Range<usize>,
    fix: Vec<(std::ops::Range<usize>, String)>,
}

impl Mistake {
    fn moved(&self, at: usize) -> usize {
        self.fix.iter().filter(|f| f.0.start < at || f.0.end <= at && f.0.start != f.0.end).fold(at, |to, (place, new)| (to + new.len()).saturating_sub(place.end.min(at) - place.start))
    }
    fn touches(&self, other: &Mistake) -> bool {
        self.fix.iter().any(|(place, new)| {
            let from = self.moved(place.start);
            other.at.start <= from + new.len() && from <= other.at.end
        })
    }
    fn hides_others(&self) -> bool {
        ["E00", "E01"].iter().any(|c| self.code.starts_with(c))
    }
}

fn mistakes(dir: &Path, name: &str) -> Vec<Mistake> {
    let o = Command::new(env!("CARGO_BIN_EXE_dream")).args(["check", "--no-cache", name]).current_dir(dir).env("DREAM_DIAGNOSTICS", "json").output().unwrap();
    let text = |j: &Json, name: &str| j.get(name).text().unwrap_or("").to_owned();
    stderr(&o).lines().filter_map(|l| Json::parse(l).ok()).filter(|j| j.get("code").text().is_some()).map(|j| {
        let place = |f: &Json| f.at("location.start").index().unwrap() as usize..f.at("location.end").index().unwrap() as usize;
        let is_here = j.get("fix").list().iter().all(|f| Path::new(f.at("location.file").text().unwrap()).ends_with(name));
        let fix = j.get("fix").list().iter().filter(|_| is_here).map(|f| (place(f), text(f, "replacement"))).collect();
        let at = if j.get("location").is_null() { 0..0 } else { place(&j) };
        Mistake { at, code: text(&j, "code"), msg: text(&j, "message"), is_error: j.get("severity").text() == Some("error"), fix }
    }).collect()
}

fn repaired(text: &str, mistake: &Mistake) -> String {
    let (mut out, mut from, mut fix) = (String::new(), 0, mistake.fix.iter().collect::<Vec<_>>());
    fix.sort_by_key(|f| (f.0.start, f.0.end));
    for (place, new) in fix {
        out += &text[from..place.start];
        out += new;
        from = place.end;
    }
    out + &text[from..]
}

fn new_ones<'a>(before: &[&Mistake], now: &'a [Mistake]) -> Vec<&'a Mistake> {
    let mut left: Vec<(&str, &str)> = before.iter().map(|m| (&*m.code, &*m.msg)).collect();
    let is_new = |m: &&Mistake| match left.iter().position(|l| *l == (&*m.code, &*m.msg)) {
        Some(i) => {
            left.swap_remove(i);
            false
        }
        None => m.is_error,
    };
    now.iter().filter(is_new).collect()
}

fn programs_below(dir: &Path, all: &mut Vec<PathBuf>) {
    for path in std::fs::read_dir(dir).unwrap().map(|e| e.unwrap().path()) {
        if path.is_dir() {
            programs_below(&path, all);
        } else if path.extension().is_some_and(|e| e == "dream") {
            all.push(path);
        }
    }
}

#[test]
fn a_fix_that_does_not_hold_is_taken_back_and_the_others_stay() {
    let count = |n: usize| format!("fn count{n}(xs: [u32]) -> usize {{\n    let mut n = 0\n    for x in xs {{ if x > {n} {{ n += 1 }} }}\n    n\n}}\n\n");
    let counts = (0..12).map(count).collect::<String>();
    let keep = "struct Shelf { shown: str }\n\nfn keep(mut into: Shelf, text: str) { into.shown = text }\n\n";
    let main = "fn main()\n    needs Out, Alloc\n{\n    var shelf = Shelf { shown: \"none\" }\n    {\n        let own: String = \"made {count0([1, 2])}\"\n        keep(mut shelf, own)\n    }\n    Out.println(shelf.shown)\n}\n";
    let text = format!("{counts}{keep}{main}");
    let dir = with("held", &text);
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(1), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(fixed, text.replace("let mut n", "var n"), "{}", stdout(&o));
    let told = stdout(&o);
    assert!(told.lines().count() == 13 && told.contains("E0505 taken back, its caller at main.dream:") && !told.contains("nothing to repair"), "{told}");
    assert!(stderr(&o).contains("error E0505") && !stderr(&o).contains("fix:"), "{}", stderr(&o));

    let text = "test \"a\" {\n    let r: Result<u32, Bad> = Ok(1)\n    expect r is Err(_) == 3 < 7\n}\n\nstruct Bad\n\nfn main() {}\n";
    let dir = with("held_nothing", text);
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), text, "{}{}", stdout(&o), stderr(&o));
}

#[test]
fn what_an_address_stores_is_written_into_the_types_it_has() {
    let keep = "fn keep(mut into: Option<str>, text: str) { into = Some(text) }\n";
    let main = "    var kept: Option<str> = None\n    CALL(mut kept, \"a\")\n    Out.println(\"{kept:?}\")\n}\n";
    let programs = [
        ("let", format!("{keep}fn main() needs Out {{\n    let f: static fn(mut Option<str>, str) = keep\n{}", main.replace("CALL", "f")), "let f: static fn(mut a: Option<str> from b, b: str) = keep"),
        ("param", format!("{keep}fn main() needs Out {{ run(keep) }}\nfn run(f: static fn(mut to: Option<str>, text: str)) needs Out {{\n{}", main.replace("CALL", "f")), "fn run(f: static fn(mut to: Option<str> from text, text: str)) needs Out {"),
        ("field", format!("{keep}struct Has {{ act: static fn(mut Option<str>, str) }}\nfn main() needs Out {{\n    let h = Has {{ act: keep }}\n{}", main.replace("CALL", "(h.act)")), "struct Has { act: static fn(mut a: Option<str> from b, b: str) }"),
    ];
    for (name, text, right) in programs {
        let dir = with(&format!("address_{name}"), &text);
        let o = dream(&dir, &["fix", "main.dream"]);
        let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
        assert!(o.status.success() && fixed.contains(right) && fixed.contains("fn keep(mut into: Option<str> from text, text: str)"), "{}{}{fixed}", stdout(&o), stderr(&o));
        assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "Some(\"a\")\n");
        std::fs::write(dir.join("main.dream"), &text).unwrap();
        let again = dream(&dir, &["fix", "main.dream"]);
        let read = std::fs::read_to_string(dir.join("main.dream")).unwrap();
        assert!(again.status.success() && read == fixed, "after a check of the repaired program: {}{}{read}", stdout(&again), stderr(&again));
    }
}

#[test]
fn a_type_of_the_same_name_in_another_module_is_not_offered() {
    let dir = with("same_name", "struct Ring { kept: Vec<u32> = [] }\n\nfn main() {\n    var r = Ring {}\n    r.push(1)\n}\n");
    std::fs::write(dir.join("ring.dream"), "pub struct Ring<T> { all: Vec<T> = [] }\n\nimpl<T> Ring<T> {\n    pub fn push(mut self, move item: T) needs Alloc { self.all.push(item) }\n}\n").unwrap();
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(told.contains("the `Ring` of the module `ring` has one, which is another type: `ring.Ring`") && !told.contains("fix:"), "{told}");
}

fn starts_of_functions(text: &str) -> Vec<usize> {
    let (mut starts, mut at, mut in_head) = (vec![], 0, false);
    for line in text.split_inclusive('\n') {
        let inside = line.strip_prefix("    ").unwrap_or(line);
        let is_first = inside.strip_prefix("pub ").unwrap_or(inside).starts_with("fn ");
        let may_open = is_first || inside.starts_with([')', '{']);
        in_head |= is_first;
        if in_head && may_open && line.trim_end().ends_with('{') {
            starts.push(at + line.trim_end().len());
        }
        in_head &= !(may_open && line.contains(['{', '}'])) && !line.starts_with('}') && !line.trim().is_empty();
        at += line.len();
    }
    starts
}

#[test]
fn one_mistake_in_a_right_program_is_told_once() {
    let run = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    let mut programs: Vec<PathBuf> = std::fs::read_dir(run).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream")).collect();
    programs.sort();
    let dir = fresh("one_mistake");
    let (next, wrong, tried) = (AtomicUsize::new(0), Mutex::new(vec![]), AtomicUsize::new(0));
    let break_one = |i: usize, p: &Path| {
        let (name, text) = (p.file_name().unwrap().to_str().unwrap(), std::fs::read_to_string(p).unwrap());
        let starts = starts_of_functions(&text);
        let Some(at) = starts.get(i % starts.len().max(1)) else { return };
        std::fs::write(dir.join(name), format!("{} missing_here();{}", &text[..*at], &text[*at..])).unwrap();
        let errors: Vec<Mistake> = mistakes(&dir, name).into_iter().filter(|m| m.is_error).collect();
        tried.fetch_add(1, Ordering::Relaxed);
        if errors.len() != 1 || !errors[0].msg.contains("missing_here") {
            wrong.lock().unwrap().push(format!("{name} at {at}: {:?}", errors.iter().map(|m| format!("{}: {}", m.code, m.msg)).collect::<Vec<_>>()));
        }
    };
    std::thread::scope(|s| {
        for _ in 0..dream_base::par::threads() {
            s.spawn(|| {
                while let Some((i, p)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, programs.get(i)?))) {
                    break_one(i, p);
                }
            });
        }
    });
    let mut wrong = wrong.into_inner().unwrap();
    wrong.sort();
    let tried = tried.into_inner();
    assert!(wrong.is_empty(), "{} of {tried}:\n{}", wrong.len(), wrong.join("\n"));
    assert!(tried > 500, "{tried}");
}

#[test]
fn what_is_offered_as_a_fix_is_one() {
    const MOST_STEPS: usize = 8;
    let fail = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fail");
    let mut programs = vec![];
    programs_below(&fail, &mut programs);
    programs.retain(|p| std::fs::read_to_string(p.with_extension("expect")).is_ok_and(|t| t.contains("= try: ")));
    programs.sort();
    let (next, wrong, tried) = (AtomicUsize::new(0), Mutex::new(vec![]), AtomicUsize::new(0));
    let try_all = |p: &Path| {
        let shown = p.strip_prefix(&fail).unwrap().with_extension("").display().to_string();
        let name = p.file_name().unwrap().to_str().unwrap();
        let text = std::fs::read_to_string(p).unwrap();
        let dir = fresh(&format!("offered_{}", shown.replace(['/', '\\'], "_")));
        let beside: Vec<PathBuf> = if p.parent().unwrap().file_name() == fail.file_name() { vec![p.into()] } else { std::fs::read_dir(p.parent().unwrap()).unwrap().map(|e| e.unwrap().path()).filter(|p| p.is_file()).collect() };
        beside.iter().for_each(|f| _ = std::fs::copy(f, dir.join(f.file_name().unwrap())).unwrap());
        let first = mistakes(&dir, name);
        for m in first.iter().filter(|m| !m.fix.is_empty()) {
            tried.fetch_add(1, Ordering::Relaxed);
            let others: Vec<&Mistake> = first.iter().filter(|x| !std::ptr::eq(*x, m)).collect();
            let (mut before, mut last, mut steps) = (text.clone(), m, 0);
            let mut met: Vec<Vec<Mistake>> = vec![];
            let problem = loop {
                before = repaired(&before, last);
                std::fs::write(dir.join(name), &before).unwrap();
                let now = mistakes(&dir, name);
                let like = |x: &Mistake| (&*x.code, &*x.msg) == (&*m.code, &*m.msg);
                if steps == 0 && now.iter().filter(|x| like(x)).count() > others.iter().filter(|x| like(x)).count() && now.iter().any(|x| like(x) && x.at.start.abs_diff(m.moved(m.at.start)) <= m.fix.iter().map(|f| f.1.len()).sum()) {
                    break Some("it stays".to_owned());
                }
                steps += 1;
                let new = new_ones(&others, &now);
                match new.iter().find(|n| !n.fix.is_empty()) {
                    Some(n) if steps < MOST_STEPS => {
                        let at = now.iter().position(|x| std::ptr::eq(x, *n)).unwrap();
                        met.push(now);
                        last = &met.last().unwrap()[at];
                    }
                    _ => break new.iter().find(|n| !last.hides_others() || last.touches(n)).map(|n| format!("{}: {}", n.code, n.msg)),
                }
            };
            wrong.lock().unwrap().extend(problem.map(|new| format!("{shown}: {}: {}\n    {new}", m.code, m.msg)));
            std::fs::write(dir.join(name), &text).unwrap();
        }
    };
    std::thread::scope(|s| {
        for _ in 0..dream_base::par::threads() {
            s.spawn(|| {
                while let Some(p) = programs.get(next.fetch_add(1, Ordering::Relaxed)) {
                    try_all(p);
                }
            });
        }
    });
    let mut wrong = wrong.into_inner().unwrap();
    wrong.sort();
    let tried = tried.into_inner();
    assert!(tried > 500, "{tried}");
    assert!(wrong.len() == DO_NOT_HOLD, "{} of {tried} fixes that are offered bring another error or do not help, {DO_NOT_HOLD} are known; this number only goes down:\n{}", wrong.len(), wrong.join("\n"));
}

#[test]
fn what_is_repaired_leaves_no_error_of_another_kind() {
    let fail = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fail");
    let expected = |p: &std::path::Path| std::fs::read_to_string(p.with_extension("expect")).unwrap_or_default();
    let is_about_views = |text: &str| text.contains("= try: ") && ["E0502", "E0503", "E0504", "E0505", "E0520"].iter().any(|c| text.contains(&format!("error[{c}]")));
    let programs: Vec<_> = std::fs::read_dir(fail).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "dream") && is_about_views(&expected(p))).collect();
    let codes = |text: &str| -> std::collections::BTreeSet<String> { text.split("error E").skip(1).map(|rest| rest[..4].to_owned()).collect() };
    assert!(programs.len() > 50);
    let (next, wrong) = (std::sync::atomic::AtomicUsize::new(0), std::sync::Mutex::new(vec![]));
    std::thread::scope(|s| {
        for _ in 0..dream_base::par::threads() {
            s.spawn(|| {
                while let Some(p) = programs.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                    let name = p.file_stem().unwrap().to_str().unwrap();
                    let dir = with(&format!("repaired_{name}"), &std::fs::read_to_string(p).unwrap());
                    let before = codes(&stderr(&dream(&dir, &["check", "main.dream"])));
                    dream(&dir, &["fix", "main.dream"]);
                    let after = stderr(&dream(&dir, &["check", "main.dream"]));
                    let new: Vec<String> = codes(&after).into_iter().filter(|c| !before.contains(c) && !c.starts_with("05")).collect();
                    if !new.is_empty() {
                        wrong.lock().unwrap().push(format!("{name}: {new:?}\n{after}"));
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_signature_is_told_where_its_views_come_from() {
    let dir = with(
        "from",
        "fn cut(line: str, mut out: Vec<str>)\n    needs Alloc\n{\n    let (a, b) = line.split_once(\",\") else { (line, \"\") }\n    out.push(a)\n    out.push(b)\n}\n\nstruct Two { a: str, b: str }\n\nimpl Two {\n    fn fill(self, more: str, mark: str, mut out: Vec<str> from (more, mark))\n        needs Alloc\n    {\n        out.push(self.a)\n        out.push(more)\n    }\n}\n\nfn pick(a: str, b: str) -> str from b { a }\n\nfn main()\n    needs Alloc, Out\n{\n    var out: Vec<str> = []\n    cut(\"x,y\", mut out)\n    Two { a: \"a\", b: \"b\" }.fill(\"c\", \"d\", mut out)\n    out.push(pick(\"p\", \"q\"))\n    Out.println(\"{out:?}\")\n}\n",
    );
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in ["fn cut(line: str, mut out: Vec<str> from line)\n", "fn fill(self, more: str, mark: str, mut out: Vec<str> from (self, more))\n", "fn pick(a: str, b: str) -> str from a { a }\n"] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "[\"x\", \"y\", \"a\", \"c\", \"p\"]\n");
}

#[test]
fn a_callback_that_shows_nothing_of_what_it_is_handed_is_told_so_in_its_type() {
    let text = "use std.alloc.Heap\n\nstruct Named<T, U> { give: move fn(view T) -> U }\n\nfn made(t: str, n: u64) -> String needs Alloc { \"<{t} {n}>\" }\n\nfn first<T: Clone, U>(l: [T], w: Named<T, U>) -> U needs Alloc {\n    let x = l[0].clone()\n    (w.give)(x)\n}\n\nfn once<T: Clone, U>(l: [T], f: fn(view T) -> U) -> U needs Alloc {\n    let x = l[0].clone()\n    f(x)\n}\n\nfn work(y: str) needs Alloc, Out {\n    let r = {\n        let l = [made(y, 1), made(y, 2)]\n        let c: move fn(view String) -> str = move |b| if b.len > 2 { y } else { \"k\" }\n        first(l, Named { give: move c })\n    }\n    let s = {\n        let l = [made(y, 3)]\n        once(l, |b| if b.len > 9 { y } else { \"k\" })\n    }\n    Out.println(\"{r} {s}\")\n}\n\nfn main() needs Alloc, Out {\n    provide Alloc = Heap {}\n    work(\"why\")\n}\n";
    let dir = with("silent", text);
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(told.contains("the type can say so: `move fn(a: view T) -> U from ()`"), "{told}");
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in ["{ give: move fn(view T) -> U from () }", "let c: move fn(view String) -> str from () = move |b|"] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "why k\n");
    let wrong = text.replacen("{ y }", "{ b[1..] }", 1);
    let dir = with("silent_and_wrong", &wrong);
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(!told.contains("the type can say so") && !told.contains("repairs"), "{told}");
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_ne!(o.status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), wrong, "{}{}", stdout(&o), stderr(&o));
}

#[test]
fn a_type_is_only_told_to_say_from_nothing_where_all_that_is_given_fits() {
    let program = |kept: &str, given: &str| format!("struct Keeps<T, U> {{ g: move fn(view T) -> U }}\n\n{kept}\n\nfn wrapped(move f: move fn(view String) -> str) -> Keeps<String, str> {{ Keeps {{ g: move f }} }}\n\nfn main() needs Out, Alloc {{\n    let s = {{\n        let l = \"ab{{1}}\".to_string()\n        {given}\n    }}\n    Out.println(s)\n}}\n");
    let field = "fn kept<T, U>(l: view T, k: Keeps<T, U>) -> U { (k.g)(l) }";
    let list = "fn kept<T, U>(l: view T, k: [move fn(view T) -> U]) -> U { (k[0])(l) }";
    let ways = [(field, "kept(l, Keeps { g: move |b| GIVEN })", true), (field, "kept(l, wrapped(move |b| GIVEN))", true), (field, "let c: move fn(view String) -> str = move |b| GIVEN\n        let k = Keeps { g: move c }\n        kept(l, k)", true), (list, "kept(l, [move |b| GIVEN])", false)];
    for (i, (kept, way, ends_well)) in ways.into_iter().enumerate() {
        for (what, fits) in [("\"x\"", ends_well), ("b[..]", false)] {
            let text = program(kept, &way.replace("GIVEN", what));
            let dir = with(&format!("only_where_it_fits_{i}_{fits}"), &text);
            let told = stderr(&dream(&dir, &["check", "main.dream"]));
            assert_eq!([told.contains("the type can say so"), told.contains("repairs 1")], [fits; 2], "{told}");
            let o = dream(&dir, &["fix", "main.dream"]);
            assert_eq!(o.status.success(), fits, "{}{}", stdout(&o), stderr(&o));
            assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap() == text, !fits, "{}{}", stdout(&o), stderr(&o));
        }
    }
    let by_value = |from: &str| format!("fn kept<T, U>(l: T, k: [move fn(view T) -> U]) -> U{from} {{ (k[0])(l) }}\n\nfn main() needs Out, Alloc {{\n    let s = kept(\"ab\".to_string(), [move |b| b[..]])\n    Out.println(s)\n}}\n");
    let dir = with("says_both", &by_value(""));
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), by_value(" from (l, k)"), "{}{}", stdout(&o), stderr(&o));
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "ab\n");
}

#[test]
fn a_clause_or_a_move_that_is_missing_is_written_once_and_where_it_counts() {
    let dir = with("clauses", "use std.alloc.Heap\n\nstruct Odd {}\n\nstruct Kept { give: move fn(u32) -> u32 }\n\nfn show(n: u32) needs (Alloc, Out) { let s = \"a{n}\".to_string(); Out.println(s) }\n\nfn show_all(n: u32) needs [Alloc], Out { show(n); let s = \"b{n}\".to_string(); Out.println(s) }\n\nfn count(n: u32) -> move fn() -> u32 needs Alloc { let s = \"a{n}\".to_string(); let l = s.len as u32; move || l }\n\nfn double(n: u32) -> move fn() -> u32 { let s = \"a{n}\".to_string(); let l = s.len as u32; Out.println(s); move || l }\n\nfn checked(n: u32) -> move fn() -> u32 { if n == 0 { fail Odd {} }; move || n }\n\nfn hold(move give: move fn(u32) -> u32) -> Kept { Kept { give } }\n\nfn main() needs Out, Alloc {\n    provide Alloc = Heap {}\n    show_all(1)\n    let next = |x: u32| x + 1\n    let k = hold(next)\n    let c = checked(3) else { return }\n    Out.println(\"{(k.give)(4)} {count(10)()} {double(7)()} {c()}\")\n}\n");
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in [
        "fn show(n: u32) needs Alloc, Out {",
        "fn show_all(n: u32) needs Alloc, Out {",
        "fn count(n: u32) -> (move fn() -> u32) needs Alloc {",
        "fn double(n: u32) -> (move fn() -> u32) needs Alloc, Out {",
        "fn checked(n: u32) -> (move fn() -> u32) fails Odd needs Alloc {",
        "let next = move |x: u32| x + 1\n    let k = hold(next)\n",
    ] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "a1\nb1\na7\n5 3 2 3\n");
}

#[test]
fn what_holds_a_closure_that_runs_once_is_handed_over_where_nobody_needs_it_afterwards() {
    let once = "Some(move || eats(move x))";
    let right = format!(
        "use std.alloc.Heap\n\nstruct Has<F> {{ f: F, n: usize }}\n\nfn eats(move s: String) -> usize {{ s.len }}\n\nfn asked(move x: String) -> usize needs Alloc {{ let o = {once}; if o is Some(f) {{ f() }} else {{ 0 }} }}\n\nfn each(move x: String) -> usize needs Alloc {{ let l = [move || eats(move x)]; var n = 0; for f in l {{ n += f() }}; n }}\n\nfn matched(move x: String) -> usize needs Alloc {{ let o = {once}; match o {{ Some(f) => f(), None => 0 }} }}\n\nfn opened(move x: String) -> usize needs Alloc {{ let h = Has {{ f: move || eats(move x), n: 1 }}; let Has {{ f, n }} = h; f() + n }}\n\nfn or_not(move x: String) -> usize needs Alloc {{ let o = {once}; let Some(f) = o else {{ return 0 }}; f() }}\n\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    let all = [asked(\"a{{1}}\"), each(\"bc{{1}}\"), matched(\"def{{1}}\"), opened(\"g{{1}}\"), or_not(\"hijkl{{1}}\")]\n    Out.println(\"{{all:?}}\")\n}}\n"
    );
    let dir = with("used_up", &right);
    assert_eq!(stderr(&dream(&dir, &["check", "main.dream"])).matches(" error E0506").count(), 5);
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in ["if move o is Some(f) {", "for f in move l {", "match move o {", "let Has { f, n } = move h;", "let Some(f) = move o else {"] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "[2, 3, 4, 3, 6]\n");
    let wrong = format!(
        "fn eats(move s: String) -> usize {{ s.len }}\n\nfn later(move x: String) -> usize needs Alloc {{ let o = {once}; let n = if o is Some(f) {{ f() }} else {{ 0 }}; if o is Some(_) {{ n }} else {{ 0 }} }}\n\nfn turns(move x: String) -> usize needs Alloc {{ let o = {once}; var n = 0; for i in 0..2usize {{ if o is Some(f) {{ n += f() }} }}; n }}\n\nfn runs(move x: String) -> usize needs Alloc {{ let o = {once}; if o is Some(f) {{ f() + f() }} else {{ 0 }} }}\n\nfn main() {{}}\n"
    );
    let dir = with("needed_later", &wrong);
    assert!(stderr(&dream(&dir, &["check", "main.dream"])).contains("error E0506"));
    assert_ne!(dream(&dir, &["fix", "main.dream"]).status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), wrong);
}

#[test]
fn a_bound_is_asked_for_once_and_added_up_to_the_last_caller() {
    let dir = with("asked_once", "fn sorted<T: Ord + Copy>(mut keys: [T] from scratch, mut scratch: [T], least: T) {\n    var turn = 0\n    while turn < 2 {\n        var i = 0\n        while i < keys.len && i < scratch.len { scratch[i] = keys[i]; i += 1 }\n        i = 0\n        while i < keys.len && i < scratch.len { keys[i] = if scratch[i] < least { least } else { scratch[i] }; i += 1 }\n        turn += 1\n    }\n    keys.sort()\n}\nfn twice<K: Ord + Copy, U>(mut keys: [K], mut scratch: [K], least: K, u: U) { sorted(mut keys, mut scratch, least); sorted(mut keys, mut scratch, least) }\nstruct By<K> { k: K }\nimpl<K: Ord + Copy> By<K> {\n    fn thrice(self, mut keys: [K], mut scratch: [K]) { twice(mut keys, mut scratch, self.k, 1u32) }\n}\nfn all<A: Ord + Copy>(mut keys: [A], mut scratch: [A], least: A) { By { k: least }.thrice(mut keys, mut scratch) }\nfn main() needs Out {\n    var c = [3, 1, 2]\n    var d = [0, 0, 0]\n    all(mut c, mut d, 2)\n    Out.println(\"{c:?}\")\n}\n");
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert_eq!(told.matches(" error E").count(), 2, "{told}");
    assert!(told.contains("2 more errors here with the same cause"), "{told}");
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in ["fn sorted<T: Ord + Copy + Owned>(", "fn twice<K: Ord + Copy + Owned, U>(", "impl<K: Ord + Copy + Owned> By<K>", "struct By<K> {", "fn all<A: Ord + Copy + Owned>("] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    assert_eq!(stdout(&dream(&dir, &["run", "main.dream"])), "[2, 2, 3]\n");
}

#[test]
fn a_bound_is_not_offered_where_it_refuses_a_type_that_is_meant() {
    let text = |held: &str| format!("trait Ranked: Copy {{\n    fn rank(self) -> i32\n}}\n\nstruct Shared {{ names: {held}, s: i32 }}\n\nimpl Ranked for Shared {{\n    fn rank(self) -> i32 {{ self.s }}\n}}\n\nfn sorted<A: Ranked>(mut keys: [A] from scratch, mut scratch: [A], least: A) {{\n    var turn = 0\n    while turn < 2 {{\n        for i in 0..keys.len {{ if i < scratch.len {{ scratch[i] = keys[i] }} }}\n        for i in 0..keys.len {{ if i < scratch.len {{ keys[i] = if scratch[i].rank() < least.rank() {{ least }} else {{ scratch[i] }} }} }}\n        turn += 1\n    }}\n}}\n\nfn twice<A: Ranked>(mut keys: [A], mut scratch: [A], least: A) {{\n    sorted(mut keys, mut scratch, least)\n}}\n\nfn main() {{}}\n");
    let dir = with("lent", &text("view Vec<i32>"));
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(told.contains("the bound `Owned` would refuse `Shared`, which implements `Ranked` and borrows") && !told.contains("+ Owned"), "{told}");
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    assert!(fixed.contains("fn sorted<A: Ranked>(mut keys: [A] from (scratch, least)") && !fixed.contains("Owned"), "{fixed}");
    let dir = with("own", &text("i32"));
    assert_eq!(dream(&dir, &["fix", "main.dream"]).status.code(), Some(0));
    assert!(std::fs::read_to_string(dir.join("main.dream")).unwrap().contains("fn twice<A: Ranked + Owned>("));
    let before = text("i32").replace("fn twice", "pub fn twice").replace("trait", "pub trait").replace("fn main() {}\n", "");
    let dir = with("open", &before);
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_ne!(o.status.code(), Some(0));
    assert!(fixed.contains("\nfn sorted<A: Ranked>(mut keys: [A] from scratch, ") && fixed.contains("pub fn twice<A: Ranked>(") && stdout(&o).contains("E0505 taken back, its caller at main.dream:"), "{}{}{fixed}", stdout(&o), stderr(&o));
    let dir = with("open_owned", &before.replace("fn sorted<A: Ranked>", "fn sorted<A: Ranked + Owned>"));
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(told.contains("`twice` is public: `A: Owned` would also refuse types of other packages that borrow"), "{told}");
}

#[test]
fn loops_that_count_are_repaired_whatever_they_run_over() {
    let dir = with(
        "count",
        "struct Row { cells: Vec<i64> }\n\nfn odd() -> Iter<i64> {\n    yield 1\n    yield 3\n}\n\nfn made() -> Vec<i64>\n    needs Alloc\n{\n    [7, 8]\n}\n\nfn over(xs: [i64], move it: Iter<i64>)\n    needs Out\n{\n    for i, x in xs { Out.print(\"a{i}{x} \") }\n    for i, x in it { Out.print(\"b{i}{x} \") }\n}\n\nfn main()\n    needs Out, Alloc\n{\n    let v: Vec<i64> = [5, 6]\n    let row = Row { cells: [4] }\n    over(v, odd())\n    for i, x in v { Out.print(\"c{i}{x} \") }\n    for i, x in row.cells { Out.print(\"d{i}{x} \") }\n    for i, x in v[1..] { Out.print(\"e{i}{x} \") }\n    for i, x in odd() { Out.print(\"f{i}{x} \") }\n    for i, x in made() { Out.print(\"g{i}{x} \") }\n    for i, x in 8..10 { Out.print(\"h{i}{x} \") }\n    for i, x in v.rev() { Out.print(\"i{i}{x} \") }\n    for i, x in v.iter().enumerate() { Out.print(\"j{i}{x} \") }\n    for i, x in [2, 3] { Out.print(\"k{i}{x} \") }\n    var m: Map<i64, i64> = {}\n    m.insert(1, 2)\n    for k, x in m { Out.print(\"l{k}{x} \") }\n}\n",
    );
    let o = dream(&dir, &["fix", "main.dream"]);
    let fixed = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert_eq!(o.status.code(), Some(0), "{}{}{fixed}", stdout(&o), stderr(&o));
    for part in ["(i, x) in xs.iter().enumerate()", "(i, x) in row.cells.iter().enumerate()", "(i, x) in odd().enumerate()", "(i, x) in made().iter().enumerate()", "(k, x) in m {"] {
        assert!(fixed.contains(part), "{part}: {fixed}");
    }
    let o = dream(&dir, &["run", "main.dream"]);
    assert_eq!(stdout(&o), "a05 a16 b01 b13 c05 c16 d04 e06 f01 f13 g07 g18 h08 h19 i06 i15 j05 j16 k02 k13 l12 ", "{}", stderr(&o));
}

#[test]
fn piped_messages_are_brief_and_repeated_ones_are_joined() {
    let dir = with("brief", "fn main() {\n    let mut a = 1\n    let mut a = 2\n}\n");
    let o = dream(&dir, &["check", "main.dream"]);
    assert_eq!(
        stderr(&o),
        "main.dream:2:5: error E0024: a variable that changes is declared with `var a`\n    let mut a = 1\n  fix: var a = 1\n  also at 3:5\n2 errors; `dream fix` repairs 2; `dream explain E0024` tells more\n"
    );
    assert!(stderr(&dream(&dir, &["check", "--diagnostics=text", "main.dream"])).contains("2 |     let mut a = 1\n"));
}

#[test]
fn joined_messages_name_the_file_when_it_is_another_one() {
    let dir = with("brief-files", "use other.g\n\nfn main() {\n    let mut a = 1\n    g()\n}\n");
    std::fs::write(dir.join("other.dream"), "pub fn g() {\n    let mut a = 1\n    let mut a = 1\n}\n").unwrap();
    let told = stderr(&dream(&dir, &["check", "main.dream"]));
    assert!(told.starts_with("main.dream:4:5: ") && told.contains("\n  also at other.dream:2:5, 3:5\n"), "{told}");
}

const SHAPES: &str = "enum Bad { Empty }\n\nstruct Shape { sides: u32, name: String }\n\nimpl Shape {\n    fn label(self) -> String needs Alloc { \"{self.name}!\" }\n}\n\nfn first(text: str) -> u8\n    fails Bad\n{\n    if text.len == 0 { fail Empty }\n    text[0]\n}\n\nfn middle(text: str) -> u8 fails Bad { first(text)? }\n\nfn main() needs Alloc, Out fails Bad {\n    let s = Shape { sides: 3, name: \"tri\".to_string() }\n    Out.println(s.label())\n    Out.println(\"{middle(s.name)?}\")\n}\n";

#[test]
fn signatures_show_ghost_fields_and_invariants() {
    let dir = with("ghost", "struct Doc {\n    n: i64\n    pub ghost seen: i64\n    invariant n >= seen\n}\n\nfn main() {}\n");
    assert_eq!(stdout(&dream(&dir, &["api", "Doc"])), "struct Doc { n: i64, ghost seen: i64, invariant n >= seen }  [main]\n");
}

#[test]
fn signatures_are_shown_by_name_and_by_words() {
    let dir = with("api", SHAPES);
    let of = |args: &[&str]| {
        let o = dream(&dir, args);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        stdout(&o)
    };
    let all = of(&["api"]);
    assert!(all.contains("\nmain: Bad Shape first middle main\n") && all.contains("MinHeap*"), "{all}");
    assert_eq!(of(&["api", "Shape", "first"]), "struct Shape { sides: u32, name: String }  [main]\n  fn label(self) -> String needs Alloc\nfn first(text: str) -> u8 fails Bad  [main]\n");
    assert!(of(&["api", "String.split"]).starts_with("fn split<P: Pattern>(self, separator: P"));
    assert!(of(&["api", "HashMap"]).starts_with("struct Map<K, V>"));
    assert!(of(&["api", "MinHeap"]).contains("[use std.collections.MinHeap]"));
    assert!(of(&["api", "pause"]).starts_with("fn pause()  [use std.cpu.pause]\n") && of(&["api", "std.cpu"]).contains("  fn likely(cond: bool) -> bool\n"));
    assert!(of(&["api", "ptr"]).contains("  fn load(self) -> T requires ready(self, 1)\n") && of(&["api", "ptr.store"]).contains("requires inside(self, 1)"));
    assert!(of(&["api", "std.memory.ready"]).ends_with("[use std.memory.ready, only in modules marked `@trusted`]\n") && !all.contains("ready*"));
    assert!(of(&["api", "--search", "read", "a", "line"]).starts_with("In: fn read_line("));
    let names: Vec<&str> = all.lines().skip(1).filter_map(|l| l.split_once(": ")).filter(|(module, _)| *module == "main" || module.starts_with("std.")).flat_map(|(_, names)| names.split(' ')).map(|n| n.trim_end_matches('*')).collect();
    assert!(names.len() > 100);
    of(&[&["api"][..], &names[..]].concat());
    assert!(of(&["api", "std.cpu.pause"]).starts_with("fn pause()") && of(&["api", "std.c.landing"]).starts_with("fn landing<R>"));
    let o = dream(&dir, &["api", "Vec.pusj"]);
    assert_eq!(o.status.code(), Some(1));
    assert!(stderr(&o).contains("there is no `Vec.pusj`; did you mean `push`?"), "{}", stderr(&o));
}

const COUNTS: &str = "@trusted\n\nuse std.c.Foreign\n\nforeign \"c\" {\n    fn labs(n: i64) -> i64\n}\n\npub fn second(p: ptr<u64>) -> u64 {\n    p.add(1).load()\n}\n\npub fn size(n: i64) -> i64 needs Foreign { labs(n) }\n\nfn main() {}\n";

#[test]
fn what_nobody_proved_is_counted_apart_from_what_the_system_promises() {
    let dir = with("trust", COUNTS);
    let of = |args: &[&str]| {
        let o = dream(&dir, args);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        stdout(&o)
    };
    let row = |text: &str, name: &str| text.lines().find(|l| l.starts_with(name)).unwrap().split_whitespace().skip(1).map(|n| n.parse().unwrap()).collect::<Vec<usize>>();
    let own = of(&["trust"]);
    assert_eq!(row(&own, "main"), [3, 0, 2, 1], "{own}");
    assert_eq!(of(&["trust", "main"]), "main.second\n  main.dream:10:5: within(p, 1)\n  main.dream:10:5: ready(ptr_add(p, 1), 1)\npromised from outside: labs@c\n");
    let plain = with("trust_nothing", "fn main() {}\n");
    assert!(stdout(&dream(&plain, &["trust"])).starts_with("nothing in this program is `@trusted`"));
    std::fs::remove_file(plain.join("main.dream")).unwrap();
    let std = stdout(&dream(&plain, &["trust"]));
    let [stated, proven, open, outside] = row(&std, "std.alloc")[..] else { panic!("{std}") };
    assert!(stated > 1000 && proven + open == stated && outside == 0, "{std}");
    assert!(stdout(&dream(&plain, &["trust", "windows"])).contains("CreateFileW@kernel32"));
}

#[test]
fn queries_answer_where_who_and_why() {
    let dir = with("query", SHAPES);
    let of = |args: &[&str]| {
        let o = dream(&dir, args);
        assert_eq!(o.status.code(), Some(0), "{args:?}: {}", stderr(&o));
        stdout(&o)
    };
    let main = of(&["query", "main"]);
    assert!(main.contains("  why fails:\n    main.dream:21:19 Bad: main calls middle\n    main.dream:16:40 Bad: middle calls first\n    main.dream:12:24 Bad: first fails with Bad\n"), "{main}");
    let first = of(&["query", "first"]);
    assert!(first.starts_with("fn first(text: str) -> u8 fails Bad\n  defined at main.dream:9:4\n  callers:\n    main.dream:16:40 in middle: fn middle("), "{first}");
    assert_eq!(of(&["query", "main.dream:20:19"]).lines().next(), Some("fn label(self) -> String needs Alloc  [Shape]"));
    assert_eq!(of(&["query", "main.dream:20:22"]).lines().next(), Some("fn label(self) -> String needs Alloc  [Shape]"));
    assert_eq!(of(&["query", "main.dream:20:19", "--json"]).matches("\"callers\":[{\"file\":\"").count(), 1);
    assert_eq!(of(&["query", "main.dream:19:9"]), "local s: Shape\n  defined at main.dream:19:9\n  uses:\n    main.dream:20:17 Out.println(s.label())\n    main.dream:21:26 Out.println(\"{middle(s.name)?}\")\n");
}

const AGAIN: &str = "use std.macros.{Code, Item, MacroError, Tokens}\npub macro again(args: Tokens, item: Item) -> Item\n    fails MacroError\n{\n    let Some(ty) = item.ty else { return item }\n    let name = Code.ident(ty.name)\n    Item.of(quote { impl $name { fn two(self) -> u32 { 2 } } })?\n}\n";
const WRITTEN_ANEW: &str = "use m.again\nstruct Door { n: u32 = 0 }\n@again\nimpl Door { fn one(self) -> u32 { self.n } }\nfn opened(d: Door) -> u32 { d.two() }\nfn main() {}\n";

#[test]
fn queries_name_a_place_that_a_macro_wrote_anew() {
    let dir = with("query_anew", WRITTEN_ANEW);
    std::fs::write(dir.join("m.dream"), AGAIN).unwrap();
    let door = "struct Door { n: u32 }\n  defined at main.dream:2:8\n  members:\n    main.dream:3:1 fn two(self) -> u32\n  uses:\n    main.dream:4:6 impl Door { fn one(self) -> u32 { self.n } }\n    main.dream:5:14 in opened: fn opened(d: Door) -> u32 { d.two() }\n    main.dream:3:1 @again\n";
    let main = "fn main()\n  defined at main.dream:6:4\n";
    for (asked, wanted) in [(&["main.dream:2:8"][..], door.to_owned()), (&["main.dream:4:6"], door.to_owned()), (&["main.dream:2:8", "main.dream:6:4"], door.to_owned() + main)] {
        let o = dream(&dir, &[&["query"], asked].concat());
        assert_eq!((stdout(&o), stderr(&o), o.status.code()), (wanted, String::new(), Some(0)), "{asked:?}");
    }
    let all = stdout(&dream(&dir, &["query", "--json", "--all", "main.dream:2:8", "main.dream:6:4"]));
    assert!(all.starts_with("[{\"what\":\"struct Door") && all.contains("},{\"what\":\"fn main()\"") && all.ends_with("}]\n"), "{all}");
}

#[test]
fn a_place_without_an_answer_leaves_those_of_the_others() {
    let dir = with("query_others", SHAPES);
    let ask = |args: &[&str], breaks: Option<&str>| {
        let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
        command.arg("query").args(args).current_dir(&dir).env_remove("DREAM_DIAGNOSTICS");
        breaks.into_iter().for_each(|b| _ = command.env("DREAM_BREAK", format!("query:{b}")));
        let o = command.output().unwrap();
        (stdout(&o), stderr(&o), o.status.code())
    };
    let one = |place: &str| ask(&[place], None).0;
    let both = one("first") + &one("main.dream:19:9");
    assert_eq!(ask(&["first", "main.dream:900:1", "main.dream:19:9"], None), (both.clone(), "error: main.dream:900:1: main.dream has 22 lines\n".into(), Some(1)));
    let (out, err, code) = ask(&["first", "main", "main.dream:19:9"], Some("main"));
    assert!(out == both && code == Some(70) && err.starts_with("error: main: internal compiler error: panicked at ") && err.contains("this is a bug in the compiler"), "{code:?} {out} {err}");
    let (out, err, code) = ask(&["--json", "main", "first"], Some("main"));
    assert!(code == Some(70) && out.starts_with("[{\"asked\":\"main\",\"error\":\"internal compiler error: ") && out.contains("},{\"what\":\"fn first("), "{code:?} {out} {err}");
    let (out, err, code) = ask(&["main"], Some("main"));
    assert!(out.is_empty() && code == Some(70) && err.starts_with("error: internal compiler error: "), "{code:?} {out} {err}");
}

const LABELLED: &str = "macro labelled(input: Tokens) -> Code {\n    quote {\n        let sum = $input + 1\n        sum + \"label\"\n    }\n}\n\nfn main() {\n    let a = labelled! { 2 }\n}\n";

#[test]
fn errors_in_generated_code_are_told_apart_in_json() {
    let o = dream(&with("generated", LABELLED), &["check", "main.dream", "--json"]);
    let text = stdout(&o) + &stderr(&o);
    assert!(text.contains("\"code\":\"E0240\"") && text.contains("\"line\":9,\"column\":13"), "{text}");
    let wanted = "\"generated\":{\"by\":\"`labelled!`\",\"from\":{\"file\":\"main.dream\",\"start\":89,\"end\":102,\"line\":4,\"column\":9,\"end_line\":4,\"end_column\":22},\"lines\":[{\"text\":\"sum + \\\"label\\\"\",\"marks\":[{\"start\":0,\"end\":13,\"primary\":true,\"message\":\"\"}]}]}";
    assert!(text.contains(wanted), "{text}");
}

const AROUND: &str = "enum Bad { Bad }\n\nstruct Owned { x: String }\n\nfn read(text: str) -> i64 fails Bad { fail Bad }\n\nfn around(args: [str], x: i64, f: f64, text: str, o: Option<i64>, mut xs: Vec<i64>, mut m: Map<String, i64>, mut s: String)\n    needs Alloc, In, Out, Proc\n    fails IoError, Bad\n{\n    HERE\n}\n\nfn main() needs Out { Out.print(\"\") }\n";

fn judged(name: &str, programs: Vec<(String, bool)>) {
    let dir = fresh(name);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let wrong = std::sync::Mutex::new(String::new());
    std::thread::scope(|s| {
        let work = || {
            while let Some((i, (text, right))) = Some(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)).and_then(|i| Some((i, programs.get(i)?))) {
                let file = format!("p{i}.dream");
                std::fs::write(dir.join(&file), text).unwrap();
                let o = dream(&dir, &["check", "--no-cache", &file]);
                if o.status.code() != Some(if *right { 0 } else { 1 }) {
                    *wrong.lock().unwrap() += &format!("{text}\n{}\n", stderr(&o));
                }
            }
        };
        let all: Vec<_> = (0..4).map(|_| s.spawn(work)).collect();
        all.into_iter().for_each(|t| t.join().unwrap());
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{wrong}");
}

#[test]
fn habits_of_other_languages_are_errors_and_what_the_guide_shows_instead_is_right() {
    let mut programs = vec![];
    for h in dream::guide::ITEMS {
        let main = if h.right.starts_with("fn main") { "" } else { "fn main() needs Out { Out.print(\"\") }\n" };
        programs.push((format!("enum Bad {{ Bad }}\n\n{}\n\n{main}", h.right), true));
    }
    for h in dream::guide::STATEMENTS {
        programs.push((AROUND.replace("HERE", h.right), true));
        programs.push((AROUND.replace("HERE", h.wrong), false));
    }
    judged("habits", programs);
}

const GUESSES: &[(&str, &str)] = &[
    ("Out.println(\"{b'x'.is_letter()}\")", "Out.println(\"{b'x'.is_alpha()}\")"),
    ("Out.println(\"{'x'.is_letter()}\")", "Out.println(\"{'x'.is_ascii_alpha()}\")"),
    ("println!(\"{} {:>5}\", x, xs.len)", "Out.println(\"{x} {xs.len:>5}\")"),
    ("let t = format!(\"{}-{:.2}\", x, f)", "let t = \"{x}-{f:.2}\""),
    ("let v = read(text).unwrap()", "let v = read(text)?"),
    ("let v = match read(text) { Ok(v) => v, Err(e) => 0 }", "let v = match try read(text) { Ok(v) => v, Err(e) => 0 }"),
    ("let y = x; y += 1", "var y = x; y += 1"),
    ("let y = xs.map(|v| v * 2)", "let y = xs.iter().map(|v| v * 2)"),
    ("let y = text.trim().split_whitespace()", "let y = text.trim().words()"),
    ("let y = In.read_to_string()?", "let y = In.read_all()?"),
    ("let y = xs[x]", "let y = xs[x as usize]"),
    ("let b = text[0] == 'a'", "let b = text[0] == b'a'"),
    ("s += \"a\"", "s.push_str(\"a\")"),
    ("let m: i64? = 4", "let m: i64? = Some(4)"),
    ("let m: ?i64 = None", "let m: i64? = None"),
    ("let m: String? = text", "let m: String? = Some(text.to_string())"),
    ("let m: i64 = xs.len as u64", "let m: i64 = xs.len as i64"),
    ("Out.println(x)", "Out.println(\"{x}\")"),
    ("let y: Map<str, i64> = {}", "let y: Map<str, i64> = Map.new()"),
    ("let x = \"name\"; let o = Owned { x }", "let x = \"name\"; let o = Owned { x: x.to_string() }"),
    ("var y = [2.0, f]; y.sort_by(|a, b| a.partial_cmp(b).unwrap())", "var y = [2.0, f]; y.sort_by(|a, b| a.cmp(b))"),
    ("let y = xs.len as i64 else { 4 }", "let y = xs.len as i64"),
    ("let y: Vec<i64> = xs.iter().map(|v| v * 2)", "let y: Vec<i64> = xs.iter().map(|v| v * 2).collect()"),
    ("let y = match text { \"a\", \"b\" => 1, \"c\", \"d\", \"e\" if x > 0 => 2, _ => 3 }", "let y = match text { \"a\" | \"b\" => 1, \"c\" | \"d\" | \"e\" if x > 0 => 2, _ => 3 }"),
];

#[test]
fn certain_guesses_are_repaired() {
    let dir = fresh("guesses");
    for (i, (guess, right)) in GUESSES.iter().enumerate() {
        let file = format!("g{i}.dream");
        std::fs::write(dir.join(&file), AROUND.replace("HERE", guess)).unwrap();
        let o = dream(&dir, &["fix", &file]);
        assert_eq!(std::fs::read_to_string(dir.join(&file)).unwrap(), AROUND.replace("HERE", right), "{guess}\n{}", stderr(&o));
        assert_eq!(o.status.code(), Some(0), "{guess}\n{}", stderr(&o));
    }
}

const FROM_BEFORE: &[(&str, &str, &str)] = &[
    (
        "trait First { type One }\ntrait Second { type One }\nstruct Twice<A> { a: A }\nstruct Held { x: Twice<u8>.One, y: Twice<Twice<u8>.One>.One }\nimpl First for Twice<u8> { type One = u64 }\nimpl<A> Second for Twice<A> { type One = A }\nfn main() needs Out {\n    let held = Held { x: 70000, y: 1 }\n    let sum: Twice<u8>.One = held.x + held.y\n    Out.println(\"{sum}\")\n}\n",
        "trait First { type One }\ntrait Second { type One }\nstruct Twice<A> { a: A }\nstruct Held { x: OneOf<Twice<u8>>, y: Twice<OneOf<Twice<u8>>>.One }\nimpl First for Twice<u8> { type One = u64 }\nimpl<A> Second for Twice<A> { type One = A }\nfn main() needs Out {\n    let held = Held { x: 70000, y: 1 }\n    let sum: OneOf<Twice<u8>> = held.x + held.y\n    Out.println(\"{sum}\")\n}\n\ntype OneOf<T: First> = T.One\n",
        "70001\n",
    ),
    (
        "trait First { type One }\ntrait Second { type One }\nimpl First for u8 { type One = u64 }\nimpl<A> Second for A { type One = A }\nstruct OneOf { a: u8 }\nfn main() needs Out {\n    let x: u8.One = 70000\n    Out.println(\"{x} {OneOf { a: 1 }.a}\")\n}\ntype OneOfFirst<T: First> = T.One\n",
        "trait First { type One }\ntrait Second { type One }\nimpl First for u8 { type One = u64 }\nimpl<A> Second for A { type One = A }\nstruct OneOf { a: u8 }\nfn main() needs Out {\n    let x: OneOfFirst<u8> = 70000\n    Out.println(\"{x} {OneOf { a: 1 }.a}\")\n}\ntype OneOfFirst<T: First> = T.One\n",
        "70000 1\n",
    ),
    (
        "struct Pair<A, B> { a: A, b: B }\nimpl<A, B> Pair<A, B> {\n    fn size(self) -> usize { 8 }\n    fn first(self) -> A where A: Copy { self.a }\n}\nfn put(p: Pair<str, u32>, f: fn(Pair<str, u32>) -> usize) -> usize { f(p) }\nfn sum(p: Pair<str, u32>, f: static fn(Pair<str, u32>) -> usize) -> usize { f(p) }\nfn main() needs Out {\n    let all = [Pair { a: \"a\", b: 1u32 }]\n    let n = all.iter().map(Pair<u32, u32>.size).sum()\n    Out.println(\"{n} {put(all[0], Pair<u32, u32>.size)} {sum(all[0], Pair<u8, u8>.size)}\")\n    let f: static fn(Pair<str, u32>) -> str = Pair<u32, u32>.first\n    Out.println(f(all[0]))\n}\n",
        "struct Pair<A, B> { a: A, b: B }\nimpl<A, B> Pair<A, B> {\n    fn size(self) -> usize { 8 }\n    fn first(self) -> A where A: Copy { self.a }\n}\nfn put(p: Pair<str, u32>, f: fn(Pair<str, u32>) -> usize) -> usize { f(p) }\nfn sum(p: Pair<str, u32>, f: static fn(Pair<str, u32>) -> usize) -> usize { f(p) }\nfn main() needs Out {\n    let all = [Pair { a: \"a\", b: 1u32 }]\n    let n = all.iter().map(Pair.size).sum()\n    Out.println(\"{n} {put(all[0], Pair.size)} {sum(all[0], Pair.size)}\")\n    let f: static fn(Pair<str, u32>) -> str = Pair.first\n    Out.println(f(all[0]))\n}\n",
        "8 8 8\na\n",
    ),
];

#[test]
fn a_program_from_before_says_what_it_means() {
    let dir = fresh("before");
    for (i, (old, new, prints)) in FROM_BEFORE.iter().enumerate() {
        let file = format!("b{i}.dream");
        std::fs::write(dir.join(&file), old).unwrap();
        let o = dream(&dir, &["fix", &file]);
        assert_eq!((std::fs::read_to_string(dir.join(&file)).unwrap().as_str(), o.status.code()), (*new, Some(0)), "{old}\n{}{}", stdout(&o), stderr(&o));
        let o = dream(&dir, &["run", &file]);
        assert_eq!(stdout(&o), *prints, "{new}\n{}", stderr(&o));
    }
}

#[test]
fn a_name_that_looks_is_made_to_change() {
    let cases = [("let h = pick(mut all)", "let h = mut pick(mut all)"), ("let h1 = pick(mut all)\n    let h: mut String =   move  h1", "let h1 = mut pick(mut all)\n    let h = mut h1")];
    let around = "fn pick(mut xs: Vec<String>) -> mut String\n    requires xs.len > 0\n{\n    xs[0]\n}\n\nfn main()\n    needs Alloc, Out\n{\n    var all: Vec<String> = [\"a\".to_string()]\n    HERE\n    h.push_str(\"b\")\n    Out.println(all[0])\n}\n";
    let dir = fresh("looks");
    for (at, (looks, changes)) in cases.iter().enumerate() {
        let file = format!("l{at}.dream");
        std::fs::write(dir.join(&file), around.replace("HERE", looks)).unwrap();
        let o = dream(&dir, &["fix", &file]);
        assert_eq!((std::fs::read_to_string(dir.join(&file)).unwrap(), o.status.code()), (around.replace("HERE", changes), Some(0)), "{looks}\n{}", stderr(&o));
        assert_eq!(stdout(&dream(&dir, &["run", &file])), "ab\n");
    }
}

#[test]
fn familiar_forms_are_accepted() {
    let dir = with("familiar", "fn main()\n    needs Alloc, Out\n{\n    var m: Map<String, i64> = Map.new()\n    m.insert(\"a\".to_string(), 3)\n    for (k, v) in m { Out.println(\"{k} {v}\") }\n    let xs = [1, 2]\n    for i in 0..xs.len() { Out.println(xs[i].to_string()) }\n    let words: Vec<String> = xs.iter().map(|x| x.to_string()).collect()\n    Out.println(words.join(\"+\"))\n}\n");
    let o = dream(&dir, &["run", "main.dream"]);
    assert_eq!(stdout(&o), "a 3\n1\n2\n1+2\n", "{}", stderr(&o));
}

#[test]
fn a_test_checks_without_parentheses() {
    let dir = with("expect", "fn half(n: i64) -> i64 { n / 2 }\n\ntest \"half\" {\n    expect(half(8) == 4)\n    expect(half(9) == 4, \"rounds down\")\n}\n");
    assert_eq!(dream(&dir, &["fix", "main.dream"]).status.code(), Some(0));
    assert_eq!(std::fs::read_to_string(dir.join("main.dream")).unwrap(), "fn half(n: i64) -> i64 { n / 2 }\n\ntest \"half\" {\n    expect half(8) == 4\n    expect half(9) == 4\n}\n");
}

#[test]
fn a_parameter_is_mutable_before_its_name() {
    let dir = with("misplaced", "struct A { n: i64 }\nfn f(a: mut A, xs: &mut [i64]) { a.n += 1; xs[0] = 2 }\nfn main() {\n    var a = A { n: 0 }\n    var x = [1]\n    f(mut a, mut x)\n}\n");
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    assert!(std::fs::read_to_string(dir.join("main.dream")).unwrap().contains("fn f(mut a: A, mut xs: [i64])"));
}

#[test]
fn a_name_of_another_module_is_imported() {
    let dir = with("imports", "// first\nuse std.heap.MinHeap\nuse std.io.Fs\nuse shapes.area\n\nfn main() {\n    let h: MinHeap<i64> = MinHeap.new()\n    let t = extension(\"a.b\")\n    let s = side(area(2))\n}\n");
    std::fs::write(dir.join("shapes.dream"), "pub fn area(n: i64) -> i64 { n * n }\npub fn side(n: i64) -> i64 { n }\nfn hidden() {}\n").unwrap();
    let o = dream(&dir, &["fix", "main.dream"]);
    assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
    let text = std::fs::read_to_string(dir.join("main.dream")).unwrap();
    assert!(text.starts_with("// first\nuse ") && ["use std.path.extension\n", "use shapes.side\n", "use std.collections.MinHeap\nuse shapes.area\n"].iter().all(|l| text.contains(l)), "{text}");
}

struct Advice {
    of: &'static str,
    refused: &'static str,
    words: &'static str,
    taken: &'static [(&'static str, &'static str)],
}

const ADVICE: &[Advice] = &[
    Advice {
        of: "a lent callback below another Alloc",
        refused: "use std.alloc.Arena\n\nfn taken(f: fn(move Vec<i64>)) {\n    provide Alloc = Arena.new(4096)\n    f([1, 2])\n}\n\nfn main()\n    needs Alloc\n{\n    taken(|move v| {})\n}\n",
        words: "take it as `move fn(..) needs Alloc`, then it works with the `Alloc` of its caller",
        taken: &[("f: fn(move Vec<i64>)", "f: move fn(move Vec<i64>) needs Alloc"), ("taken(|move v|", "taken(move |move v|")],
    },
    Advice {
        of: "a kept callback below another Alloc",
        refused: "use std.alloc.Arena\n\nstruct Grower { f: move fn(mut Vec<i64>) }\n\nfn grown(g: Grower) -> usize {\n    provide Alloc = Arena.new(4096)\n    var v: Vec<i64> = [1]\n    (g.f)(mut v)\n    v.len\n}\n\nfn main()\n    needs Alloc\n{\n    _ = grown(Grower { f: move |mut v| v.push(1) })\n}\n",
        words: "write `needs Alloc` in the type of the callback and on each function between",
        taken: &[("f: move fn(mut Vec<i64>)", "f: move fn(mut Vec<i64>) needs Alloc")],
    },
    Advice {
        of: "a from behind the type of a callback",
        refused: "fn later(text: str) -> move fn() -> str from text\n    needs Alloc\n{\n    move || text\n}\n\nfn main() {}\n",
        words: "brackets around it end that: `(move fn() -> str) from text`",
        taken: &[("move fn() -> str from text", "(move fn() -> str) from text")],
    },
    Advice {
        of: "a type with parameters that lacks a trait",
        refused: "trait Has { fn has(self) -> bool }\n\nstruct Few<T: Ord, const N: usize> { all: [T; N] }\n\nfn asks<T: Has>(x: T) -> bool { x.has() }\n\nfn main() { _ = asks(Few { all: [1u8, 2] }) }\n",
        words: "write `impl<T: Ord, const N: usize> Has for Few<T, N>`",
        taken: &[("fn asks", "impl<T: Ord, const N: usize> Has for Few<T, N> { fn has(self) -> bool { N > 0 } }\n\nfn asks")],
    },
    Advice {
        of: "a type with parameters that is shown",
        refused: "struct Held<T: Display> { value: T }\n\nfn main()\n    needs Out\n{\n    Out.println(\"{Held { value: 1u8 }}\")\n}\n",
        words: "write `impl<T: Display> Display for Held<T>`, or use the format `{..:?}`",
        taken: &[("{ value: T }\n", "{ value: T }\n\nimpl<T: Display> Display for Held<T> {\n    fn fmt(self, mut out: Fmt) { self.value.fmt(mut out) }\n}\n")],
    },
    Advice {
        of: "a view that the clone of std would give",
        refused: "struct Named { shown: str, name: String }\n\nimpl Clone for Named {\n    fn clone(self) -> Named\n        needs Alloc\n    {\n        Named { shown: self.name, name: self.name.clone() }\n    }\n}\n\nfn main() {}\n",
        words: "the declaration belongs to `std` and cannot say more: store an owned copy (`.to_string()`, `.clone()`) or an index",
        taken: &[("shown: str", "shown: String"), ("shown: self.name", "shown: self.name.to_string()")],
    },
    Advice {
        of: "a service in a callback that is given back",
        refused: "fn shows() -> move fn(i64)\n    needs Out\n{\n    move |x| Out.println(\"{x}\")\n}\n\nfn main() {}\n",
        words: "write `needs Out` behind its type `move fn(i64)` and let its callers hand the service over",
        taken: &[("move fn(i64)\n    needs Out\n", "move fn(i64) needs Out\n")],
    },
    Advice {
        of: "a service in a callback that is only called",
        refused: "fn calls(f: move fn(i64)) { f(1) }\n\nfn main()\n    needs Out\n{\n    calls(move |x| Out.println(\"{x}\"))\n}\n",
        words: "a function that only calls it can take it as `fn(..)`, which may use the services of the function it is written in",
        taken: &[("f: move fn(i64)", "f: fn(i64)"), ("calls(move |x|", "calls(|x|")],
    },
    Advice {
        of: "a list that a kept closure changes",
        refused: "fn main()\n    needs Alloc\n{\n    let all: Vec<u8> = [1]\n    let f: move fn() -> usize needs Alloc = move || {\n        all.push(2)\n        all.len\n    }\n    _ = f()\n}\n",
        words: "start with `var all = all.clone()` inside the closure for a fresh copy",
        taken: &[("        all.push(2)", "        var all = all.clone()\n        all.push(2)")],
    },
    Advice {
        of: "a number that a kept closure changes",
        refused: "fn main()\n    needs Alloc\n{\n    let n = 1u32\n    let f: move fn() -> u32 = move || {\n        n += 1\n        n\n    }\n    _ = f()\n}\n",
        words: "start with `var n = n` inside the closure for a fresh copy",
        taken: &[("        n += 1", "        var n = n\n        n += 1")],
    },
    Advice {
        of: "a parameter any that may hide a cell",
        refused: LOOKS,
        words: "If it hides none, take it as a type parameter `W: Looks` instead of `any Looks`",
        taken: &[("fn hidden(mut ui: Ui, mut by: any Looks)", "fn hidden<W: Looks + Owned>(mut ui: Ui, mut by: W)")],
    },
    Advice {
        of: "a trait that may hide a cell",
        refused: LOOKS,
        words: "`trait Looks: Owned` says that it holds no views at all",
        taken: &[("trait Looks {", "trait Looks: Owned {")],
    },
    Advice {
        of: "a trait with a type that borrows",
        refused: WORDS,
        words: "If it hides none, call its methods here, or hand it on as a type parameter `W: Words`",
        taken: &[("fn total(mut all: Vec<any Words>)", "fn total<W: Words>(mut all: Vec<W>)")],
    },
    Advice {
        of: "a trait with a type that borrows, called here",
        refused: WORDS,
        words: "`any Words + Owned` says that it holds no views at all, and refuses `Lens`, which borrows",
        taken: &[("    _ = total(mut all)", "    for mut w in mut all { _ = w.step() }")],
    },
];

const LOOKS: &str = "struct Ui { items: Vec<u32> = [] }\n\nimpl Ui {\n    fn el(mut self, inside: fn(mut Ui)) needs Alloc { inside(mut self) }\n}\n\ntrait Looks { fn look(mut self from ui, mut ui: Ui) needs Alloc }\n\nfn hidden(mut ui: Ui, mut by: any Looks) needs Alloc {\n    ui.el() |mut ui| { by.look(mut ui) }\n}\n\nfn main() {}\n";

const WORDS: &str = "trait Words { fn step(mut self) -> usize needs Alloc }\n\nstruct Lens { texts: [String] }\n\nimpl Words for Lens { fn step(mut self) -> usize needs Alloc { self.texts.len } }\n\nfn total(mut all: Vec<any Words>) -> usize needs Alloc {\n    var sum = 0\n    for mut w in mut all { sum += w.step() }\n    sum\n}\n\nfn main()\n    needs Alloc\n{\n    let texts: Vec<String> = [\"ab\".to_string()]\n    var all: Vec<any Words> = []\n    all.push(Lens { texts })\n    _ = total(mut all)\n}\n";

#[test]
fn what_is_advised_in_words_is_accepted_as_it_is_written() {
    for a in ADVICE {
        let mut text = a.refused.to_owned();
        let dir = with(&format!("advised_{}", a.of.replace([' ', ','], "_")), &text);
        let told = stderr(&dream(&dir, &["check", "main.dream"]));
        assert!(told.contains(a.words), "{}: {told}", a.of);
        for (from, to) in a.taken {
            assert_eq!(text.matches(from).count(), 1, "{}: {from}", a.of);
            text = text.replace(from, to);
        }
        std::fs::write(dir.join("main.dream"), &text).unwrap();
        let out = dream(&dir, &["check", "main.dream"]);
        assert!(out.status.success(), "{}: {}\n{text}", a.of, stderr(&out));
    }
}
